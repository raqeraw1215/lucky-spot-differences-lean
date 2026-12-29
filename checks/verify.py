"""Build the default target, audit dependencies and optionally replay the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args):
    print("$", *args, flush=True)
    process = subprocess.run(args, cwd=ROOT, encoding="utf-8", errors="replace",
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(process.stdout.rstrip(), flush=True)
    process.check_returncode()
    return process.stdout


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def text(path):
    return path.read_text(encoding="utf-8")


def audit_sources():
    files = [ROOT / "Lucky.lean", ROOT / "Audit.lean"]
    files += sorted((ROOT / "Lucky").rglob("*.lean"))
    files += sorted((ROOT / "vendor").rglob("*.lean"))
    bad = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b")
    for path in files:
        require(not bad.search(text(path)), f"Review prohibited token in {path.name}")
    print(f"Source scan passed for {len(files)} Lean files.")
    digest = hashlib.sha256()
    files += [ROOT / f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    for path in sorted(files):
        digest.update(path.relative_to(ROOT).as_posix().encode() + b"\0")
        digest.update(text(path).encode() + b"\0")
    print("SHA-256 of Lean sources and pins (LF):", digest.hexdigest())


def audit_pins():
    manifest = json.loads(text(ROOT / "lake-manifest.json"))
    for package in manifest["packages"]:
        name = package["name"]
        path = ROOT / manifest["packagesDir"] / name
        sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        require(sha == package["rev"], f"wrong revision of {name}")
        changes = subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=no"], cwd=path)
        require(not changes, f"tracked modifications in {name}")
        print(name, sha)


def audit_axioms():
    report = run("lake", "env", "lean", "Audit.lean")
    targets = re.findall(r"^#print axioms (\S+)", text(ROOT / "Audit.lean"), re.M)
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    require(len(targets) == len(set(targets)) and set(targets) == {n for n, _ in entries},
            "missing or duplicate declarations in the audit")
    require("Lucky.lucky_spot_theorem" in targets, "missing combined theorem")
    for name, deps in entries:
        unexpected = {s.strip() for s in deps.split(",")} - ALLOWED
        require(not unexpected, f"unexpected dependency of {name}: {unexpected}")
    print(f"All {len(entries)} declarations use only the allowed standard axioms.")


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also run the bundled leanchecker")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    audit_sources()
    version = run("lake", "env", "lean", "--version")
    require(text(ROOT / "lean-toolchain").strip().split(":v")[-1] in version, "wrong Lean version")
    run("lake", "build")
    audit_pins()
    audit_axioms()
    if args.replay:
        output = run("lake", "env", "leanchecker", "--verbose", "Lucky", "conjectures.LuckySpots")
        expected = {"Lucky"}
        for base in (ROOT / "Lucky", ROOT / "vendor" / "romman" / "conjectures"):
            expected.update(".".join(p.relative_to(base.parent).with_suffix("").parts)
                            for p in base.rglob("*.lean"))
        got = set(re.findall(r"^replaying (\S+)", output, re.M))
        require(got == expected, f"kernel replay coverage mismatch: {sorted(got ^ expected)}")
        print(f"Lean kernel replay passed for all {len(got)} project and vendored modules.")
    print("Verification passed.")


if __name__ == "__main__":
    main()
