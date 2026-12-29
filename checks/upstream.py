"""Compare the 14 Lean files and notices to Ali Romman's pinned source online."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from time import sleep
from urllib.request import urlopen

COMMIT = "8788c03370e826d85caef6c0b6cb485924351faf"
BASE = f"https://raw.githubusercontent.com/aliromman/math/{COMMIT}/"
ROOT = Path(__file__).resolve().parents[1] / "vendor" / "romman"


def read_url(path):
    for i in range(3):
        try:
            with urlopen(BASE + path, timeout=35) as f:
                return f.read()
        except OSError:
            if i == 2:
                raise
            sleep(1 + i)


def check(local):
    rel = local.relative_to(ROOT).as_posix()
    content = read_url(rel).decode("utf-8").replace("\r\n", "\n")
    note = ""
    if local.stem in {"Circle", "Global", "Pollak"}:
        content = (content.replace("dite_eq_left ", "dif_pos ")
                          .replace("ite_eq_left ", "if_pos ")
                          .replace("ite_eq_right ", "if_neg "))
        note = "Used Lean 4.33.1 names for conditional simplification lemmas."
    if local.stem == "Solution":
        content = content.replace("public import conjectures.LuckySpots.Asymptotics\n", "")
        content = content.split("theorem resolution")[0] + "end LuckySpots\n"
        note = "Extracted the exact count only. Omitted asymptotics, resolution and audit commands."
    if note:
        content = f"-- Modified for LuckyDifferences. {note}\n" + content
    if local.read_text(encoding="utf-8") != content:
        raise ValueError(f"unexpected difference in {rel}")
    return f"{rel}: " + ("matches documented edits" if note else "unchanged")


if __name__ == "__main__":
    sources = sorted(ROOT.rglob("*.lean"))
    if len(sources) != 14:
        raise ValueError("expected 14 Lean files")
    print("aliromman/math", COMMIT)
    with ThreadPoolExecutor(5) as ex:
        for report in ex.map(check, [ROOT / "LICENSE", ROOT / "NOTICE", *sources]):
            print(report)
