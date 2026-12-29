# Source of the one-spot enumeration

These files are an extract from Ali Romman's [Mathematical conjectures](https://github.com/aliromman/math),
under [Apache 2.0](LICENSE). The original [NOTICE](NOTICE) is included.
The selected [snapshot](https://github.com/aliromman/math/tree/8788c03370e826d85caef6c0b6cb485924351faf/conjectures/LuckySpots)
is commit `8788c03370e826d85caef6c0b6cb485924351faf`.
The [first commit for this result](https://github.com/aliromman/math/commit/4c5030b284d4f455e6dff378ffd9f848ac869251)
dates to 27 November 2026 (UTC).

The imported result `LuckySpots.closed_formula` counts successful length-n words
lucky at the one-based spot j. Its proof combines the small and large expansions
with the binomial cancellation. `LuckySpots.total_card` gives the normalization.
All dependencies of these declarations within the original development are
compiled from source here. The statement uses ordered lists of zero-based
preferences, removes the first available place at or above the request, and
tests whether label j−1 was free when requested. Read
[Statement.lean](conjectures/LuckySpots/Statement.lean) and
[Parking.lean](conjectures/LuckySpots/Parking.lean) for the model.

## Local changes

The original project targets Lean 4.36.0. This extract uses 4.33.1 with the
pinned Mathlib in the repository root. No upstream build plugin is loaded.

* `Circle.lean`, `Global.lean`, `Pollak.lean` use the 4.33.1 names
  `dif_pos`, `if_pos`, `if_neg` in place of the corresponding newer
  conditional simplification lemmas.
* `Solution.lean` keeps the exact count and its proof. The import for
  asymptotics, the additional resolution theorem and diagnostic commands
  are omitted. The unused `Polynomial.lean` and `Asymptotics.lean` are
  excluded. No result here invokes them.
* The ten other Lean files, LICENSE and NOTICE are unmodified. Each modified
  source carries a change notice. The new work is outside this directory.

Run `python checks/upstream.py` from the project root for an optional online
comparison with this commit. No network lookup of this repository is needed
when compiling the vendored sources.
