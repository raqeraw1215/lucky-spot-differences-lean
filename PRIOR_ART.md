# What the prior work covers

Search date **29 December 2026 (UTC)**. The question is about a fixed **spot**,
with the length of a uniformly sampled classical parking function changing.
The driver occupying that spot may change. The main signs concern every positive
order of the length difference, with a logarithm as well as with positive powers.

**Finding.** I found earlier exact counts, polynomial representations, asymptotics,
a comparison of consecutive spots at fixed length, and the single deletion behind
the conditioning identity. I found no public proof in this search of the strict
all-order length inequalities or of the combined dependence theorem. This is
a bounded search result. It cannot establish universal priority.

## Direct comparisons

| Work inspected | Overlap | Boundary of the comparison |
|---|---|---|
| Butler, Hadaway, Lenius, Martens and Moats, [arXiv v1](https://arxiv.org/pdf/2412.07873v1) and [Journal of Integer Sequences 29, Article 26.1.1](https://cs.uwaterloo.ca/journals/JIS/VOL29/Hadaway/had3.pdf) | The same uniform measure and the same car/spot distinction. The proof of Lemma 9 on p. 7 already deletes a request for the last spot. Conjecture 13 on p. 10 concerns the polynomial form. Question 15 on p. 11 concerns the right edge. | The preprint uses Conjecture 3.1 and Question 3.1. The journal assigns the article to the 2026 volume and gives 20 December 2025 as its publication date on p. 18. Single deletion and the formula for the last column are prior work. |
| Shivam Patel, [MathDB solution](https://mathdb.com/p/mee2f2476ac7/the-polynomial-form-conjecture-for-lucky-spots-in-parking-fu), 21 August 2026 | A general polynomial correction, its coefficients and the fixed-position limit. | Sections 3–5 address enumeration and the limit. Positivity in the given basis does not imply the required logarithmic differences. The current link replaces a retired numeric URL for problem 366204. |
| ProveIt, [An explicit formula for lucky parking spots](https://github.com/VladimirReshetnikov/ProveIt/blob/94c980c0da840398294a78096fc78021a4150b37/SetTheory/Cardinals/docs/reports/enumerative-combinatorics/lucky-parking-spots/article.tex), dated 19 September 2026 | The same binomial sum, the last-car decomposition, reflection and an expansion at fixed position. | The paragraph after the first correction term explicitly separates approach from below for large lengths from monotonicity in the length. Even an eventual first-order sign would not cover every order starting at n = j. |
| Ali Romman, [original solution](https://github.com/aliromman/math/commit/4c5030b284d4f455e6dff378ffd9f848ac869251), 27 November 2026, [IIS-C-1762](https://isitsolved.com/claims/1762), [pinned source](https://github.com/aliromman/math/tree/8788c03370e826d85caef6c0b6cb485924351faf/conjectures/LuckySpots) | Exact count, degree and limit with a Lean proof. The counting argument on pp. 2–3 of the manuscript follows this source. | The count is a proved dependency. Its formal source and notices are included under [vendor/romman](vendor/romman/README.md). The higher differences and the conditional comparison are separate statements. |
| Ximing Wang, [pinned archive](https://github.com/vexpaer/justsomepaper/tree/aa5b8e9b20b4ab3bd4c4c5b44c834ec178c87d1c/formalizations/lucky-spots-parking-functions), [archive commit](https://github.com/vexpaer/justsomepaper/commit/49eaa9534d6487c33de5d331683553c5afbb7037), 29 November 2026 | A second Lean treatment of the count, polynomial degree, limit and right-end formulas. | Its alternating binomial sums establish algebraic identities. They do not give the sign theorem for the deficit. See the separate source check below. |
| Scott Schubr, [LO-2026-0806, edition 1](https://research.luminaryoddities.org/LO-2026-0806/v/1), [full text](https://research.luminaryoddities.org/LO-2026-0806/v/1/read), 27 December 2026 | Theorem 1 compares positions j and j+1 with n fixed, determines the half-probability transition and gives fixed-right-distance limits. Equation (2.1) uses Romman's sum. | The comparison in this project keeps j fixed and increases n. The decrease of the final diagonal probability in that paper moves both indices. |

## Related statistics and possible stronger results

* Harris and Martinez, [arXiv:2410.08057v2](https://arxiv.org/abs/2410.08057), study
  specified lucky **cars** and outcomes. Ferreri, Harris, Martinez and Swartz,
  [arXiv:2508.13917v2](https://arxiv.org/abs/2508.13917), include outcomes for
  specified lucky **spots** in Section 4. A single outcome may have multiple
  preference words. Section 5 gives weights for fixed outcomes and car sets.
  I found no length-difference theorem or sign for a tail-conditioned column there.
* [OpenAlex W4405300924](https://openalex.org/W4405300924) returned one citing
  work via its cited-by filter, [A Probabilistic Parking Process and Labeled
  IDLA](https://arxiv.org/abs/2501.11718). Its discussion of lucky cars includes
  weakly increasing parking functions. [Parking with Frustrated Drivers](https://arxiv.org/abs/2609.35638)
  uses a different rule after a collision. Neither provides the result used here.
* [OEIS A374756](https://oeis.org/A374756) has a car/spot discrepancy in its
  heading and comment. Its examples agree with the spot statistic. [A374533](https://oeis.org/A374533)
  fixes distance from the right, which changes the spot with the length.
* [Alzer's binomial-probability theorem](https://doi.org/10.1016/j.jmaa.2017.10.077)
  varies the number of trials and successes proportionally with a fixed success
  parameter. Here the parameter is j/(n+1), and the correction involves a moving
  normalization of a lower tail. The two complete-monotonicity questions differ.
* [DeepMind's formalization of arXiv:2412.07873](https://github.com/google-deepmind/formal-papers-2024/tree/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2412.07873)
  lists small-column calculations, factorial moments, and other results of the
  preprint. Moments of the total lucky count do not determine individual ordered
  spot covariances. [TrureTuring issue 44330](https://github.com/the-omega-institute/trureturing/issues/44330)
  concerns Question 15 and the last-car recurrence. The [Atlas page issue](https://github.com/facebookresearch/atlas-lean/issues/30432)
  concerns the second spot.

## Check of Wang's theorem

At commit `aa5b8e9b20b4ab3bd4c4c5b44c834ec178c87d1c`, the file
[LuckySpotsParkingFunctions.lean](https://github.com/vexpaer/justsomepaper/blob/aa5b8e9b20b4ab3bd4c4c5b44c834ec178c87d1c/formalizations/lucky-spots-parking-functions/LuckySpotsParkingFunctions.lean#L3603)
defines the theorem `LuckySpotsParkingFunctions.conjecture_13_polynomial_form`.
Cars and preferences use zero-based finite types. The run logs the requested and
actual spots and tests that all actual spots lie below n. The one-based spot j
is tested by membership of the pair (j−1,j−1) in that log. For j ≥ 2 the theorem
identifies the exact degree j−2 and a positive leading coefficient, then gives a
rational identity for **counts** at all n ≥ j. Its polynomial in n is H_j(n+1)/(2j)
in the notation of our paper.

The pinned Lake file targets Lean and Mathlib v4.33.1. A separate local replay of
the source with its six axiom queries gave only propext, Classical.choice and
Quot.sound. I found no license for this directory or the repository root in the
pinned tree. No source from that development is bundled or needed by our build.
Romman's Apache-licensed source is used for the count instead.

## Search paths and limits

Representative queries, repeated with alternative terms, included the following.

* **Web, arXiv full text and recent preprints** — “lucky spots” “parking functions”
  “monotonicity”, “lucky parking spots” “higher differences”, “lucky spots”
  “parking functions” “conditional probability”, “lucky spots” “negative
  correlation”, “lucky spots” covariance indicators, “parking functions”
  “negative association” lucky, “parking functions” lucky positions real stable
  polynomial, “parking functions” first choice occupancy luck, fixed j increasing n.
  Full-text searches included a recent-window pass of 200 days, as well as
  unrestricted dates. The publisher PDFs and the relevant preprint text were
  checked separately.
* **Possible analytic implications** — “completely monotone” binomial tails,
  “logarithmically completely monotonic” binomial distribution, Poisson
  approximation fixed mean monotonicity, parking functions “lucky” interlacing
  polynomial, real-rooted generating polynomial, multivariate Rayleigh, and
  fixed-position probability deficit.
* **GitHub** — public [code](https://github.com/search?q=%22lucky+spots%22+%22parking+functions%22&type=code),
  [commits](https://github.com/search?q=%22lucky+spots%22+%22parking+functions%22&type=commits),
  [issues](https://github.com/search?q=%22lucky+spots%22+%22parking+functions%22&type=issues)
  and repository descriptions. Searches included “lucky parking spots”,
  “lucky spots” “parking functions”, “lucky spots” “complete monotonicity”,
  “parking functions” covariance, “lucky spot” differences, luckySpotCount,
  conjecture_13_polynomial_form and luckyNumber. Matches in multi-topic indexes
  were checked against the relevant project, since unrelated words often occur
  on the same page.
* **Citation trails and proof archives** — the journal references, OpenAlex
  citing works, Schubr's bibliography, MathDB, Is It Solved, Luminary, ProveIt,
  Lean developments and the linked issue trackers. Domain-filtered queries also
  covered Google Scholar, Semantic Scholar, MathOverflow and public proof indexes.
  A direct Semantic Scholar API request was rate limited. Indexes differ in
  coverage, and a missing search result supplies no mathematical evidence.

## Pre-release recheck

On 29 December 2026 (UTC), after the clean build, the web and full-text
queries were repeated with “lucky parking spots” “higher differences”,
“lucky spots” “negative covariance”, “parking functions” “negative dependence”,
“lucky” “logarithmically completely monotone”, fixed j, and a six-month date
filter. GitHub code, commits and issues were queried again for “lucky spots”
with “forward differences”, “completely monotone”, “lucky tail”, “parking
functions”, “dependence”, “negative covariance”, and for the declaration names.
The apparent forward-difference match in Wang's file is in the proof of an
Abel binomial identity. The search did not turn up the length-sign theorem.

## Follow-up on reflection (29 December 2026 UTC)

After the first release I searched specifically for a pair of spots at equal
distances from opposite ends. Queries included “lucky spots” with “reflection”,
“symmetric positions”, “mirror”, “negative covariance”, “positive semidefinite”,
“noncrossing”, and “parking functions” with “reflection positivity”, as well
as the same terms in GitHub code, commit and issue searches. I also checked
the arXiv full-text matches and recent preprints.

The [reflection formula in ProveIt](https://github.com/VladimirReshetnikov/ProveIt/blob/94c980c0da840398294a78096fc78021a4150b37/SetTheory/Cardinals/docs/reports/enumerative-combinatorics/lucky-parking-spots/article.tex)
gives the **sum** of the two reflected marginal counts. It does not specify
their joint count. The weighted last-arrival split extends the one-mark split
in that report. The block decomposition, the two positive semidefinite
kernels and the quantitative covariance bound in Section 6 were not found
in the inspected material. The result concerns reflected pairs and does not
imply a sign for all off-diagonal entries of either kernel.

The negative-correlation result in [A Probabilistic Parking Process and Labeled
IDLA, Section 5](https://arxiv.org/pdf/2501.11718#page=22) concerns successful
parking by cars under a different random process with a specified preference
list. [Lucky Cars and the Quicksort Algorithm](https://arxiv.org/abs/2306.13065)
studies a count of lucky cars. [Pattern avoidance classes of parking permutations
with fixed lucky sets](https://arxiv.org/abs/2611.07267) imposes conditions on
the outcome permutation and the lucky car set. These are different random
variables or sample spaces.

The public contribution claimed here is the argument and its verified
implementation. The counts, basic deletion mechanism and comparison along a
fixed street are credited above. The supplied problem already suggested the
polynomial, root intervals, derivative comparison and terminal deletion. No
claim of being first to discover these ideas is made.
