# Verification and scope

## Lean 4

The [captured transcript](logs/verification.txt) is from a clean local clone
of the proof commit [`827619d141b695274860f822801e4ae3df3b7215`](https://github.com/raqeraw1215/lucky-spot-differences-lean/commit/827619d141b695274860f822801e4ae3df3b7215).
The tested input is identified by a SHA-256 digest over the paths and
LF-normalized contents of the Lean sources and build pins. The manuscript,
test ranges and logs can change without altering that digest.

* The project had no local build outputs before the test. The dependency cache
  was reused. Each of the nine dependency checkouts matched its locked commit
  and had no tracked edits.
* The default `lake build` compiled the 14 modules of the licensed enumeration
  extract and 22 modules of the new proofs, including the root module.
* `lake env lean Audit.lean` reported exactly the three standard axioms
  `propext`, `Classical.choice` and `Quot.sound` for each of the 57 queried
  declarations. There are no assumed counting identities, proof holes or
  native evaluation tactics in the proof.
* `lake env leanchecker --verbose Lucky conjectures.LuckySpots` replayed
  the declarations of all 36 modules against their imports. This is the Lean
  distribution's kernel replay, using the same kernel as the build.
* [The source comparison](logs/upstream.txt) checks the licensed code and
  notices separately from the mathematical audit.

Run `python checks/verify.py --replay` after fetching the dependency cache.
For a clean test use a fresh clone. The [declaration map](THEOREMS.md) gives
the scope of the formalization. The verification is a machine check and a
local mathematical review, without external peer review.

## Mathematical checks

| Step | What must hold | How it was checked |
|---|---|---|
| Normalization | Uniform sampling weights words individually | The code counts a filtered finite set of ordered lists, identifies the success predicate, and proves the total before division. |
| Boundary and sign | Both endpoints of the root test are nonzero | At each test integer u the surviving binomial terms give $u^{u-1}(u-j)^{j-1-u}$. The last value is positive, including the empty-root case. |
| Exhaustion of the degree | Extra or multiple zeros could invalidate the logarithmic derivative | Equality of the real root multiset to a list of distinct roots and exact degree are proved together. |
| Logarithm and poles | All denominators and log arguments must be valid | The real ray is $x>j$, the first sample is $j+1$, and all poles are left of the ray. No infinite sum or integral is differentiated. |
| Strictness | A weak closure rule would not suffice | Every unit interval contributes a strictly positive error with all strict derivative signs. The mean value theorem is used on positive-length intervals. |
| Sampling | Signs and iteration must match the requested operator | The proof relates unit translations to $(-1)^h$ times the iterated forward difference, with a separate equality to Mathlib's operator. |
| Conditioning | Normalization and preservation of earlier spots | The deletion count holds for every predicate on the lower subword. Its specialization to the sure event proves positivity. The indicator covariance is computed from two explicit finite expectations. |

### Reflected-pair proof

The weighted sum is defined on the same greedy parking process. At the last
arrival the vacancy separates two complete subwords. The proof checks the
left alphabet restriction, the binomial interleaving factor, and the choice
of the last preference before dividing by the factorial. The subsequent
word-series manipulations are finite at each word. A nonsingleton block uses
a strictly shorter interior.

For the reflection argument the order of multiplication and the swap of
the two endpoint weights both matter. The proof handles the empty half-word,
both parities of the street and the central singleton. Its finite evaluation
combinations lower their maximum word length at each cut. The continuous
integrands are polynomial, and the only integration interchanges are with
finite linear combinations. The proof explicitly includes the stronger
lower bound for the odd interior kernel used to complete the square.

At the reflected mark the exterior correction is exactly one. Every other
correction vanishes. Normalizing by the positive total and applying strict
increase at the two lengths $j-1$ and $n$ gives the negative upper bound.

## Counterexample searches

[Direct enumeration and difference tests](checks/exact.py) produce
[these results](logs/exact.txt).

* The simulator tries every preference word for each length from 1 to 7, parks
  in arrival order, and compares the total, each marginal and the entire
  distribution of earlier lucky indicators under every terminal condition.
  It also deletes the actual tail requests, checks the restricted words, and
  counts all preimages of each individual shorter word.
* It checks the polynomial values and exact deficit for $2\le j\le n\le40$.
  It then tests 6,226 triples with $1\le h\le11$ and $n+h\le40$.
  Subtracting neighboring entries computes the signed differences. Dividing
  neighboring positive rational entries computes the exponentials of the
  signed log differences, so the comparison is with one and uses no rounding.

### Exploratory pairs

[The last-arrival experiment](checks/pairs.py) produces a
[separate transcript](logs/pairs.txt). It uses a standard decomposition, also
discussed in the [ProveIt report](PRIOR_ART.md). Let $C(n,S)$ count parking
words lucky at least on the indicated set of positions. Split at the last
arrival's spot $k$. That spot was vacant during all earlier arrivals, separating
the street into two independent shorter parking words with interleaved labels.
The last preference has $k$ choices if $k$ is unmarked and one choice otherwise.
With $S_{<k}$ the earlier marks and $S_{>k}-k$ the shifted later marks, the
summand for this split is

$$
\binom{n-1}{k-1}\bigl(1+(k-1)\mathbf 1_{k\notin S}\bigr)
 C(k-1,S_{<k})\,C(n-k,S_{>k}-k).
$$

Summing over $k$ gives the recurrence. The empty mark set uses the total count,
including the empty word. Direct joint counts through seven cars and one-spot
counts through 100 cars agree. The integer test
$C(n,\{i,j\})F_n-C(n,\{i\})C(n,\{j\})<0$ succeeds for all 161,700 triples
$2\le i<j\le n\le100$.

A useful caution for induction comes from $n=100$, $i=46$, $j=47$.
Given the last occupied spot $V=k$, the conditional probability for a position
$u$ is $p_{k-1}(u)$ if $u<k$, $1/k$ if $u=k$, and $p_{n-k}(u-k)$ if $u>k$.
The probability of the split is
$\binom{n-1}{k-1}kF_{k-1}F_{n-k}/F_n$. Exact fractions give

$$
3\cdot 10^{-6}<\operatorname{Cov}(\Pr(L_{46}\mid V),\Pr(L_{47}\mid V))<4\cdot 10^{-6}
$$

while the original indicator covariance lies strictly between $-15/1000$ and
$-14/1000$. Thus an induction assigning a nonpositive sign to each term in
the law of total covariance under this split would fail. The pair experiment
does not settle the general pair question.

### Exact reflection checks

[The reflection script](checks/reflection.py) and its [output](logs/reflection.txt)
check the reflected-pair proof in four ways.

* For 140 signed words through length six, direct parking, the last-arrival sum
  and the decomposition into blocks yield identical rational answers.
* Four 40 by 40 matrices use all half-words of lengths zero through three from
  a three-letter alphabet. Exact Schur complements check the even and odd
  kernels, including the subtraction of the rank-one term in the odd interior
  bound. A zero pivot requires the rest of its row to vanish.
* The conditional centering calculation is checked directly on the block
  decomposition through length 15.
* Independent last-arrival counts satisfy the quantitative bound for all
  2,401 reflected pairs through length 100. The universal statement is
  [proved in Lean](Lucky/Mirror/Result.lean#L76).

**Further finite observation.** For each of the 154,448 remaining interior
pairs through length 100, the same proposed upper bound was strictly larger
than the covariance. For all 4,851 pairs ending at the last spot there was
equality, as predicted by the conditional law. No extension of the
reflected-pair bound to arbitrary interior positions is asserted.

## Manuscript

Tectonic 0.17.0 built the [eleven-page PDF](paper/main.pdf) from
[main.tex](paper/main.tex). Every page was rendered for visual inspection.
The TeX log had no unresolved references, missing characters or overfull boxes.
The PDF uses A4 pages and embedded Latin Modern fonts. The formal statements,
finite tests and literature search have distinct scopes.
