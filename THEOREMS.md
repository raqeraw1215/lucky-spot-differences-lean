# Manuscript and Lean declarations

The [paper](paper/main.pdf) uses one-based spots. In the namespace `Lucky`,
`p j n` is the probability at the fixed spot j on a street of length n,
`D j n` is its deficit, and `delta h f n` is the forward difference of order h.
Only values at lengths at least j occur in the conclusions. The entry point is
[`Lucky.lucky_spot_theorem`](Lucky.lean#L25).

## Parking and enumeration

| Manuscript claim | Lean declaration or definition | Source |
|---|---|---|
| Word, first available place, vacancy list, lucky event | `LuckySpots.words`, `park`, `vacant`, `lucky` | [Statement](vendor/romman/conjectures/LuckySpots/Statement.lean) |
| Each request can park iff the street fills for a length-n word | `success_iff`, using `LuckySpots.accepted_iff_length` | [Model](Lucky/Model.lean#L48), [Parking](vendor/romman/conjectures/LuckySpots/Parking.lean) |
| Uniform probabilities, one-based positions, conditional probability | `count`, `hit`, `tail`, `prob`, `given`, `p`, `D`, `count_hit` | [Model](Lucky/Model.lean#L12) |
| Proposition 3, total and one-spot count | `LuckySpots.total_card`, `LuckySpots.closed_formula` | [Global](vendor/romman/conjectures/LuckySpots/Global.lean), [Solution](vendor/romman/conjectures/LuckySpots/Solution.lean) |
| Proposition 3, real cast and first spot | `prob_formula`, `first_spot` | [Model](Lucky/Model.lean#L52) |
| Equation (5), the exact deficit | `deficit_formula` | [Model](Lucky/Model.lean#L70) |

## Roots, derivatives and differences

| Manuscript claim | Lean declaration | Source |
|---|---|---|
| Polynomial and values on the two integer ranges | `H`, `H_nat`, `H_sample` | [Roots](Lucky/Roots.lean#L19) |
| Lemma 4, root intervals, degree and simplicity | `H_changes_sign`, `H_root`, `H_roots` | [Roots](Lucky/Roots.lean#L66) |
| Lemma 4, positive leading coefficient and positivity on the ray | `H_factor`, `H_pos` | [Roots](Lucky/Roots.lean#L135), [Profile](Lucky/Profile.lean#L24) |
| Complete monotonicity through every finite order | `NegSlope`, `StrictCM`, `AllCM` | [Calculus](Lucky/Calculus.lean#L13) |
| Lemma 5, one interval and the telescoping sum | `unitGap_cm`, `block_eq`, `slopeSum_cm`, `slopeSum_eq` | [Blocks](Lucky/Blocks.lean#L23) |
| Lemma 5, negative logarithmic derivative | `log_slope` | [Profile](Lucky/Profile.lean#L45) |
| Theorem 6, products, exponential and positive real powers | `StrictCM.mul`, `NegSlope.exp`, `power_cm` | [Calculus](Lucky/Calculus.lean#L48), [Profile](Lucky/Profile.lean#L71) |
| Theorem 6 with Mathlib's iterated derivative | `real_derivatives` | [Operators](Lucky/Operators.lean#L36) |
| Theorem 6, arbitrary positive steps | `NegSlope.decreases`, `StrictCM.drop`, `real_log_differences`, `real_power_differences` | [Calculus](Lucky/Calculus.lean#L112), [Profile](Lucky/Profile.lean#L65) |
| Sampling at length plus one and identifying the sign | `log_match`, `extension_match`, `unit_steps` | [Differences](Lucky/Differences.lean#L21) |
| Theorem 1, including n = j and j = 2 | `deficit_pos`, `log_differences`, `power_differences`, `deficit_differences`, `higher_differences` | [Differences](Lucky/Differences.lean), [Lucky](Lucky.lean#L16) |
| Theorem 1 with Mathlib's forward difference | `delta_eq_fwdDiff`, `powered_forward` | [Operators](Lucky/Operators.lean) |

In the proof of Lemma 4, `b i` in Lean denotes the root in the interval
(i+1,i+2). Thus `b 0` corresponds to the first root in the paper. The Lean
extension is the exponential of the expanded logarithm. `log_match` and
`extension_match` identify both expressions at every admissible sample.

## Dependence

| Manuscript claim | Lean declaration | Source |
|---|---|---|
| Lemma 7, earlier lucky events and deletion criterion | `hit_low`, `deletion_iff` | [Deletion](Lucky/Deletion.lean#L32) |
| Lemma 7, equal insertion multiplicity | `one_step_count` for every predicate on the lower word | [Deletion](Lucky/Deletion.lean#L109) |
| Equation (7) and positivity | `tail_count`, `tail_size`, `tail_pos`, `tail_probability` | [Conditioning](Lucky/Conditioning.lean#L36) |
| Theorem 2, whole remaining word and marginal | `conditioned_word`, `tail_identity` | [Conditioning](Lucky/Conditioning.lean#L85) |
| Theorem 2, strict comparison and equality at the first spot | `strict_increase`, `tail_strict`, `first_equality` | [Differences](Lucky/Differences.lean#L81), [Conditioning](Lucky/Conditioning.lean#L108) |
| Indicator covariance in the uniform experiment | `mean`, `indicator`, `cov`, `mean_indicator`, `cov_indicators` | [Conditioning](Lucky/Conditioning.lean#L118) |
| Zero at spot one, strict negativity for a tail and the last spot | `cov_first_zero`, `cov_tail_neg`, `cov_last_neg` | [Conditioning](Lucky/Conditioning.lean#L138) |

The manuscript describes the inverse insertion as a bijection. Lean proves its
counting content for every predicate via an interleaving sum, together with
the word-level criterion and preservation of all earlier marks. The finite
experiments and the historical search are separate from the Lean results.

## Reflected spots

Here the short names are in `Lucky.Mirror` unless the full name is given.
The indicator variables and their covariance are the ones defined for Theorem 2.

| Manuscript claim | Lean declarations | Source |
|---|---|---|
| Equation (9), labeled scores and the last vacancy | `grade_split`, `W_last`, `vacancy_cut`, `grade_last` | [Score](Lucky/Mirror/Score.lean) |
| Interleavings, final request weight, normalization | `final_partition`, `contribution_sum`, `sum_charge`, `raw_partition`, `Z_rule` | [Last](Lucky/Mirror/Last.lean), [Enumeration](Lucky/Mirror/Enumeration.lean) |
| Convolution, length derivation and kernel algebra | `conv_assoc`, `marked`, `D_conv`, `renewal_exists`, `kernel_deriv` | [Words](Lucky/Mirror/Words.lean), [Series](Lucky/Mirror/Series.lean) |
| Lemma 9, including (10) and (11) | `tilings`, `Renewal.split`, `inner_rev`, `outer_rev` | [Tiles](Lucky/Mirror/Tiles.lean) |
| Finite combinations of half-words and integral interchange | `Supported`, `Supported.integrate`, `Supported.lower` | [Forms](Lucky/Mirror/Forms.lean) |
| Equations (12) and (13) | `Tiling.even`, `Tiling.odd`, `Tiling.even_quad`, `Tiling.odd_quad` | [Boundary](Lucky/Mirror/Boundary.lean), [Quadratic](Lucky/Mirror/Quadratic.lean) |
| Lemma 10 and (14) | `reflection_psd`, `reflection_diagonal` | [Positive](Lucky/Mirror/Positive.lean) |
| Centered indicator product and the single exceptional exterior weight | `Z_one`, `Z_pair`, `singleton_correction`, `reflected_nonnegative` | [Center](Lucky/Mirror/Center.lean), [Result](Lucky/Mirror/Result.lean) |
| Theorem 8, bound and strict sign | `Lucky.reflected_bound`, `Lucky.cov_reflected_neg` | [Result](Lucky/Mirror/Result.lean#L76) |

The normalized total $z_k$ is `Lucky.Mirror.norm k`. The inner and exterior
sums $Q,Y$ of Lemma 9 are the witnesses called `V` and `P` in the code.
The finite signed combinations are represented by linear evaluations on word
functions, with the maximum length as an explicit induction parameter.

[Audit.lean](Audit.lean) queries the headline declarations. The checked output
is in [logs/verification.txt](logs/verification.txt).
