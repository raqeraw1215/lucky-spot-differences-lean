import Lucky.Roots
import Lucky.Blocks
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The real continuation and its logarithmic derivative on the open ray x > j. -/
namespace Lucky
open Finset Real
noncomputable section

/-- The continuation is written in the coordinate x = n+1. -/
def logExtension (j : ℕ) (x : ℝ) : ℝ :=
  (x-j) * log (x-j) - (x-2) * log x + log ((H j).eval x) - log (2*j)

def extension (j : ℕ) (x : ℝ) : ℝ := exp (logExtension j x)

variable {j : ℕ} {z : ℕ → ℝ} {x : ℝ}

theorem Located.lt (hz : Located j z) (hx : (j:ℝ) < x) {i : ℕ} (hi : i ∈ range (j-2)) :
    z i < x := by
  have hi' := mem_range.mp hi
  have : (i:ℝ)+2 < j := by exact_mod_cast (show i+2 < j by omega)
  exact (hz i hi').2.trans (this.trans hx)

theorem H_pos (hj : 2 ≤ j) (hx : (j:ℝ) < x) : 0 < (H j).eval x := by
  obtain ⟨b, c, hb, hc, e⟩ := H_factor hj
  rw [e]
  exact mul_pos hc (prod_pos fun _ hi => sub_pos.mpr (hb.lt hx hi))

private theorem logH_deriv {c : ℝ} (hz : Located j z) (hc : 0 < c)
    (e : ∀ y : ℝ, (H j).eval y = c * ∏ i ∈ range (j-2), (y - z i)) (hx : (j:ℝ) < x) :
    HasDerivAt (fun y => log ((H j).eval y)) (∑ i ∈ range (j-2), (x - z i)⁻¹) x := by
  have hs : HasDerivAt (fun y => ∑ i ∈ range (j-2), log (y - z i))
      (∑ i ∈ range (j-2), (x - z i)⁻¹) x := by
    refine HasDerivAt.fun_sum (A := fun i (y : ℝ) => log (y - z i)) ?_
    intro i hi
    simpa only [one_div] using
      ((hasDerivAt_id' x).sub_const (z i)).log (sub_pos.mpr (hz.lt hx hi)).ne'
  apply (hs.const_add (log c)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  have hne : ∀ i ∈ range (j-2), y - z i ≠ 0 :=
    fun _ hi => (sub_pos.mpr (hz.lt hy hi)).ne'
  rw [e, log_mul hc.ne' (prod_ne_zero_iff.mpr hne), log_prod hne]

/-- A strictly completely monotone negative logarithmic derivative. -/
theorem log_slope (hj : 2 ≤ j) :
    ∃ g, NegSlope j (logExtension j) g ∧ AllCM j g := by
  obtain ⟨z, c, hz, hc, e⟩ := H_factor hj
  have hu : ∀ i < j-2, z i ≤ (i:ℝ)+2 := fun i hi => (hz i hi).2.le
  refine ⟨slopeSum j z, ?_, slopeSum_cm hj hu⟩
  intro x hx
  have h₁ : x-j ≠ 0 := (sub_pos.mpr hx).ne'
  have h₂ : x ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg _) hx).ne'
  have id' := hasDerivAt_id' x
  have du := id'.sub_const (j:ℝ)
  have a := du.mul (du.log h₁)
  have b := (id'.sub_const 2).mul (id'.log h₂)
  have d := ((a.sub b).add (logH_deriv hz hc e hx)).sub_const (log (2*j))
  rw [slopeSum_eq hj hu hx]
  convert! d using 1
  simp only [one_mul]
  field_simp
  ring

/-- Arbitrary positive real steps, with no zero-order sign imposed on the logarithm. -/
theorem real_log_differences (hj : 2 ≤ j) (hx : (j:ℝ) < x) {ds : List ℝ}
    (hne : ds ≠ []) (hs : ∀ t ∈ ds, 0 < t) : 0 < drops ds (logExtension j) x := by
  obtain ⟨_, d, h⟩ := log_slope hj
  exact d.drops_pos h hne hs hx

/-- Every positive real power of the continuation has strict alternating signs. -/
theorem power_cm (hj : 2 ≤ j) {t : ℝ} (ht : 0 < t) :
    AllCM j (fun y => (extension j y)^t) := by
  obtain ⟨_, d, h⟩ := log_slope hj
  have he : (fun y => (extension j y)^t) = fun y => exp (t * logExtension j y) := by
    funext y
    rw [extension, rpow_def_of_pos (exp_pos _), log_exp, mul_comm]
  rw [he]
  exact (d.scale t).exp (h.scale ht)

theorem real_power_differences (hj : 2 ≤ j) (hx : (j:ℝ) < x) {t : ℝ} (ht : 0 < t)
    {ds : List ℝ} (hs : ∀ d ∈ ds, 0 < d) :
    0 < drops ds (fun y => (extension j y)^t) x :=
  (power_cm hj ht).drops_pos hs hx

end
end Lucky
