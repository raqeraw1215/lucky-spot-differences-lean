import Lucky.Calculus
import Mathlib.Tactic.FieldSimp

/-! A finite decomposition for the negative logarithmic derivative. -/
namespace Lucky
open Finset Real
noncomputable section

variable {a k b : ℝ}

theorem pole_cm (hk : k ≤ a) : AllCM a (fun x => (x-k)⁻¹) := by
  have pos : ∀ x, a < x → 0 < (x-k)⁻¹ := fun x hx => inv_pos.mpr (sub_pos.mpr (hk.trans_lt hx))
  intro r
  induction r with
  | zero => exact pos
  | succ r ih =>
    refine ⟨pos, _, ?_, ih.mul ih⟩
    intro x hx
    have h := ((hasDerivAt_id' x).sub_const k).inv (sub_pos.mpr (hk.trans_lt hx)).ne'
    simpa only [div_eq_mul_inv, sq, mul_inv, neg_mul, one_mul] using! h

/-- Error made by using the left endpoint on one unit interval. -/
def unitGap (k x : ℝ) := log (x-k) - log (x-(k+1)) - (x-k)⁻¹

theorem unitGap_cm (hk : k+1 ≤ a) : AllCM a (unitGap k) := by
  have le : k ≤ a := by linarith
  refine allCM_of_slope ?_ ?_ ((pole_cm hk).mul ((pole_cm le).mul (pole_cm le)))
  · intro x hx
    have hu : 0 < x-k := by linarith
    have hv : 0 < x-(k+1) := by linarith
    have lt : (x-(k+1))/(x-k) < 1 := (div_lt_one hu).mpr (by linarith)
    have h := log_lt_sub_one_of_pos (div_pos hv hu) lt.ne
    rw [log_div hv.ne' hu.ne'] at h
    have he : (x-(k+1))/(x-k) - 1 = -(x-k)⁻¹ := by field_simp; ring
    rw [he] at h
    unfold unitGap
    linarith
  · intro x hx
    have hu : x-k ≠ 0 := by linarith
    have hv : x-(k+1) ≠ 0 := by linarith
    have du := (hasDerivAt_id' x).sub_const k
    have dv := (hasDerivAt_id' x).sub_const (k+1)
    convert! ((du.log hu).sub (dv.log hv)).sub (du.inv hu) using 1
    field_simp
    ring

/-- Replacing k by a smaller pole in the subtracted term adds a positive product. -/
def block (k b x : ℝ) := unitGap k x + (k-b) * ((x-k)⁻¹ * (x-b)⁻¹)

theorem block_cm (hk : k+1 ≤ a) (hb : b ≤ k) : AllCM a (block k b) := by
  rcases hb.eq_or_lt with rfl|hlt
  · have e : block b b = unitGap b := by funext x; simp [block]
    rw [e]
    exact unitGap_cm hk
  · have hk' : k ≤ a := by linarith
    exact (unitGap_cm hk).add (((pole_cm hk').mul (pole_cm (hb.trans hk'))).scale
      (sub_pos.mpr hlt))

theorem block_eq {x : ℝ} (hk : k < x) (hb : b ≤ k) :
    block k b x = log (x-k) - log (x-(k+1)) - (x-b)⁻¹ := by
  have h₁ := (sub_pos.mpr hk).ne'
  have h₂ := (sub_pos.mpr (hb.trans_lt hk)).ne'
  unfold block unitGap
  field_simp
  ring

/-- A nonempty finite sum of strictly completely monotone functions. -/
theorem sum_cm {f : ℕ → ℝ → ℝ} {s : Finset ℕ} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, AllCM a (f i)) : AllCM a (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have h := hf i (by simp)
    by_cases he : s.Nonempty
    · simp only [sum_insert hi]
      exact h.add (ih he fun k hk => hf k (by simp [hk]))
    · rw [not_nonempty_iff_eq_empty.mp he]
      simpa using h

/-- Two poles at zero correspond to the exponent x-2 in the denominator. -/
def offset (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => z n

def slopeSum (j : ℕ) (z : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ range j, block k (offset z k) x

variable {j : ℕ} {z : ℕ → ℝ}

theorem offset_le (hz : ∀ i < j-2, z i ≤ (i:ℝ)+2) (k : ℕ) (hk : k < j) :
    offset z k ≤ (k:ℝ) := by
  match k with
  | 0 => simp [offset]
  | 1 => simp [offset]
  | i+2 =>
    simpa [offset] using hz i (by omega)

theorem slopeSum_cm (hj : 2 ≤ j) (hz : ∀ i < j-2, z i ≤ (i:ℝ)+2) :
    AllCM j (slopeSum j z) := by
  apply sum_cm (f := fun k => block k (offset z k)) (s := range j)
    ⟨0, mem_range.mpr (by omega)⟩
  intro k hk
  have hi := mem_range.mp hk
  exact block_cm (by exact_mod_cast (show k+1 ≤ j from hi)) (offset_le hz k hi)

theorem slopeSum_eq (hj : 2 ≤ j) (hz : ∀ i < j-2, z i ≤ (i:ℝ)+2)
    {x : ℝ} (hx : (j:ℝ) < x) :
    slopeSum j z x = log x - log (x-j) - (2/x + ∑ i ∈ range (j-2), (x-z i)⁻¹) := by
  have sum₁ : (∑ k ∈ range j, (log (x-k) - log (x-((k:ℝ)+1)))) =
      log x - log (x-j) := by
    simpa using sum_range_sub' (fun k : ℕ => log (x-k)) j
  have sum₂ : (∑ k ∈ range j, (x-offset z k)⁻¹) =
      2/x + ∑ i ∈ range (j-2), (x-z i)⁻¹ := by
    conv_lhs => rw [show j = 2+(j-2) by omega, sum_range_add]
    simp only [sum_range_succ, sum_range_zero, offset, zero_add, sub_zero,
      show ∀ i : ℕ, 2+i = i+2 from Nat.add_comm 2]
    ring
  rw [← sum₁, ← sum₂, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hi := mem_range.mp hk
  exact block_eq ((show (k:ℝ)<j by exact_mod_cast hi).trans hx) (offset_le hz k hi)

end
end Lucky
