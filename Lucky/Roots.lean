import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The polynomial part of the one-spot deficit has one root per open unit interval. -/
namespace Lucky
open Finset Polynomial
noncomputable section

/-- The polynomial variable is the street length plus one. -/
def H (j : ℕ) : ℝ[X] :=
  ∑ k ∈ range (j-1), C ((j:ℝ)^k / k.factorial) *
    ((descPochhammer ℝ k).comp (X - C 1) * (X - C (j:ℝ))^(j-2-k))

theorem H_degree_le (j : ℕ) : (H j).natDegree ≤ j-2 := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have := mem_range.mp hk
  refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_comp, descPochhammer_natDegree, natDegree_pow, natDegree_X_sub_C,
    natDegree_X_sub_C, mul_one, mul_one]
  omega

theorem H_nat (j n : ℕ) :
    (H j).eval ((n:ℝ)+1) =
      ∑ k ∈ range (j-1), (n.choose k : ℝ) * (j:ℝ)^k * ((n:ℝ)+1-j)^(j-2-k) := by
  rw [H, eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, eval_mul, eval_comp, eval_sub, eval_X, eval_C,
    add_sub_cancel_right, eval_pow, eval_sub, eval_X, eval_C,
    Nat.cast_choose_eq_descPochhammer_div]
  ring

/-- At X = i+1 the terms beyond i disappear, so the full binomial expansion applies. -/
theorem H_sample {j i : ℕ} (hi : i ≤ j-2) (hj : 2 ≤ j) :
    (H j).eval ((i:ℝ)+1) = ((i:ℝ)+1)^i * ((i:ℝ)+1-j)^(j-2-i) := by
  rw [H_nat]
  have hs : range (i+1) ⊆ range (j-1) := range_mono (by omega)
  have hb : ((i:ℝ)+1)^i = ((j:ℝ) + ((i:ℝ)+1-j))^i := by congr 1; ring
  rw [hb, add_pow, sum_mul]
  symm
  apply sum_subset_zero_on_sdiff hs
  · intro k hk
    have h := mem_sdiff.mp hk
    have : i < k := by have := h.2; simp only [mem_range] at this; omega
    simp [Nat.choose_eq_zero_of_lt this]
  · intro k hk
    have := mem_range.mp hk
    rw [show j-2-k = (i-k) + (j-2-i) by omega, pow_add]
    ring

theorem H_positive_last {j : ℕ} (hj : 2 ≤ j) :
    0 < (H j).eval (((j-2:ℕ):ℝ)+1) := by
  rw [H_sample le_rfl hj, Nat.sub_self, pow_zero, mul_one]
  positivity

theorem H_changes_sign {j i : ℕ} (hi : i < j-2) :
    (H j).eval ((i:ℝ)+1) * (H j).eval ((i:ℝ)+2) < 0 := by
  have hj : 2 ≤ j := by omega
  rw [show (i:ℝ)+2 = ((i+1:ℕ):ℝ)+1 by push_cast; ring,
    H_sample hi.le hj, H_sample (show i+1 ≤ j-2 by omega) hj]
  push_cast
  let u : ℝ := (i:ℝ)+1-j
  let v : ℝ := (i:ℝ)+1+1-j
  have h : (i:ℝ)+1+1 < j := by exact_mod_cast (show i+1+1 < j by omega)
  have hu : u < 0 := by dsimp [u]; linarith
  have hv : v < 0 := by dsimp [v]; linarith
  let r := j-2-(i+1)
  have hp : 0 < (u*v)^r := pow_pos (mul_pos_of_neg_of_neg hu hv) _
  have hq : 0 < ((i:ℝ)+1)^i * ((i:ℝ)+1+1)^(i+1) := by positivity
  convert! mul_neg_of_pos_of_neg (mul_pos hq hp) hu using 1
  rw [show j-2-i = r+1 by dsimp [r]; omega, pow_succ u, mul_pow]
  dsimp only [r, u, v]
  ring

theorem H_root {j i : ℕ} (hi : i < j-2) :
    ∃ t : ℝ, t ∈ Set.Ioo ((i:ℝ)+1) ((i:ℝ)+2) ∧ (H j).eval t = 0 := by
  have h : (i:ℝ)+1 ≤ (i:ℝ)+2 := by linarith
  have hc := (H j).continuous.continuousOn (s := Set.Icc ((i:ℝ)+1) ((i:ℝ)+2))
  rcases mul_neg_iff.mp (H_changes_sign hi) with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact intermediate_value_Ioo' h hc (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hn, hp⟩)
  · exact intermediate_value_Ioo h hc (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hn, hp⟩)

/-- The offset i corresponds to the open interval (i+1,i+2). -/
def Located (j : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i < j-2, b i ∈ Set.Ioo ((i:ℝ)+1) ((i:ℝ)+2)

theorem Located.inj {j : ℕ} {b : ℕ → ℝ} (h : Located j b)
    {i k : ℕ} (hi : i < j-2) (hk : k < j-2) (e : b i = b k) : i = k := by
  have hi' := h i hi
  have hk' := h k hk
  rcases lt_trichotomy i k with hl|hl|hl
  · have : (i:ℝ)+1 ≤ k := by exact_mod_cast hl
    linarith [hi'.2, hk'.1]
  · exact hl
  · have : (k:ℝ)+1 ≤ i := by exact_mod_cast hl
    linarith [hk'.2, hi'.1]

/-- Equality of multisets certifies simplicity and exhausts all available degree. -/
theorem H_roots {j : ℕ} (hj : 2 ≤ j) :
    ∃ b, Located j b ∧ (H j).roots = (range (j-2)).val.map b ∧
      (H j).roots.Nodup ∧ (H j).natDegree = j-2 := by
  choose! b hb hr using fun i (hi : i < j-2) => H_root hi
  have loc : Located j b := hb
  have nz : H j ≠ 0 := by
    intro e
    have := H_positive_last hj
    simp [e] at this
  let s := (range (j-2)).val.map b
  have nd : s.Nodup := by
    apply Multiset.Nodup.map_on _ (range (j-2)).nodup
    intro i hi k hk e
    exact loc.inj (mem_range.mp hi) (mem_range.mp hk) e
  have le : s ≤ (H j).roots := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots nz).mpr (hr i (mem_range.mp hi))
  have card : s.card = j-2 := by simp [s]
  have eq := Multiset.eq_of_le_of_card_le le
    ((card_roots' _).trans ((H_degree_le j).trans card.ge))
  have dg := card_roots' (H j)
  rw [← eq, card] at dg
  exact ⟨b, loc, eq.symm, eq ▸ nd, le_antisymm (H_degree_le _) dg⟩

theorem H_factor {j : ℕ} (hj : 2 ≤ j) :
    ∃ (b : ℕ → ℝ) (c : ℝ), Located j b ∧ 0 < c ∧
      ∀ x : ℝ, (H j).eval x = c * ∏ i ∈ range (j-2), (x - b i) := by
  obtain ⟨b, loc, roots, _, deg⟩ := H_roots hj
  have full : (H j).roots.card = (H j).natDegree := by rw [deg, roots]; simp
  have fac := C_leadingCoeff_mul_prod_multiset_X_sub_C full
  rw [roots, Multiset.map_map] at fac
  change C (H j).leadingCoeff * (∏ i ∈ range (j-2), (X - C (b i))) = H j at fac
  have ev (x : ℝ) : (H j).eval x = (H j).leadingCoeff * ∏ i ∈ range (j-2), (x - b i) := by
    have h := congrArg (Polynomial.eval x) fac.symm
    simpa only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] using h
  refine ⟨b, _, loc, ?_, ev⟩
  have hp := H_positive_last hj
  rw [ev] at hp
  have pos : 0 < ∏ i ∈ range (j-2), ((((j-2:ℕ):ℝ)+1) - b i) := by
    refine prod_pos fun i hi => sub_pos.mpr ?_
    have hi' := mem_range.mp hi
    have : (i:ℝ)+1 ≤ ((j-2:ℕ):ℝ) := by exact_mod_cast hi'
    linarith [(loc i hi').2]
  exact pos_of_mul_pos_left hp pos.le

end
end Lucky
