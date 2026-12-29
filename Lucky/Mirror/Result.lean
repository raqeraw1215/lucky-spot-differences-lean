import Lucky.Mirror.Center
import Lucky.Mirror.Positive

/-! Negative covariance at reflected pairs, including a quantitative bound. -/
namespace Lucky.Mirror
noncomputable section

private theorem safe_cut (u : Word) (hs : ∀ x ∈ u, roof x = up x)
    (f g : Series) :
    cut u (fun l x r => f l * (roof x - up x) * g r) = 0 := by
  apply cut_eq_zero
  intro l x r e
  rw [hs x (by rw [e]; simp), sub_self, mul_zero, zero_mul]

private theorem safe_blanks (n : ℕ) : ∀ x ∈ blanks n, roof x = up x := by
  intro x hx
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
  rfl

private theorem safe_one (a b : ℕ) (q : ℚ) : ∀ x ∈ one a b q, roof x = up x := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact safe_blanks a x h
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  exact safe_blanks b x h

theorem singleton_correction {P : Series}
    (e : P = Z + Z ⋄ atom (fun x => roof x - up x) ⋄ P) (a b : ℕ) (q : ℚ) :
    P (pair a b q) = Z (pair a b q) + Z (one a b q) * Z (blanks a) := by
  have h : P (blanks a) = Z (blanks a) := by
    have r := congrFun e (blanks a)
    rw [Pi.add_apply, marked, safe_cut _ (safe_blanks a), add_zero] at r
    exact r
  have r := congrFun e (pair a b q)
  let x := flip (center q)
  have hx : roof x - up x = 1 := by
    simp [roof, up, x, flip, center]
  rw [Pi.add_apply, marked, pair, cut_append,
    safe_cut _ (safe_one a b q) Z (fun u => P (u ++ flip (center q)::blanks a)),
    zero_add, cut, safe_cut _ (safe_blanks a)
      (fun l => Z (one a b q ++ flip (center q)::l)) P, add_zero,
    List.append_nil, h, hx, mul_one] at r
  exact r

theorem reflected_pair (a b : ℕ) (q : ℚ) :
    ∃ l m : Word, (m = [] ∨ m = [plain]) ∧ pair a b q = l ++ (m ++ rev l) := by
  let t := b/2
  let d := b%2
  have eq : b = t+(d+t) := by dsimp [d, t]; omega
  refine ⟨one a t q, blanks d, ?_, ?_⟩
  · rcases (show d = 0 ∨ d = 1 by dsimp [d]; omega) with hd|hd
    · left; rw [hd]; rfl
    · right; rw [hd]; rfl
  · unfold pair one
    rw [eq, blanks_add t (d+t), blanks_add d t]
    simp only [rev_append, rev_cons, rev_blanks, List.append_assoc, List.cons_append,
      List.nil_append]

theorem reflected_nonnegative (a b : ℕ) (q : ℚ) :
    0 ≤ Z (pair a b q) + Z (one a b q) * Z (blanks a) := by
  obtain ⟨V,J,P,K,h,g,e⟩ := tilings Z_rule
  rw [← singleton_correction e]
  obtain ⟨l,m,hm,he⟩ := reflected_pair a b q
  rw [he]
  exact reflection_diagonal h g l m hm

end
end Lucky.Mirror

namespace Lucky
open Mirror

/-- For reflected positions, the negative covariance is bounded away from zero
by an explicit positive multiple of the length increment. -/
theorem reflected_bound {i j n : ℕ} (hi : 2 ≤ i) (hij : i < j) (hs : i+j = n+1) :
    cov n (indicator (hit n i)) (indicator (hit n j)) ≤
      -(Mirror.norm (j-1) * Mirror.norm (n-j) / Mirror.norm n) * (p i n - p i (j-1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a+1 := ⟨i-1, by omega⟩
  let b := j-(a+1)-1
  have hj : a+1+b+1 = j := by dsimp [b]; omega
  have hn : j+a = n := by omega
  obtain ⟨q,hq⟩ := rational_p n (a+1)
  have h := reflected_nonnegative a b q
  rw [Z_pair a b q hj hn hq, Z_one a b q (show a+1+b = j-1 by omega),
    Z_blanks a (by omega), hq] at h
  rw [show n-j = a by omega, ← neg_div, div_mul_eq_mul_div]
  apply (le_div_iff₀ (norm_pos (by omega))).mpr
  linarith only [h]

/-- Every pair of distinct reflected positions other than the endpoint pair
has strictly negative covariance. -/
theorem cov_reflected_neg {i j n : ℕ} (hi : 2 ≤ i) (hij : i < j) (hs : i+j = n+1) :
    cov n (indicator (hit n i)) (indicator (hit n j)) < 0 := by
  refine (reflected_bound hi hij hs).trans_lt (mul_neg_of_neg_of_pos ?_ ?_)
  · exact neg_neg_of_pos (div_pos
      (mul_pos (norm_pos (by omega)) (norm_pos (by omega))) (norm_pos (by omega)))
  · exact sub_pos.mpr (strict_increase hi (by omega) (by omega))

end Lucky
