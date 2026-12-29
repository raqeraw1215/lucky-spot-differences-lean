import Lucky.Mirror.Last

/-! The actual weighted word count satisfies the algebraic last-arrival equation. -/
namespace Lucky.Mirror
open LuckySpots Finset
noncomputable section

theorem raw_partition (u : Word) {m : ℕ} (hu : u.length = m+1) :
    (raw u : ℝ) = cut u (fun l x r =>
      ((l.length+r.length).choose l.length:ℝ) *
      (up x + l.length * dn x) * (raw l:ℝ) * (raw r:ℝ)) := by
  have a : (raw u : ℝ) = ∑ p ∈ range (m+1), ∑ w ∈ words (m+1) m,
      cut u (fun l x r => (contribution l x r p w : ℝ)) := by
    rw [raw, hu, W_last]
    simp only [W, Rat.cast_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro w hw
    exact final_partition u p (by rw [hu, (mem_words.mp hw).1])
  rw [a]
  simp_rw [sum_cut (words (m+1) m) u (fun w l x r => (contribution l x r _ w : ℝ))]
  rw [sum_cut (range (m+1)) u (fun p l x r =>
    ∑ w ∈ words (m+1) m, (contribution l x r p w:ℝ))]
  apply cut_congr
  intro l x r e
  have len : m = l.length+r.length := by rw [e] at hu; simp at hu; omega
  have eq : m+1 = l.length+1+r.length := by omega
  have part (p : ℕ) :
      (∑ w ∈ words (m+1) m, (contribution l x r p w:ℝ)) =
        ((l.length+r.length).choose l.length:ℝ) * (charge l.length x p:ℝ) *
          (raw l:ℝ)*(raw r:ℝ) := by
    have h := congrArg (Rat.cast (K := ℝ)) (contribution_sum l r x p)
    simp only [W, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] at h
    rw [eq, len]
    exact h
  simp_rw [part]
  rw [← sum_mul, ← sum_mul, ← mul_sum, ← Rat.cast_sum, sum_charge _ _ (by omega)]
  simp [up, dn]

theorem factorial_cancel (i j : ℕ) :
    ((i+j).choose i : ℝ) * (i.factorial:ℝ) * (j.factorial:ℝ) = (i+j).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ i+j by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact_mod_cast h

theorem Z_rule : LastRule Z := by
  constructor
  · simp [Z,raw,W_zero,score,wt,filled,grade]
  · funext w
    rw [Pi.add_apply, marked, marked, ← cut_add]
    cases hlen : w.length with
    | zero =>
      have e : w = [] := List.length_eq_zero_iff.mp hlen
      simp [e, D, cut]
    | succ n =>
      change (w.length:ℝ) * ((raw w:ℝ) / (w.length.factorial:ℝ)) = _
      rw [raw_partition w hlen, div_eq_mul_inv, ← mul_assoc, mul_cut, cut_mul]
      apply cut_congr
      intro l x r e
      have len : w.length = (l.length+r.length)+1 := by rw [e]; simp; omega
      simp only [D,Z, len, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have eq := factorial_cancel l.length r.length
      have hi : 0 < (l.length.factorial:ℝ) := by positivity
      have hj : 0 < (r.length.factorial:ℝ) := by positivity
      have hn : 0 < ((l.length+r.length).factorial:ℝ) := by positivity
      field_simp
      rw [← eq]
      ring

end
end Lucky.Mirror
