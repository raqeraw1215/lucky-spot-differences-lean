import Lucky.Model

/-! Deleting final-spot requests preserves the entire earlier preference word.
We count interleavings using the same word decomposition as the one-spot count. -/
namespace Lucky
open LuckySpots Finset
open scoped Classical
noncomputable section

variable {m n j : ℕ} {w : List ℕ}

/-- On a successful run, a request for the right endpoint must find it vacant. -/
private theorem final_iff_mem {L : List ℕ} (hl : ∀ x ∈ L, x ≤ n) (ha : accepted L w) :
    lucky n L w = true ↔ n ∈ w := by
  induction w generalizing L with
  | nil => simp [lucky]
  | cons p ps ih =>
    obtain ⟨hf, ha⟩ := ha
    have hs : ∀ x ∈ park p L, x ≤ n := fun x hx => hl x ((park_sublist _ _).subset hx)
    simp only [lucky, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
      ih hs ha, List.mem_cons]
    constructor
    · rintro (⟨rfl, _⟩ | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · obtain ⟨x, hx, he⟩ := hf
        exact Or.inl ⟨rfl, (le_antisymm he (hl _ hx)).symm ▸ hx⟩
      · exact Or.inr h

/-- Luck at any earlier position is preserved, even before conditioning on success. -/
theorem hit_low (hj : 1 ≤ j) (hjm : j ≤ m) (hm : m ≤ n) (w : List ℕ) :
    hit n j w ↔ hit m j (low m w) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold hit
  rw [List.range_add, lower_luck m (j-1) (by omega) (List.range m) _ w]
  · exact fun _ => List.mem_range.mp
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    omega

private theorem high_length (hw : w ∈ words (n+1) (n+1)) :
    (high n w).length + (low n w).length = n+1 := by
  have h := high_low_length n w
  rw [upper_eq, List.length_map, (mem_words.mp hw).1] at h
  exact h

private theorem high_nonempty (hw : w ∈ words (n+1) (n+1)) :
    0 < (high n w).length ↔ n ∈ w := by
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp, _⟩ := List.mem_map.mp hx
    obtain ⟨hm, he⟩ := List.mem_filter.mp hp
    have lt := (mem_words.mp hw).2 p hm
    have le : n ≤ p := of_decide_eq_true he
    exact (show p = n by omega) ▸ hm
  · intro h
    exact ⟨n-n, List.mem_map.mpr ⟨n, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩⟩

/-- Among length-(n+1) words, success and final luck are equivalent to having
exactly n lower letters constituting a parking function. -/
theorem deletion_iff (hw : w ∈ words (n+1) (n+1)) :
    (filled (n+1) w ∧ hit (n+1) (n+1) w) ↔
    (low n w).length = n ∧ filled n (low n w) := by
  have hlen := high_length hw
  have cut := full_cut n 1 w (mem_words.mp hw).1
  have lucky_iff (hf : filled (n+1) w) : hit (n+1) (n+1) w ↔ 0 < (high n w).length := by
    rw [high_nonempty hw]
    exact final_iff_mem (fun _ h => Nat.le_of_lt_succ (List.mem_range.mp h))
      ((success_iff hw).mp hf)
  constructor
  · rintro ⟨hf, h⟩
    have hp := (lucky_iff hf).mp h
    obtain ⟨hl, hu⟩ := cut.mp hf
    rw [accepted_iff_length, List.length_range] at hu
    exact ⟨by omega, hl⟩
  · rintro ⟨hl, hf⟩
    have h1 : (high n w).length = 1 := by omega
    have ha : accepted (List.range 1) (high n w) := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
      have hm : x ∈ high n w := by simp [hx]
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have hlt := (mem_words.mp hw).2 p (List.mem_filter.mp hp).1
      have hzero : p-n = 0 := by omega
      rw [hx, hzero]
      exact ⟨⟨0, by simp, le_rfl⟩, trivial⟩
    have full := cut.mpr ⟨hf, ha⟩
    exact ⟨full, (lucky_iff full).mpr (by omega)⟩

theorem count_congr {P Q : Event}
    (h : ∀ w ∈ words n n, P w ↔ Q w) : count n P = count n Q := by
  unfold count
  congr 1
  ext w
  rw [mem_filter, mem_filter]
  exact and_congr_right fun hw => and_congr_right fun _ => h w hw

private theorem count_as_sum (n : ℕ) (P : Event) :
    (count n P : ℚ) = W n n (fun w => wt (filled n w ∧ P w)) := by
  calc
    _ = ∑ w ∈ words n n, if filled n w ∧ P w then (1:ℚ) else 0 :=
      (Finset.sum_boole _ _).symm
    _ = _ := W_congr fun w _ => by
      by_cases h : filled n w ∧ P w <;> simp [wt, h]

/-- Every successful shorter word has n+1 equally weighted extensions.
The arbitrary predicate P may remember every car preference, in order. -/
theorem one_step_count (n : ℕ) (P : Event) :
    count (n+1) (fun w => hit (n+1) (n+1) w ∧ P (low n w)) = (n+1) * count n P := by
  let A : List ℕ → ℚ := fun u => wt (u.length = n ∧ filled n u ∧ P u)
  have h : (count (n+1) (fun w => hit (n+1) (n+1) w ∧ P (low n w)) : ℚ) =
      W (n+1) (n+1) (fun w => A (low n w)) := by
    rw [count_as_sum]
    apply W_congr
    intro w hw
    unfold A
    apply congrArg wt
    rw [← and_assoc, deletion_iff hw, and_assoc]
  have split := split_sum n 1 (n+1) (fun u _ => A u)
  simp only [W_const, Nat.cast_one, one_pow, one_mul] at split
  rw [split, sum_eq_single n] at h
  · have he : W n n A = (count n P : ℚ) := by
      rw [count_as_sum]
      apply W_congr
      intro w hw
      simp [A, (mem_words.mp hw).1]
    rw [he, Nat.choose_succ_self_right] at h
    exact_mod_cast h
  · intro i _ hi
    have zero : W n i A = W n i (fun _ => 0) := by
      apply W_congr
      intro w hw
      simp [A, (mem_words.mp hw).1, hi, wt]
    rw [zero, W_const, mul_zero, mul_zero]
  · simp

end
end Lucky
