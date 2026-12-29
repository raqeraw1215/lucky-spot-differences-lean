import Lucky.Deletion
import Lucky.Differences

/-! Exact conditional distribution under luck of a terminal interval. -/
namespace Lucky
open LuckySpots Finset
open scoped Classical
noncomputable section

variable {m n j : ℕ}

private theorem low_twice (hm : m ≤ n) (w : List ℕ) : low m (low n w) = low m w := by
  unfold low
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hx : x < m
  · simp [hx, hx.trans_le hm]
  · simp [hx]

private theorem tail_step (hm : m ≤ n) (w : List ℕ) :
    tail (n+1) m w ↔ hit (n+1) (n+1) w ∧ tail n m (low n w) := by
  constructor
  · intro h
    refine ⟨h (n+1) (by omega) le_rfl, ?_⟩
    intro k hk hkn
    exact (hit_low (by omega) hkn (by omega : n ≤ n+1) w).mp (h k hk (by omega))
  · rintro ⟨last, earlier⟩ k hk hkn
    rcases Nat.eq_or_lt_of_le hkn with rfl|lt
    · exact last
    · exact (hit_low (by omega) (by omega : k ≤ n) (by omega : n ≤ n+1) w).mpr
        (earlier k hk (by omega))

/-- Exact uniformity for every predicate on the shorter word. This equality is
cross-multiplied, so no natural-number division or convention on zero is involved. -/
theorem tail_count (hm : m ≤ n) (P : Event) :
    m.factorial * count n (fun w => tail n m w ∧ P (low m w)) =
      n.factorial * count m P := by
  induction n, hm using Nat.le_induction with
  | base =>
    congr 1
    apply count_congr
    intro w hw
    have lo : low m w = w := List.filter_eq_self.mpr
      (fun _ hx => decide_eq_true ((mem_words.mp hw).2 _ hx))
    have ht : tail m m w := by intro k hk hkm; omega
    simp [ht, lo]
  | succ n hm ih =>
    have he :
        count (n+1) (fun w => tail (n+1) m w ∧ P (low m w)) =
        count (n+1) (fun w => hit (n+1) (n+1) w ∧
          (tail n m (low n w) ∧ P (low m (low n w)))) := by
      apply count_congr
      intro w _
      rw [tail_step hm, low_twice hm, and_assoc]
    rw [he, one_step_count n (fun u => tail n m u ∧ P (low m u)), Nat.factorial_succ]
    rw [mul_left_comm, ih, mul_assoc]

theorem tail_size (hm : m ≤ n) :
    m.factorial * count n (tail n m) = n.factorial * totalNumber m := by
  simpa only [and_true, count_true] using tail_count hm (fun _ => True)

theorem tail_count_pos (hm₀ : 0 < m) (hm : m ≤ n) : 0 < count n (tail n m) := by
  have ht : 0 < totalNumber m := by exact_mod_cast total_pos hm₀
  have h := Nat.mul_pos (Nat.factorial_pos n) ht
  rw [← tail_size hm] at h
  exact Nat.pos_of_mul_pos_left h

theorem tail_pos (hm₀ : 0 < m) (hm : m ≤ n) : 0 < prob n (tail n m) :=
  div_pos (by exact_mod_cast tail_count_pos hm₀ hm) (total_pos (hm₀.trans_le hm))

theorem tail_probability (hm₀ : 0 < m) (hm : m ≤ n) :
    prob n (tail n m) = ((n.factorial : ℝ) * (totalNumber m : ℝ)) /
      ((m.factorial : ℝ) * (totalNumber n : ℝ)) := by
  have h : (m.factorial : ℝ) * count n (tail n m) = (n.factorial : ℝ) * totalNumber m :=
    by exact_mod_cast tail_size hm
  have h₁ := total_pos (hm₀.trans_le hm)
  have h₂ : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  unfold prob
  rw [← h]
  field_simp

/-- Conditioning on a lucky tail and deleting all its requests gives precisely
the uniform probability measure on shorter parking words. -/
theorem conditioned_word (hm₀ : 0 < m) (hm : m ≤ n) (P : Event) :
    given n (fun w => P (low m w)) (tail n m) = prob m P := by
  have eq : count n (fun w => P (low m w) ∧ tail n m w) =
      count n (fun w => tail n m w ∧ P (low m w)) :=
    count_congr (fun _ _ => and_comm)
  have hh : count n (fun w => tail n m w ∧ P (low m w)) * totalNumber m =
      count m P * count n (tail n m) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
    rw [← mul_assoc, tail_count hm, mul_left_comm m.factorial, tail_size hm]
    ring
  unfold given prob
  rw [eq, div_div_div_cancel_right₀ (total_pos (hm₀.trans_le hm)).ne',
    div_eq_div_iff (show (count n (tail n m) : ℝ) ≠ 0 by
      exact_mod_cast (tail_count_pos hm₀ hm).ne') (total_pos hm₀).ne']
  exact_mod_cast hh

theorem tail_identity (hj : 1 ≤ j) (hjm : j ≤ m) (hm : m ≤ n) :
    given n (hit n j) (tail n m) = p j m := by
  have eq : hit n j = fun w => hit m j (low m w) :=
    funext fun w => propext (hit_low hj hjm hm w)
  rw [eq]
  exact conditioned_word (by omega) hm (hit m j)

theorem tail_strict (hj : 2 ≤ j) (hjm : j ≤ m) (hm : m < n) :
    0 < prob n (tail n m) ∧ given n (hit n j) (tail n m) = p j m ∧ p j m < p j n :=
  ⟨tail_pos (by omega) hm.le, tail_identity (by omega) hjm hm.le, strict_increase hj hjm hm⟩

theorem first_equality (hm₀ : 1 ≤ m) (hm : m ≤ n) :
    0 < prob n (tail n m) ∧ given n (hit n 1) (tail n m) = 1 ∧ p 1 m = 1 ∧ p 1 n = 1 :=
  ⟨tail_pos hm₀ hm, (tail_identity le_rfl hm₀ hm).trans (first_spot hm₀),
    first_spot hm₀, first_spot (hm₀.trans hm)⟩

/-- Explicit finite expectations of real variables under the uniform parking law. -/
def mean (n : ℕ) (f : List ℕ → ℝ) : ℝ :=
  (∑ w ∈ (words n n).filter (filled n), f w) / totalNumber n

def indicator (P : Event) (w : List ℕ) : ℝ := if P w then 1 else 0

def cov (n : ℕ) (f g : List ℕ → ℝ) : ℝ :=
  mean n (fun w => f w * g w) - mean n f * mean n g

theorem mean_indicator (n : ℕ) (P : Event) : mean n (indicator P) = prob n P := by
  unfold mean indicator prob count
  rw [sum_boole, filter_filter]

theorem cov_indicators (n : ℕ) (P Q : Event) :
    cov n (indicator P) (indicator Q) =
      prob n (fun w => P w ∧ Q w) - prob n P * prob n Q := by
  have eq : (fun w => indicator P w * indicator Q w) = indicator (fun w => P w ∧ Q w) := by
    funext w
    by_cases h : P w <;> simp [indicator, h]
  rw [cov, eq, mean_indicator, mean_indicator, mean_indicator]

theorem cov_first_zero (hm₀ : 1 ≤ m) (hm : m ≤ n) :
    cov n (indicator (hit n 1)) (indicator (tail n m)) = 0 := by
  obtain ⟨hp, he, _, hu⟩ := first_equality hm₀ hm
  have e := (div_eq_iff hp.ne').mp he
  rw [cov_indicators, e, show prob n (hit n 1) = 1 from hu, sub_self]

theorem cov_tail_neg (hj : 2 ≤ j) (hjm : j ≤ m) (hm : m < n) :
    cov n (indicator (hit n j)) (indicator (tail n m)) < 0 := by
  obtain ⟨hp, he, hl⟩ := tail_strict hj hjm hm
  rw [cov_indicators, sub_neg]
  exact (div_lt_iff₀ hp).mp (he.trans_lt hl)

/-- The second indicator is for position n, independently of its occupant's arrival time. -/
theorem cov_last_neg (hj : 2 ≤ j) (hn : j < n) :
    cov n (indicator (hit n j)) (indicator (hit n n)) < 0 := by
  have e : tail n (n-1) = hit n n := by
    funext w
    apply propext
    constructor
    · intro h
      exact h n (by omega) le_rfl
    · intro h i hi hin
      rwa [show i = n by omega]
  rw [← e]
  exact cov_tail_neg hj (by omega) (by omega)

end
end Lucky
