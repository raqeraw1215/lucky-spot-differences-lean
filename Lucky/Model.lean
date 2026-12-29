import conjectures.LuckySpots.Solution
import Lucky.Roots
import Mathlib.Tactic.FieldSimp

/-! Uniform probabilities over successful preference words.
The imported lists use labels 0,...,n-1. All mathematical spot indices are one-based. -/
namespace Lucky
open LuckySpots Finset
open scoped Classical
noncomputable section

abbrev Event := List ℕ → Prop

/-- Count only length-n words on n spots for which the greedy run fills the street. -/
def count (n : ℕ) (P : Event) : ℕ :=
  ((words n n).filter fun w => filled n w ∧ P w).card

/-- An arrival asks for the named spot while that spot is still free. -/
def hit (n j : ℕ) : Event := fun w => lucky (j-1) (List.range n) w = true

/-- Luck of every spot strictly after the cut. -/
def tail (n m : ℕ) : Event := fun w => ∀ k, m < k → k ≤ n → hit n k w

def prob (n : ℕ) (P : Event) : ℝ := (count n P : ℝ) / totalNumber n

def given (n : ℕ) (P Q : Event) : ℝ := prob n (fun w => P w ∧ Q w) / prob n Q

/-- The first argument is the fixed one-based position, the second is the street length. -/
def p (j n : ℕ) := prob n (hit n j)

def D (j n : ℕ) : ℝ := ((j:ℝ)+1)/(2*j) - p j n

theorem count_hit (n j : ℕ) : count n (hit n j) = luckyNumber n j := by
  unfold count luckyNumber
  congr 1
  ext w
  rw [mem_filter, mem_filter]
  rfl

theorem count_true (n : ℕ) : count n (fun _ => True) = totalNumber n := by
  simp [count, totalNumber, filled]

theorem total_pos {n : ℕ} (hn : 0 < n) : 0 < (totalNumber n : ℝ) := by
  rw [total_card hn]
  positivity

/-- The membership condition really does require every arrival to park. -/
theorem success_iff {n : ℕ} {w : List ℕ} (hw : w ∈ words n n) :
    filled n w ↔ accepted (List.range n) w := by
  simp [filled, accepted_iff_length, (mem_words.mp hw).1]

theorem prob_formula {n j : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    2 * (j:ℝ) * (luckyNumber n j : ℝ) = ((j:ℝ)+1)*((n:ℝ)+1)^(n-1) -
      ∑ k ∈ range (j-1), (n.choose k:ℝ)*(j:ℝ)^k*((n:ℝ)+1-j)^(n-1-k) := by
  have h := congrArg (Rat.cast (K := ℝ)) (closed_formula hj hn)
  push_cast at h
  rw [h]
  have shift : ((n-j:ℕ):ℝ)+1 = (n:ℝ)+1-j := by rw [Nat.cast_sub hn]; ring
  rw [shift]

theorem first_spot {n : ℕ} (hn : 0 < n) : p 1 n = 1 := by
  have h := prob_formula (j := 1) (by decide) hn
  norm_num at h
  unfold p prob
  rw [count_hit, div_eq_iff (total_pos hn).ne', total_card hn]
  push_cast
  linarith

/-- Exact bridge from the underlying parking experiment to the real polynomial. -/
theorem deficit_formula {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n) :
    D j n = ((n:ℝ)+1-j)^(n-j+1) * (H j).eval ((n:ℝ)+1) /
      (2 * (j:ℝ) * ((n:ℝ)+1)^(n-1)) := by
  have h := prob_formula (by omega : 0 < j) hn
  have he : ((n:ℝ)+1-j)^(n-j+1) * (H j).eval ((n:ℝ)+1) =
      ∑ k ∈ range (j-1), (n.choose k:ℝ)*(j:ℝ)^k*((n:ℝ)+1-j)^(n-1-k) := by
    rw [H_nat, mul_sum]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show n-1-k = (n-j+1) + (j-2-k) by omega, pow_add]
    ring
  rw [← he] at h
  unfold D p prob
  rw [count_hit, total_card (by omega)]
  push_cast
  have jp : (j:ℝ) ≠ 0 := by positivity
  have np : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  linarith

end
end Lucky
