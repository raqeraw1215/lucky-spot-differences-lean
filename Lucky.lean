import Lucky.Mirror.Result
import Lucky.Operators
import Lucky.Conditioning

/-!
# Higher differences and dependence for lucky parking spots

The public interface uses the one-based spot j as the first argument of p and D.
The word event hit n j uses the imported greedy list algorithm. No counting
identity is a hypothesis. See Lucky.Model and the licensed source in vendor/.
-/

namespace Lucky

/-- Strict signs, including the first admissible length n = j. -/
theorem higher_differences {j n : ℕ} (hj : 2 ≤ j) (hn : j ≤ n) :
    0 < D j n ∧
    ∀ h : ℕ, 1 ≤ h →
      0 < (-1:ℝ)^h * delta h (fun k => Real.log (D j k)) n ∧
      0 < (-1:ℝ)^h * delta h (D j) n :=
  ⟨deficit_pos hj hn, fun h hh => ⟨log_differences hj hn hh, deficit_differences hj hn h⟩⟩

/-- The combined parking theorem. The difference and conditioning clauses have
separate domains, in particular the first does not require a nonempty tail. -/
theorem lucky_spot_theorem :
    (∀ j n : ℕ, 2 ≤ j → j ≤ n →
      0 < D j n ∧ ∀ h : ℕ, 1 ≤ h →
        0 < (-1:ℝ)^h * delta h (fun k => Real.log (D j k)) n ∧
        0 < (-1:ℝ)^h * delta h (D j) n) ∧
    (∀ j m n : ℕ, 2 ≤ j → j ≤ m → m < n →
      0 < prob n (tail n m) ∧ given n (hit n j) (tail n m) = p j m ∧ p j m < p j n) ∧
    (∀ m n : ℕ, 1 ≤ m → m < n →
      0 < prob n (tail n m) ∧ given n (hit n 1) (tail n m) = 1 ∧ p 1 m = 1 ∧ p 1 n = 1) ∧
    (∀ j n : ℕ, 2 ≤ j → j < n →
      cov n (indicator (hit n j)) (indicator (hit n n)) < 0) :=
  ⟨fun _ _ hj hn => higher_differences hj hn,
    fun _ _ _ hj hm hn => tail_strict hj hm hn,
    fun _ _ hm hn => first_equality hm hn.le,
    fun _ _ hj hn => cov_last_neg hj hn⟩

end Lucky
