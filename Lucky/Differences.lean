import Lucky.Profile
import Lucky.Model

/-! Restriction of the real continuation to the original integer-valued street lengths. -/
namespace Lucky
open Real
noncomputable section

variable {j m n : ℕ}

/-- The ordinary iterated forward difference in the length variable. -/
def delta : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | r+1, f => fun n => delta r f (n+1) - delta r f n

theorem deficit_pos (hj : 2 ≤ j) (hn : j ≤ n) : 0 < D j n := by
  have hx : (j:ℝ) < (n:ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le hn
  rw [deficit_formula hj hn]
  exact div_pos (mul_pos (pow_pos (sub_pos.mpr hx) _) (H_pos hj hx)) (by positivity)

theorem log_match (hj : 2 ≤ j) (hn : j ≤ n) :
    log (D j n) = logExtension j ((n:ℝ)+1) := by
  have hx : (j:ℝ) < (n:ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le hn
  have h₁ := pow_pos (sub_pos.mpr hx) (n-j+1)
  have h₂ := H_pos hj hx
  have h₃ : 0 < 2*(j:ℝ) := by positivity
  have h₄ : 0 < ((n:ℝ)+1)^(n-1) := by positivity
  rw [deficit_formula hj hn, log_div (mul_pos h₁ h₂).ne' (mul_pos h₃ h₄).ne',
    log_mul h₁.ne' h₂.ne', log_mul h₃.ne' h₄.ne', log_pow, log_pow, logExtension,
    Nat.cast_add, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

theorem extension_match (hj : 2 ≤ j) (hn : j ≤ n) :
    extension j ((n:ℝ)+1) = D j n := by
  rw [extension, ← log_match hj hn, exp_log (deficit_pos hj hn)]

theorem drops_append (ds es : List ℝ) (f : ℝ → ℝ) :
    drops (ds ++ es) f = drops es (drops ds f) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih => exact ih (dropBy d f)

/-- The sign and the shift of the origin are explicit. Only the tail n ≥ j matters. -/
theorem unit_steps {f : ℕ → ℝ} {F : ℝ → ℝ} (e : ∀ k ≥ j, f k = F ((k:ℝ)+1))
    (hn : j ≤ n) (r : ℕ) :
    (-1:ℝ)^r * delta r f n = drops (List.replicate r 1) F ((n:ℝ)+1) := by
  induction r generalizing n with
  | zero => rw [pow_zero, one_mul]; exact e n hn
  | succ r ih =>
    rw [List.replicate_succ', drops_append, drops, drops, dropBy, ← ih hn,
      show (n:ℝ)+1+1 = ((n+1:ℕ):ℝ)+1 by push_cast; rfl,
      ← ih (by omega : j ≤ n+1), delta, pow_succ]
    ring

theorem log_differences (hj : 2 ≤ j) (hn : j ≤ n) {h : ℕ} (hh : 1 ≤ h) :
    0 < (-1:ℝ)^h * delta h (fun k => log (D j k)) n := by
  rw [unit_steps (F := logExtension j) (fun _ hk => log_match hj hk) hn]
  apply real_log_differences hj (by exact_mod_cast Nat.lt_succ_of_le hn)
  · intro e
    have he := congrArg List.length e
    simp at he
    omega
  · intro t ht
    have he := (List.mem_replicate.mp ht).2
    simp [he]

/-- The powered version also allows order zero. -/
theorem power_differences (hj : 2 ≤ j) (hn : j ≤ n) {t : ℝ} (ht : 0 < t) (h : ℕ) :
    0 < (-1:ℝ)^h * delta h (fun k => (D j k)^t) n := by
  rw [unit_steps (F := fun x => (extension j x)^t)
    (fun _ hk => by rw [extension_match hj hk]) hn]
  apply real_power_differences hj (by exact_mod_cast Nat.lt_succ_of_le hn) ht
  intro d hd
  have he := (List.mem_replicate.mp hd).2
  simp [he]

theorem deficit_differences (hj : 2 ≤ j) (hn : j ≤ n) (h : ℕ) :
    0 < (-1:ℝ)^h * delta h (D j) n := by
  simpa only [Real.rpow_one] using power_differences hj hn (t := 1) zero_lt_one h

theorem strict_increase (hj : 2 ≤ j) (hm : j ≤ m) (hn : m < n) : p j m < p j n := by
  have step (k : ℕ) (hk : j ≤ k) : p j k < p j (k+1) := by
    have h := deficit_differences hj hk 1
    simp only [delta, D, pow_one] at h
    linarith
  induction n, hn using Nat.le_induction with
  | base => exact step m hm
  | succ k hk ih => exact ih.trans (step k (by omega))

end
end Lucky
