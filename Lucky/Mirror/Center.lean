import Lucky.Mirror.Enumeration
import Lucky.Conditioning

/-! Centering the left indicator. Its reflected mark tests a complementary event.
The two exterior singleton weights differ by exactly one at the reflected position. -/
namespace Lucky.Mirror
open LuckySpots Finset
open scoped Classical
noncomputable section

def blanks (n : ℕ) := List.replicate n plain
def center (q : ℚ) : Color := ⟨1-q, -q, 1-q⟩
def one (a b : ℕ) (q : ℚ) : Word := blanks a ++ center q :: blanks b
def pair (a b : ℕ) (q : ℚ) : Word :=
  one a b q ++ flip (center q) :: blanks a

def norm (n : ℕ) : ℝ := (totalNumber n : ℝ) / n.factorial

@[simp] theorem blanks_length (n : ℕ) : (blanks n).length = n := List.length_replicate
@[simp] theorem rev_blanks (n : ℕ) : rev (blanks n) = blanks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rev (plain :: blanks n) = _
    rw [rev_cons, ih, flip_plain]
    exact List.replicate_succ'.symm

theorem blanks_add (a b : ℕ) : blanks (a+b) = blanks a ++ blanks b :=
  List.replicate_add a b plain

theorem grade_blanks (n : ℕ) (h : ℕ → Bool) : grade (blanks n) h = 1 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change grade (plain::blanks n) h = 1
    rw [grade, ih]
    simp [plain]

theorem grade_one (a b : ℕ) (q : ℚ) (h : ℕ → Bool) :
    grade (one a b q) h = if h a then 1-q else -q := by
  rw [one, grade_split, grade_blanks, grade_blanks, blanks_length, one_mul, mul_one]
  rfl

theorem norm_pos {n : ℕ} (hn : 0 < n) : 0 < norm n :=
  div_pos (total_pos hn) (by positivity)

theorem Z_mean (u : Word) {n : ℕ} (e : u.length = n) (hn : 0 < n) :
    Z u = norm n * mean n (fun w => (grade u (labels n w) : ℝ)) := by
  simp only [Z, raw, W, score, e, Rat.cast_sum, Rat.cast_mul, norm, mean]
  have h (w : List ℕ) : (wt (filled n w) : ℝ) * (grade u (labels n w) : ℝ) =
      if filled n w then (grade u (labels n w) : ℝ) else 0 := by
    by_cases t : filled n w <;> simp [t, wt]
  simp_rw [h]
  rw [← sum_filter]
  have := total_pos hn
  field_simp

theorem mean_sub (n : ℕ) (f g : List ℕ → ℝ) :
    mean n (fun w => f w - g w) = mean n f - mean n g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_factor (n : ℕ) (c : ℝ) (f : List ℕ → ℝ) :
    mean n (fun w => c * f w) = c * mean n f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_constant {n : ℕ} (hn : 0 < n) (c : ℝ) : mean n (fun _ => c) = c := by
  have e : ((words n n).filter (filled n)).card = totalNumber n := by
    unfold totalNumber
    congr 1
    ext w
    rw [mem_filter, mem_filter]
    rfl
  rw [mean, sum_const, e, nsmul_eq_mul]
  have := total_pos hn
  field_simp

theorem Z_blanks (n : ℕ) (hn : 0 < n) : Z (blanks n) = norm n := by
  rw [Z_mean _ (blanks_length n) hn]
  simp only [grade_blanks, Rat.cast_one, mean_constant hn, mul_one]

theorem mark_hit (a b n : ℕ) (q : ℚ) (w : List ℕ) :
    (grade (one a b q) (labels n w) : ℝ) =
      indicator (hit n (a+1)) w - (q:ℝ) := by
  simp only [grade_one, indicator, hit, Nat.add_sub_cancel, labels]
  by_cases h : lucky a (List.range n) w = true <;> simp [h]

theorem Z_one (a b : ℕ) (q : ℚ) {n : ℕ} (e : a+1+b = n) :
    Z (one a b q) = norm n * (p (a+1) n - q) := by
  have len : (one a b q).length = n := by simp [one]; omega
  have hn : 0 < n := by omega
  rw [Z_mean _ len hn]
  simp_rw [mark_hit, mean_sub, mean_indicator, mean_constant hn]
  rfl

theorem centered_mean {n : ℕ} (hn : 0 < n) (A B : Event) :
    mean n (fun w => (indicator A w - prob n A) * ((1-prob n A)-indicator B w)) =
      -cov n (indicator A) (indicator B) := by
  have e : (fun w => (indicator A w - prob n A) * ((1-prob n A)-indicator B w)) =
      (fun w => (1-prob n A) * (indicator A w - prob n A) -
        (indicator A w * indicator B w - prob n A * indicator B w)) := by
    funext w
    ring
  rw [e, mean_sub, mean_factor, mean_sub, mean_constant hn, mean_sub, mean_factor,
    cov, mean_indicator, mean_indicator]
  ring

theorem Z_pair (a b : ℕ) (q : ℚ) {n j : ℕ} (hj : a+1+b+1 = j)
    (hn : j+a = n) (hq : (q:ℝ) = p (a+1) n) :
    Z (pair a b q) =
      norm n * (-cov n (indicator (hit n (a+1))) (indicator (hit n j))) := by
  have len : (one a b q).length + 1 = j := by simp [one]; omega
  have ep : (pair a b q).length = n := by simp [pair]; omega
  have hp : 0 < n := by omega
  have g (w : List ℕ) : (grade (pair a b q) (labels n w) : ℝ) =
      (indicator (hit n (a+1)) w - p (a+1) n) * ((1-p (a+1) n)-indicator (hit n j) w) := by
    rw [pair, grade_split, grade_blanks, mul_one, Rat.cast_mul, mark_hit, hq]
    congr 1
    subst j
    have hlen : (one a b q).length = a+1+b := by omega
    simp only [indicator, hit, Nat.add_sub_cancel, hlen, labels, flip, center]
    split <;> push_cast <;> rw [← hq] <;> ring
  rw [Z_mean _ ep hp]
  simp_rw [g]
  exact congrArg (norm n * ·) (centered_mean hp _ _)

theorem rational_p (n i : ℕ) : ∃ q : ℚ, (q:ℝ) = p i n := by
  refine ⟨(count n (hit n i) : ℚ) / totalNumber n, ?_⟩
  simp [p,prob]

end
end Lucky.Mirror
