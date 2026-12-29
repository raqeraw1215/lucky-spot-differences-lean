import Lucky.Mirror.Words
import Lucky.Model

/-! Mark the spots of a successful greedy run by arbitrary rational weights. -/
namespace Lucky.Mirror
open LuckySpots Finset
open scoped Classical
noncomputable section

def grade : Word → (ℕ → Bool) → ℚ
  | [], _ => 1
  | x::w, h => (if h 0 then x.yes else x.no) * grade w (fun i => h (i+1))

def labels (n : ℕ) (w : List ℕ) (i : ℕ) : Bool := lucky i (List.range n) w

def score (u : Word) (w : List ℕ) : ℚ :=
  wt (filled u.length w) * grade u (labels u.length w)

def raw (u : Word) : ℚ := W u.length u.length (score u)

/-- Weight of the parking words, divided by the factorial of the street length. -/
def Z (u : Word) : ℝ := (raw u : ℝ) / u.length.factorial

theorem grade_congr {u : Word} {h g : ℕ → Bool} (e : ∀ i < u.length, h i = g i) :
    grade u h = grade u g := by
  induction u generalizing h g with
  | nil => rfl
  | cons x u ih =>
    rw [grade, grade, e 0 (by simp)]
    congr 1
    exact ih fun i hi => e _ (by simp; omega)

theorem grade_split (u v : Word) (x : Color) (h : ℕ → Bool) :
    grade (u++x::v) h = grade u h * (if h u.length then x.yes else x.no) *
      grade v (fun k => h (u.length+1+k)) := by
  induction u generalizing h with
  | nil => simp [grade, add_comm]
  | cons y u ih =>
    rw [List.cons_append, grade, ih, grade, List.length_cons]
    simp only [Nat.add_right_comm (u.length+1) 1, mul_assoc]

theorem W_last (n k : ℕ) (f : List ℕ → ℚ) :
    W n (k+1) f = ∑ p ∈ range n, W n k (fun w => f (w++[p])) := by
  induction k generalizing f with
  | zero => simp [W_succ, W_zero]
  | succ k ih =>
    rw [W_succ]
    conv_lhs => simp only [ih]
    rw [sum_comm]
    simp only [W_succ, List.cons_append]

theorem vacant_snoc (L w : List ℕ) (p : ℕ) :
    vacant L (w++[p]) = park p (vacant L w) := by simp [vacant]

theorem lucky_snoc (L w : List ℕ) (p s : ℕ) :
    lucky s L (w++[p]) =
      (lucky s L w || (decide (p=s) && (vacant L w).contains s)) := by
  induction w generalizing L with
  | nil => simp [lucky]
  | cons a w ih => simp [lucky, ih, Bool.or_assoc]

theorem park_empty {p : ℕ} {L : List ℕ} :
    park p L = [] ↔ L = [] ∨ ∃ k, L = [k] ∧ p ≤ k := by
  cases L with
  | nil => simp [park]
  | cons x xs =>
    by_cases h : p ≤ x <;> simp [park, h, and_assoc]

theorem vacancy_cut {w : List ℕ} {a b : ℕ} (hw : w.length = a+b) :
    vacant (List.range (a+1+b)) w = [a] ↔
      filled a (low (a+1) w) ∧ filled b (high (a+1) w) := by
  let L := List.range a
  let R := (List.range b).map (a+1+·)
  have split : List.range (a+1+b) = L ++ a::R := by
    rw [List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
  have hl : ∀ x ∈ L, x < a := fun _ => List.mem_range.mp
  have hr : ∀ x ∈ R, a < x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    omega
  obtain ⟨bar, act⟩ := barrier a L R w hl hr
  have vac (ha : accepted L (low (a+1) w)) :
      vacant (L ++ a::R) w = vacant L (low (a+1) w) ++
        a::(vacant (List.range b) (high (a+1) w)).map (a+1+·) := by
    rw [(act ha).1, upper_eq]
    exact congrArg (fun r => vacant L (low (a+1) w) ++ a::r) (vacant_shift ..)
  rw [split]
  constructor
  · intro e
    have ha := bar.mp (by simp [e])
    rw [vac ha] at e
    have he := congrArg List.length e
    simp only [List.length_append, List.length_cons, List.length_map, List.length_nil] at he
    have e₁ : vacant L (low (a+1) w) = [] := List.length_eq_zero_iff.mp (by omega)
    have e₂ : vacant (List.range b) (high (a+1) w) = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨e₁, e₂⟩
  · rintro ⟨h₁, h₂⟩
    have len := high_low_length (a+1) w
    rw [upper_eq, List.length_map] at len
    have cap := vacant_capacity (List.range b) (high (a+1) w)
    have cap' := vacant_capacity L (low (a+1) w)
    change vacant L _ = [] at h₁
    change vacant (List.range b) _ = [] at h₂
    have el : L.length = a := List.length_range
    rw [h₂, List.length_nil, List.length_range] at cap
    have ha : accepted L (low (a+1) w) := by
      rw [h₁, List.length_nil] at cap'
      rw [accepted_iff_length, h₁, List.length_nil]
      omega
    rw [vac ha, h₁, h₂]
    rfl

/-- The labels on both sides, before and after the final arrival. -/
theorem grade_last {w : List ℕ} {u v : Word} (x : Color) (p : ℕ)
    (he : vacant (List.range (u.length+1+v.length)) w = [u.length]) :
    grade (u++x::v) (labels (u.length+1+v.length) (w++[p])) =
      grade u (labels u.length (low (u.length+1) w)) *
        (if p = u.length then x.yes else x.no) *
      grade v (labels v.length (high (u.length+1) w)) := by
  let a := u.length
  let b := v.length
  let L := List.range a
  let R := (List.range b).map (a+1+·)
  have split : List.range (a+1+b) = L ++ a::R := by
    rw [List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
  have hl : ∀ z ∈ L, z < a := fun _ => List.mem_range.mp
  have hr : ∀ z ∈ R, a < z := by
    intro z hz
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
    omega
  have miss := not_lucky_of_vacant List.pairwise_lt_range (show a ∈
    vacant (List.range (a+1+b)) w by rw [he]; simp [a])
  have same (i : ℕ) (hi : i ≠ a) :
      labels (a+1+b) (w++[p]) i = lucky i (List.range (a+1+b)) w := by
    unfold labels
    rw [lucky_snoc, he]
    simp [show i ≠ u.length from hi]
  have hh : a ∈ vacant (L ++ a::R) w := by rw [← split, he]; simp [a]
  obtain ⟨bar, act⟩ := barrier a L R w hl hr
  have ha := bar.mp hh
  have lo : low (a+1) w = low a w := by
    have hL : ∀ p ∈ low (a+1) w, p < a := by
      intro p hp
      obtain ⟨q,hq,e⟩ := accepted_letters ha p hp
      exact e.trans_lt (hl _ hq)
    have e : low a (low (a+1) w) = low (a+1) w :=
      List.filter_eq_self.mpr fun _ hp => decide_eq_true (hL _ hp)
    rw [← e]
    unfold low
    rw [List.filter_filter]
    congr 1
    funext q
    by_cases hq : q < a <;> simp [hq, show q < a → q < a+1 by omega]
  have hlab : grade u (labels (a+1+b) (w++[p])) = grade u (labels a (low (a+1) w)) := by
    apply grade_congr
    intro i hi
    change i < a at hi
    rw [same _ hi.ne, split, lo]
    exact lower_luck a i hi L (a::R) w hl (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact le_rfl
      · exact (hr _ h).le)
  have mid : labels (a+1+b) (w++[p]) a = decide (p=a) := by
    unfold labels
    rw [lucky_snoc, miss, he]
    simp [a]
  have right (i : ℕ) : labels (a+1+b) (w++[p]) (a+1+i) = labels b (high (a+1) w) i := by
    rw [same _ (by omega), split, (act ha).2 _ (by omega), upper_eq]
    exact lucky_shift ..
  rw [grade_split, hlab, mid]
  simp only [a, b] at right
  simp only [right, decide_eq_true_eq, a]

end
end Lucky.Mirror
