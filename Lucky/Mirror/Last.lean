import Lucky.Mirror.Score
import Lucky.Mirror.Series

/-! The last-arrival recursion for general spot weights. -/
namespace Lucky.Mirror
open LuckySpots Finset
open scoped Classical
noncomputable section

def charge (k : ℕ) (x : Color) (p : ℕ) : ℚ :=
  if p ≤ k then (if p = k then x.yes else x.no) else 0

def contribution (u : Word) (x : Color) (v : Word) (p : ℕ) (w : List ℕ) : ℚ :=
  charge u.length x p *
    (score u (low (u.length+1) w) * score v (high (u.length+1) w))

theorem contribution_eq (u v : Word) (x : Color) (p : ℕ) {w : List ℕ}
    (hw : w.length = u.length+v.length) :
    contribution u x v p w =
      if vacant (List.range (u.length+1+v.length)) w = [u.length]
        then score (u++x::v) (w++[p]) else 0 := by
  have h := vacancy_cut hw
  by_cases he : vacant (List.range (u.length+1+v.length)) w = [u.length]
  · rw [if_pos he]
    obtain ⟨hl, hr⟩ := h.mp he
    have len : (u++x::v).length = u.length+1+v.length := by simp; omega
    have hit : filled (u++x::v).length (w++[p]) ↔ p ≤ u.length := by
      rw [filled, len, vacant_snoc, he]
      simp [park_empty]
    unfold contribution score
    rw [len] at hit ⊢
    rw [grade_last x p he]
    by_cases hp : p ≤ u.length
    · simp only [charge, if_pos hp, wt, if_pos hl, if_pos hr, if_pos (hit.mpr hp)]
      ring
    · simp [charge, hp, wt, hit]
  · rw [if_neg he]
    have no := mt h.mpr he
    rcases not_and_or.mp no with e | e <;> simp [contribution, score, wt, e]

theorem cut_lengths (u : Word) (f : ℕ → ℝ) :
    cut u (fun l _ _ => f l.length) = ∑ k ∈ range u.length, f k := by
  induction u generalizing f with
  | nil => simp [cut]
  | cons x u ih =>
    rw [cut, List.length_cons, sum_range_succ']
    simp only [List.length_cons, List.length_nil]
    rw [ih (fun k => f (k+1)), add_comm]

theorem final_partition (u : Word) (p : ℕ) {w : List ℕ} (hw : w.length+1 = u.length) :
    (score u (w++[p]) : ℝ) =
      cut u (fun l x r => (contribution l x r p w : ℝ)) := by
  let L := List.range u.length
  let f := fun k => if vacant L w = [k] then (score u (w++[p]) : ℝ) else 0
  have eq : cut u (fun l x r => (contribution l x r p w : ℝ)) =
      cut u (fun l _ _ => f l.length) := by
    apply cut_congr
    intro l x r hu
    have len : u.length = l.length+1+r.length := by rw [hu]; simp; omega
    have h : w.length = l.length+r.length := by omega
    rw [contribution_eq l r x p h]
    dsimp only [f, L]
    rw [← len]
    split <;> simp [hu]
  rw [eq, cut_lengths]
  by_cases hf : filled u.length (w++[p])
  · have cap := vacant_capacity L w
    have hlen : L.length = u.length := List.length_range
    have ne : vacant L w ≠ [] := by
      intro e
      rw [e, List.length_nil] at cap
      omega
    change vacant L (w++[p]) = [] at hf
    rw [vacant_snoc, park_empty] at hf
    obtain ⟨k, hk, _⟩ := hf.resolve_left ne
    have hkm : k ∈ range u.length :=
      mem_range.mpr (List.mem_range.mp ((vacant_sublist L w).subset (by simp [hk])))
    symm
    rw [sum_eq_single_of_mem k hkm]
    · simp [f, hk]
    · intro i _ hne
      simp [f, hk, Ne.symm hne]
  · simp [f, score, wt, hf]

theorem sum_cut {α : Type} (s : Finset α) (u : Word) (f : α → Word → Color → Word → ℝ) :
    (∑ i ∈ s, cut u (f i)) = cut u (fun l x r => ∑ i ∈ s, f i l x r) := by
  induction u generalizing f with
  | nil => simp [cut]
  | cons x u ih =>
    simp only [cut, sum_add_distrib]
    rw [ih (fun i l y r => f i (x::l) y r)]

theorem score_short (u : Word) (m k : ℕ) (h : k < u.length) :
    W m k (score u) = 0 := by
  have e : W m k (score u) = W m k (fun _ => 0) := by
    apply W_congr
    intro w hw
    have ht := (mem_words.mp hw).1
    have cap := vacant_capacity (List.range u.length) w
    have no : ¬ filled u.length w := by
      intro e
      rw [List.length_range, show vacant _ w = [] from e, List.length_nil] at cap
      omega
    simp [score, wt, no]
  rw [e, W_const, mul_zero]

theorem score_extra (u : Word) : W (u.length+1) u.length (score u) = raw u := by
  have sub : words u.length u.length ⊆ words (u.length+1) u.length := by
    intro w hw
    obtain ⟨a,b⟩ := mem_words.mp hw
    exact mem_words.mpr ⟨a, fun x hx => Nat.lt_succ_of_lt (b x hx)⟩
  symm
  apply sum_subset sub
  intro w hw hno
  have len := (mem_words.mp hw).1
  have nf : ¬ filled u.length w := by
    intro hf
    have ha : accepted (List.range u.length) w := by
      rw [accepted_iff_length, show vacant _ w = [] from hf, List.length_nil, len, List.length_range]
      omega
    apply hno
    apply mem_words.mpr
    refine ⟨len, fun x hx => ?_⟩
    obtain ⟨z,hz,e⟩ := accepted_letters ha x hx
    exact e.trans_lt (List.mem_range.mp hz)
  simp [score, wt, nf]

theorem contribution_sum (u v : Word) (x : Color) (p : ℕ) :
    W (u.length+1+v.length) (u.length+v.length) (contribution u x v p) =
      ((u.length+v.length).choose u.length : ℚ) * charge u.length x p * raw u * raw v := by
  have sp := split_sum (u.length+1) v.length (u.length+v.length)
    (fun a b => charge u.length x p * (score u a * score v b))
  change W _ _ (contribution u x v p) = _ at sp
  have pull (i : ℕ) :
      W (u.length+1) i (fun a => W v.length (u.length+v.length-i)
        (fun b => charge u.length x p * (score u a * score v b))) =
      charge u.length x p * (W v.length (u.length+v.length-i) (score v) *
        W (u.length+1) i (score u)) := by
    simp only [W_mul]
    simp_rw [mul_comm (score u _) (W _ _ _)]
    rw [W_mul]
  rw [sp, sum_eq_single u.length]
  · rw [pull, score_extra, Nat.add_sub_cancel_left]
    unfold raw
    ring
  · intro i hmem hi
    have hle := mem_range.mp hmem
    rw [pull]
    rcases lt_or_gt_of_ne hi with h|h
    · rw [score_short u _ _ h]
      ring
    · rw [score_short v _ _ (by omega)]
      ring
  · simp

theorem sum_charge (n k : ℕ) (hk : k < n) (x : Color) :
    (∑ p ∈ range n, charge k x p) = x.yes + (k:ℚ) * x.no := by
  have s : range (k+1) ⊆ range n := range_mono hk
  rw [← sum_subset s (f := charge k x) (by
    intro p _ hp
    have h : ¬ p ≤ k := by simp only [mem_range] at hp; omega
    simp [charge, h]), sum_range_succ]
  have e : (∑ p ∈ range k, charge k x p) = ∑ _p ∈ range k, x.no := by
    apply sum_congr rfl
    intro p hp
    have h := mem_range.mp hp
    simp [charge, h.le, h.ne]
  rw [e]
  simp [charge, add_comm]

end
end Lucky.Mirror
