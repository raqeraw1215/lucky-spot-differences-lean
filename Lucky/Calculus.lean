import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict complete monotonicity on a ray, expressed by finite towers of derivatives.
This version makes the closure rules independent of a formula for higher derivatives. -/

namespace Lucky
open Set
noncomputable section

/-- The derivative of f equals -g throughout (a,∞). -/
def NegSlope (a : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x, a < x → HasDerivAt f (-(g x)) x

/-- Strict alternating signs through order r, including the value at order zero. -/
def StrictCM (a : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x, a < x → 0 < f x
  | r+1, f => (∀ x, a < x → 0 < f x) ∧ ∃ g, NegSlope a f g ∧ StrictCM a r g

def AllCM (a : ℝ) (f : ℝ → ℝ) : Prop := ∀ r, StrictCM a r f

variable {a : ℝ} {f g : ℝ → ℝ} {r : ℕ}

theorem StrictCM.pos (h : StrictCM a r f) : ∀ x, a < x → 0 < f x := by
  cases r with
  | zero => exact h
  | succ r => exact h.1

theorem StrictCM.down (h : StrictCM a (r+1) f) : StrictCM a r f := by
  induction r generalizing f with
  | zero => exact h.1
  | succ r ih =>
    obtain ⟨hp, g, hd, hg⟩ := h
    exact ⟨hp, g, hd, ih hg⟩

theorem StrictCM.add (hf : StrictCM a r f) (hg : StrictCM a r g) :
    StrictCM a r (fun x => f x + g x) := by
  induction r generalizing f g with
  | zero => exact fun x hx => add_pos (hf.pos x hx) (hg.pos x hx)
  | succ r ih =>
    obtain ⟨pf, u, hu, pu⟩ := hf
    obtain ⟨pg, v, hv, pv⟩ := hg
    refine ⟨fun x hx => add_pos (pf x hx) (pg x hx), fun x => u x + v x, ?_, ih pu pv⟩
    intro x hx
    simpa only [neg_add] using! (hu x hx).add (hv x hx)

theorem StrictCM.mul (hf : StrictCM a r f) (hg : StrictCM a r g) :
    StrictCM a r (fun x => f x * g x) := by
  induction r generalizing f g with
  | zero => exact fun x hx => mul_pos (hf.pos x hx) (hg.pos x hx)
  | succ r ih =>
    have h₁ := hf.down
    have h₂ := hg.down
    obtain ⟨pf, u, hu, pu⟩ := hf
    obtain ⟨pg, v, hv, pv⟩ := hg
    refine ⟨fun x hx => mul_pos (pf x hx) (pg x hx),
      fun x => u x * g x + f x * v x, ?_, (ih pu h₂).add (ih h₁ pv)⟩
    intro x hx
    simpa only [neg_mul, mul_neg, neg_add] using! (hu x hx).mul (hv x hx)

theorem StrictCM.scale {c : ℝ} (hc : 0 < c) (hf : StrictCM a r f) :
    StrictCM a r (fun x => c * f x) := by
  induction r generalizing f with
  | zero => exact fun x hx => mul_pos hc (hf.pos x hx)
  | succ r ih =>
    obtain ⟨hp, u, hu, pu⟩ := hf
    refine ⟨fun x hx => mul_pos hc (hp x hx), fun x => c * u x, ?_, ih pu⟩
    intro x hx
    simpa only [mul_neg] using (hu x hx).const_mul c

theorem AllCM.add (hf : AllCM a f) (hg : AllCM a g) :
    AllCM a (fun x => f x + g x) := fun r => (hf r).add (hg r)

theorem AllCM.mul (hf : AllCM a f) (hg : AllCM a g) :
    AllCM a (fun x => f x * g x) := fun r => (hf r).mul (hg r)

theorem AllCM.scale (hf : AllCM a f) {c : ℝ} (hc : 0 < c) :
    AllCM a (fun x => c * f x) := fun r => (hf r).scale hc

theorem allCM_of_slope (hp : ∀ x, a < x → 0 < f x) (hd : NegSlope a f g)
    (hg : AllCM a g) : AllCM a f := by
  rintro (_|r)
  · exact hp
  · exact ⟨hp, g, hd, hg r⟩

theorem NegSlope.scale (hd : NegSlope a f g) (c : ℝ) :
    NegSlope a (fun x => c * f x) (fun x => c * g x) := by
  intro x hx
  simpa only [mul_neg] using (hd x hx).const_mul c

/-- An alternating derivative suffices for strict complete monotonicity of exp f. -/
theorem NegSlope.exp (hd : NegSlope a f g) (hg : AllCM a g) :
    AllCM a (fun x => Real.exp (f x)) := by
  intro r
  induction r with
  | zero => exact fun _ _ => Real.exp_pos _
  | succ r ih =>
    refine ⟨fun _ _ => Real.exp_pos _, _, ?_, ih.mul (hg r)⟩
    intro x hx
    simpa only [mul_neg] using (hd x hx).exp

/-- Subtract a translate to absorb the minus sign of a forward difference. -/
def dropBy (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x - f (x+d)

theorem NegSlope.dropBy (hd : NegSlope a f g) {d : ℝ} (hd' : 0 < d) :
    NegSlope a (Lucky.dropBy d f) (Lucky.dropBy d g) := by
  intro x hx
  have he := (hd x hx).sub ((hd (x+d) (by linarith)).comp_add_const x d)
  simpa only [Lucky.dropBy, neg_sub, neg_sub_neg] using! he

theorem NegSlope.decreases (hd : NegSlope a f g) (hg : ∀ x, a < x → 0 < g x)
    {d : ℝ} (hd' : 0 < d) : ∀ x, a < x → 0 < Lucky.dropBy d f x := by
  have ha : StrictAntiOn f (Ioi a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi a)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : a < x := interior_subset hx
      rw [(hd x hx').deriv]
      exact neg_neg_of_pos (hg x hx')
  intro x hx
  exact sub_pos.mpr (ha hx (show a < x+d by linarith) (by linarith))

theorem StrictCM.drop (hf : StrictCM a (r+1) f) {d : ℝ} (hd : 0 < d) :
    StrictCM a r (dropBy d f) := by
  induction r generalizing f with
  | zero =>
    obtain ⟨_, u, hu, pu⟩ := hf
    exact hu.decreases pu.pos hd
  | succ r ih =>
    obtain ⟨_, u, hu, pu⟩ := hf
    exact ⟨hu.decreases pu.pos hd, dropBy d u, hu.dropBy hd, ih pu⟩

theorem NegSlope.drop_all (hd : NegSlope a f g) (hg : AllCM a g)
    {d : ℝ} (h : 0 < d) : AllCM a (Lucky.dropBy d f) :=
  allCM_of_slope (hd.decreases (hg 0).pos h) (hd.dropBy h) (fun r => (hg (r+1)).drop h)

/-- A mixed signed forward difference for an ordered list of steps. -/
def drops : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | d::ds, f => drops ds (dropBy d f)

theorem AllCM.drops_pos (hf : AllCM a f) {ds : List ℝ} (hds : ∀ d ∈ ds, 0 < d)
    {x : ℝ} (hx : a < x) : 0 < drops ds f x := by
  induction ds generalizing f with
  | nil => exact (hf 0).pos _ hx
  | cons d ds ih =>
    exact ih (fun r => (hf (r+1)).drop (hds d (by simp))) (fun t ht => hds t (by simp [ht]))

theorem NegSlope.drops_pos (hd : NegSlope a f g) (hg : AllCM a g)
    {ds : List ℝ} (hne : ds ≠ []) (hds : ∀ d ∈ ds, 0 < d) {x : ℝ} (hx : a < x) :
    0 < drops ds f x := by
  cases ds with
  | nil => contradiction
  | cons d ds =>
    exact (hd.drop_all hg (hds d (by simp))).drops_pos (ds := ds)
      (fun t ht => hds t (by simp [ht])) hx

end
end Lucky
