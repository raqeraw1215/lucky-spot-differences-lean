import Lucky.Mirror.Quadratic

/-! Reflection positivity for the marked renewal series.
A plain central position is allowed. Its two internal singleton colors supply
the extra rank-one term needed in the induction. -/
namespace Lucky.Mirror
noncomputable section

def Good (V : Series) (v : Form) : Prop :=
  0 ≤ quad v (mirrorK V []) ∧ v V ^ 2 ≤ quad v (mirrorK V [plain])

private theorem integral_square (a : ℝ) {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g) (bound : ∀ t, f t ^ 2 ≤ g t) :
    0 ≤ a^2 + 2*a*avg (fun t => t*f t) + avg (fun t => t^2 * g t) := by
  have pos : 0 ≤ avg (fun t => (a^2 + 2*a*(t*f t)) + t^2 * g t) := by
    apply intervalIntegral.integral_nonneg_of_forall zero_le_one
    intro t
    have e := mul_le_mul_of_nonneg_left (bound t) (sq_nonneg t)
    nlinarith only [e, sq_nonneg (a+t*f t)]
  have h : Continuous (fun t => 2*a*(t*f t)) :=
    continuous_const.mul (continuous_id.mul cf)
  have c : Continuous (fun _ : ℝ => a^2) := continuous_const
  have h₁ : Continuous (fun t => a^2 + 2*a*(t*f t)) := c.add h
  have h₂ : Continuous (fun t => t^2 * g t) := (continuous_id.pow 2).mul cg
  rw [avg_add h₁ h₂, avg_add c h, avg_const, avg_mul (2*a)] at pos
  exact pos

variable {P V J K : Series} {m : ℕ} {v : Form} {c : Color → ℝ}

private theorem progress (h : Tiling P J V c) (hp : ∀ w, P (rev w) = P w)
    (hv : Supported m v) (ih : ∀ t, Good V (lower P t v)) :
    0 ≤ quad v (mirrorK P []) ∧
      (c plain - 1) * v P ^ 2 ≤ quad v (mirrorK P [plain]) := by
  constructor
  · rw [h.even_quad hp hv]
    apply add_nonneg (sq_nonneg _)
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    exact mul_nonneg ht.1 (ih t).1
  · rw [h.odd_quad hp hv]
    have s := integral_square (v P)
      (f := fun t => lower P t v V)
      (g := fun t => quad (lower P t v) (mirrorK V [plain]))
      (hv.lower_cts P (g := fun _ => V) (fun _ => continuous_const))
      (hv.quad_cts P (mirrorK V [plain])) (fun t => (ih t).2)
    linarith only [s]

private theorem good_inner (h : Tiling V J V both) (hv : Supported m v) : Good V v := by
  induction m generalizing v with
  | zero =>
    have e (t : ℝ) : Good V (lower V t v) := by
      rw [hv.lower_empty]
      simp [Good, quad]
    simpa only [Good, show both plain = 2 by norm_num [both, plain, up, dn],
      show (2:ℝ)-1 = 1 by norm_num, one_mul] using progress h (inner_rev h) hv e
  | succ m ih =>
    simpa only [Good, show both plain = 2 by norm_num [both, plain, up, dn],
      show (2:ℝ)-1 = 1 by norm_num, one_mul] using
      progress h (inner_rev h) hv (fun t => ih (hv.lower V t))

theorem reflection_psd (h : Tiling V J V both) (g : Tiling P K V roof)
    (hv : Supported m v) :
    0 ≤ quad v (mirrorK P []) ∧ 0 ≤ quad v (mirrorK P [plain]) := by
  have e (t : ℝ) : Good V (lower P t v) := by
    cases m with
    | zero =>
      rw [hv.lower_empty]
      simp [Good, quad]
    | succ m => exact good_inner h (hv.lower P t)
  simpa only [show roof plain = 1 by norm_num [roof, plain], sub_self, zero_mul] using
    progress g (outer_rev g h) hv e

theorem reflection_diagonal (h : Tiling V J V both) (g : Tiling P K V roof)
    (w mid : Word) (hm : mid = [] ∨ mid = [plain]) :
    0 ≤ P (w ++ (mid ++ rev w)) := by
  have e := reflection_psd h g (.point w le_rfl)
  rcases hm with rfl|rfl
  · exact e.1
  · exact e.2

end
end Lucky.Mirror
