import Lucky.Mirror.Boundary

/-! Lifting the midpoint identities to signed combinations of half-words. -/
namespace Lucky.Mirror
noncomputable section

variable {m : ℕ} {v : Form}

theorem Supported.eval_lower (hv : Supported m v) (P : Series) (t : ℝ)
    (f : Word → Series) (u : Word) :
    v (fun w => Mirror.lower P t (atWord u) (fun r => f r w)) =
      Mirror.lower P t (atWord u) (fun r => v (f r)) := by
  simp only [Mirror.lower, atWord]
  rw [hv.sum_cut u (fun l x r w => P l * up x * t^r.length * f r w)]
  exact cut_congr fun _ _ _ _ => hv.map_mul _ _

theorem Supported.quad_twoCuts (hv : Supported m v) (P : Series) (k : Kernel) (t : ℝ) :
    quad v (twoCuts P k t) = quad (Mirror.lower P t v) k := by
  unfold quad
  apply congrArg v
  funext u
  exact hv.eval_lower P t (fun r w => Mirror.lower P t (atWord w) (k r)) u

theorem Supported.lower_cts (hv : Supported m v) (P : Series) {g : ℝ → Series}
    (h : ∀ r, Continuous (fun t => g t r)) :
    Continuous (fun t => Mirror.lower P t v (g t)) := by
  unfold Mirror.lower
  apply hv.cts
  intro u
  apply cut_cts
  intro l x r
  exact (continuous_const.mul (continuous_id.pow _)).mul (h r)

theorem Supported.quad_cts (hv : Supported m v) (P : Series) (k : Kernel) :
    Continuous (fun t => quad (Mirror.lower P t v) k) := by
  apply hv.lower_cts P
  intro w
  exact hv.lower_cts P (g := fun _ => k w) (fun _ => continuous_const)

theorem twoCuts_cts (P : Series) (k : Kernel) (u w : Word) :
    Continuous (fun t => twoCuts P k t u w) := by
  have h : Supported u.length (atWord u) := .point u le_rfl
  have g : Supported w.length (atWord w) := .point w le_rfl
  apply h.lower_cts P
  intro r
  exact g.lower_cts P (g := fun _ => k r) (fun _ => continuous_const)

theorem Supported.quad_avg (hv : Supported m v) (k : ℝ → Kernel)
    (h : ∀ l r, Continuous (fun t => k t l r)) :
    quad v (fun l r => avg (fun t => k t l r)) = avg (fun t => quad v (k t)) := by
  unfold quad
  have e (l : Word) := hv.integrate (fun t => k t l) (h l)
  simp_rw [e]
  exact hv.integrate (fun t l => v (k t l)) (fun l => hv.cts (h l))

theorem Supported.quad_scale (hv : Supported m v) (c : ℝ) (k : Kernel) :
    quad v (fun l r => c * k l r) = c * quad v k := by
  unfold quad
  simp only [hv.map_mul]

theorem Supported.quad_across (hv : Supported m v) (P V : Series) (mid : Word) :
    quad v (across P V mid) =
      avg (fun t => t^(mid.length+1) * quad (Mirror.lower P t v) (mirrorK V mid)) := by
  have e : across P V mid =
      fun u w => avg (fun t => t^(mid.length+1) * twoCuts P (mirrorK V mid) t u w) :=
    funext fun u => funext fun w => across_avg P V mid u w
  rw [e, hv.quad_avg (fun t u w => t^(mid.length+1) * twoCuts P (mirrorK V mid) t u w)
     (fun u w => (continuous_id.pow _).mul (twoCuts_cts _ _ u w))]
  simp only [hv.quad_scale, hv.quad_twoCuts]

theorem Supported.eval_touch (hv : Supported m v) (P V : Series) :
    v (touch P V) = avg (fun t => t * Mirror.lower P t v V) := by
  have e : touch P V = fun u => avg (fun t => t * Mirror.lower P t (atWord u) V) :=
    funext (touch_avg P V)
  rw [e, hv.integrate (fun t u => t * Mirror.lower P t (atWord u) V)]
  · simp only [hv.map_mul]
    rfl
  · intro u
    have h : Supported u.length (atWord u) := .point u le_rfl
    exact continuous_id.mul (h.lower_cts P (g := fun _ => V) (fun _ => continuous_const))

variable {P J V : Series} {c : Color → ℝ}

theorem Tiling.even_quad (h : Tiling P J V c) (hp : ∀ w, P (rev w) = P w)
    (hv : Supported m v) :
    quad v (mirrorK P []) = v P ^ 2 +
      avg (fun t => t * quad (Mirror.lower P t v) (mirrorK V [])) := by
  have e : mirrorK P [] = fun l r => P l * P r + across P V [] l r :=
    funext fun l => funext fun r => h.even hp l r
  have a := hv.quad_across P V []
  simp only [List.length_nil, zero_add, pow_one] at a
  rw [e, ← a, quad, quad, sq]
  simp only [hv.map_add, hv.map_mul, hv.map_right]

theorem Tiling.odd_quad (h : Tiling P J V c) (hp : ∀ w, P (rev w) = P w)
    (hv : Supported m v) :
    quad v (mirrorK P [plain]) = c plain * v P ^ 2 +
      2 * v P * avg (fun t => t * Mirror.lower P t v V) +
      avg (fun t => t^2 * quad (Mirror.lower P t v) (mirrorK V [plain])) := by
  have e : mirrorK P [plain] = fun l r =>
      P l * (P r * c plain + touch P V r) +
      (touch P V l * P r + across P V [plain] l r) :=
    funext fun l => funext fun r => h.odd hp l r
  have a := hv.quad_across P V [plain]
  change quad v (across P V [plain]) = avg (fun t => t^2 * quad (Mirror.lower P t v)
    (mirrorK V [plain])) at a
  rw [e, ← a, ← hv.eval_touch P V, quad, quad]
  have ee (l : Word) :
      v (fun r => P l * (P r * c plain + touch P V r) + (touch P V l * P r + across P V [plain] l r)) =
      P l * (v P * c plain + v (touch P V)) +
      (touch P V l * v P + v (across P V [plain] l)) := by
    rw [hv.map_add, hv.map_mul, hv.map_add, hv.map_right, hv.map_add, hv.map_mul]
  simp_rw [ee]
  rw [hv.map_add, hv.map_right, hv.map_add, hv.map_right]
  ring

end
end Lucky.Mirror
