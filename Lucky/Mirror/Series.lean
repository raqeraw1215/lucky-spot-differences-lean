import Lucky.Mirror.Words

/-! Last-arrival recurrences and renewal kernels for the marked counts. -/
namespace Lucky.Mirror
noncomputable section

theorem conv_sub (f g h : Series) : f ⋄ (g-h) = f ⋄ g - f ⋄ h := by
  symm
  apply sub_eq_iff_eq_add.mpr
  rw [← conv_add, sub_add_cancel]

theorem atom_right (f : Series) (a : Color → ℝ) (w : Word) (x : Color) :
    (f ⋄ atom a) (w++[x]) = f w * a x := by
  induction w generalizing f with
  | nil => simp [conv_cons, atom]
  | cons y w ih =>
    rw [List.cons_append, conv_cons, ih]
    have : atom a (y::(w++[x])) = 0 := by cases w <;> rfl
    rw [this, mul_zero, zero_add]

theorem conv_append (f g : Series) (u v : Word) :
    (f ⋄ g) (u++v) = (f ⋄ fun w => g (w++v)) u +
      cut v (fun l x r => f (u++l++[x]) * g r) := by
  rw [conv_L, cut_append, conv_L]
  simp only [List.append_assoc, add_assoc]

theorem conv_rev (f g : Series) (w : Word) :
    (f ⋄ g) (rev w) = ((g ∘ rev) ⋄ (f ∘ rev)) w := by
  rw [conv_R, cut_rev, conv_L]
  simp only [Function.comp_apply, rev_append, rev_cons, rev_nil, List.nil_append]
  congr 1
  · exact mul_comm ..
  · exact cut_congr fun _ _ _ _ => mul_comm _ _

def Contract (Φ : Series → Series) : Prop :=
  ∀ (f g : Series) (w : Word), (∀ u : Word, u.length < w.length → f u = g u) → Φ f w = Φ g w

private theorem exists_series {Φ : Series → Series} (h : Contract Φ) :
    ∃ f, f = Φ f := by
  let v (n : ℕ) := Φ^[n] (0 : Series)
  have step (n : ℕ) : v (n+1) = Φ (v n) := Function.iterate_succ_apply' ..
  have stable (n m : ℕ) (w : Word) (hn : w.length < n) (hm : w.length < m) :
      v n w = v m w := by
    induction n generalizing m w with
    | zero => omega
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [step, step]
        apply h
        exact fun u hu => ih m u (by omega) (by omega)
  refine ⟨fun w : Word => v (w.length+1) w, ?_⟩
  funext w
  rw [step]
  exact h _ _ w fun u hu => stable _ _ u hu (by omega)

/-- Geometric series for a kernel with zero constant term. -/
theorem renewal_exists (J : Series) (j : J [] = 0) :
    ∃ P, P = unit + J ⋄ P ∧ P = unit + P ⋄ J := by
  obtain ⟨L,hL⟩ : ∃ L : Series, L = unit + J ⋄ L := by
    apply exists_series (Φ := fun f => unit + J ⋄ f)
    intro f g w e
    simp only [Pi.add_apply, conv_L, j, zero_mul, zero_add]
    congr 1
    apply cut_congr
    intro l x r hw
    rw [e r (by rw [hw]; simp; omega)]
  obtain ⟨R,hR⟩ : ∃ R : Series, R = unit + R ⋄ J := by
    apply exists_series (Φ := fun f => unit + f ⋄ J)
    intro f g w e
    simp only [Pi.add_apply, conv_R, j, mul_zero, zero_add]
    congr 1
    apply cut_congr
    intro l x r hw
    rw [e l (by rw [hw]; simp)]
  have a := congrArg (fun f => R ⋄ f) hL
  have b := congrArg (fun f => f ⋄ L) hR
  simp only [conv_add, conv_unit] at a
  simp only [add_conv, unit_conv, conv_assoc] at b
  have : R = L := add_right_cancel (a.symm.trans b)
  subst R
  exact ⟨L,hL,hR⟩

/-- The normalized parking count will be shown to obey this equation directly
by separating at the position occupied by the last car. -/
structure LastRule (F : Series) : Prop where
  nil : F [] = 1
  recEq : D F = F ⋄ atom up ⋄ F + D F ⋄ atom dn ⋄ F

/-- Left and right expansions at a renewal point. -/
structure Renewal (P J : Series) : Prop where
  zero : J [] = 0
  left : P = unit + J ⋄ P
  right : P = unit + P ⋄ J

theorem Renewal.nil {P J : Series} (h : Renewal P J) : P [] = 1 := by
  have e := congrFun h.left []
  simpa [h.zero, unit] using e

theorem Renewal.invLeft {P J : Series} (h : Renewal P J) : (unit-J) ⋄ P = unit := by
  rw [sub_conv, unit_conv]
  exact sub_eq_of_eq_add h.left

theorem Renewal.invRight {P J : Series} (h : Renewal P J) : P ⋄ (unit-J) = unit := by
  rw [conv_sub, conv_unit]
  exact sub_eq_of_eq_add h.right

theorem prime_exists {F : Series} (h : F [] = 1) : ∃ K, Renewal F K := by
  obtain ⟨L, e, g⟩ := renewal_exists (unit-F) (by simp [h, unit])
  have s : Renewal L (unit-F) := ⟨by simp [h, unit], e, g⟩
  have a : F ⋄ L = unit := by simpa using s.invLeft
  have b : L ⋄ F = unit := by simpa using s.invRight
  refine ⟨unit-L, by simp [s.nil, unit], ?_, ?_⟩
  · rw [sub_conv, unit_conv, b, add_sub_cancel]
  · rw [conv_sub, conv_unit, a, add_sub_cancel]

theorem renew_change {F K V B : Series} (h : Renewal F K) (g : Renewal V (K+B)) :
    V = F + F ⋄ B ⋄ V := by
  have r := congrArg (fun f => F ⋄ f) g.invLeft
  change F ⋄ ((unit - (K+B)) ⋄ V) = F ⋄ unit at r
  rw [← conv_assoc, sub_add_eq_sub_sub, conv_sub, h.invRight, sub_conv,
    unit_conv, conv_unit] at r
  exact (sub_eq_iff_eq_add.mp r)

theorem base_change {F K : Series} (h : Renewal F K) (d : Color → ℝ) :
    ∃ V, Renewal V (K+atom d) ∧ V = F + F ⋄ atom d ⋄ V := by
  have z : (K+atom d) [] = 0 := by simp [h.zero, atom]
  obtain ⟨V, l, r⟩ := renewal_exists (K+atom d) z
  have hv : Renewal V (K+atom d) := ⟨z,l,r⟩
  exact ⟨V,hv,renew_change h hv⟩

theorem kernel_deriv {F K V : Series} (hf : LastRule F) (hk : Renewal F K)
    (hv : V = F + F ⋄ atom dn ⋄ V) :
    D K = atom up + atom up ⋄ V ⋄ atom dn := by
  have a : D K ⋄ F = (unit-K) ⋄ D F := by
    have t := congrArg D hk.left
    rw [D_add, D_unit, zero_add, D_conv] at t
    rw [sub_conv, unit_conv]
    exact (eq_sub_of_add_eq t.symm)
  have b : D K = atom up + D K ⋄ F ⋄ atom dn := by
    have e := congrArg (fun z => (unit-K) ⋄ z) hf.recEq
    change (unit-K) ⋄ D F = (unit-K) ⋄ _ at e
    rw [← a, conv_add, ← conv_assoc, ← conv_assoc, hk.invLeft, unit_conv,
      ← conv_assoc (unit-K), ← conv_assoc (unit-K), ← a] at e
    have r := congrArg (fun f => f ⋄ (unit-K)) e
    simpa only [add_conv, conv_assoc, hk.invRight, conv_unit] using r
  have c : D K ⋄ F = atom up ⋄ V := by
    have l := congrArg (fun f => f ⋄ V) b
    have r := congrArg (fun f => D K ⋄ f) hv
    simp only [add_conv, conv_add, conv_assoc] at l r
    exact add_right_cancel (r.symm.trans l)
  rw [← c]
  exact b

end
end Lucky.Mirror
