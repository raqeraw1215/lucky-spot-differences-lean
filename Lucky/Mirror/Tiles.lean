import Lucky.Mirror.Series
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FieldSimp

/-! Cutting a renewal sequence at a marked boundary.
A nonsingleton tile has two endpoints and an interior word. -/
namespace Lucky.Mirror
noncomputable section

variable {P J V F : Series}

/-- An exterior sequence and its tile weights. -/
structure Tiling (P J V : Series) (c : Color → ℝ) : Prop extends Renewal P J where
  single : ∀ x, J [x] = c x
  arc : ∀ (x : Color) (l : Word) (y : Color),
    J (x::(l++[y])) = up x * V l * dn y / ((l.length:ℝ)+2)

def both (x : Color) := up x + dn x

/-- One shared interior, two choices of singleton weight. -/
theorem tilings {F : Series} (hf : LastRule F) :
    ∃ V J P K, Tiling V J V both ∧ Tiling P K V roof ∧
      P = F + F ⋄ atom (fun x => roof x - up x) ⋄ P := by
  obtain ⟨H, hH⟩ := prime_exists hf.nil
  obtain ⟨V, hv, ev⟩ := base_change hH dn
  obtain ⟨P, hp, ep⟩ := base_change hH (fun x => roof x - up x)
  have d := kernel_deriv hf hH ev
  have s (x : Color) : H [x] = up x := by
    have e := congrFun d [x]
    rw [Pi.add_apply, show [x] = [] ++ [x] from rfl, atom_right] at e
    simpa [D, atom] using e
  have a (x : Color) (l : Word) (y : Color) :
      H (x::(l++[y])) = up x * V l * dn y / ((l.length:ℝ)+2) := by
    have e := congrFun d ((x::l)++[y])
    have ha : atom up ((x::l)++[y]) = 0 := by cases l <;> rfl
    rw [Pi.add_apply, ha, zero_add, atom_right, atom_conv] at e
    simp only [D, List.length_append, List.length_cons, List.length_nil, Nat.cast_add,
      Nat.cast_one, zero_add, List.cons_append] at e
    apply (eq_div_iff (by positivity)).mpr
    rw [← e]
    ring
  refine ⟨V, _, P, _, ⟨hv, ?_, ?_⟩, ⟨hp, ?_, ?_⟩, ep⟩
  · intro x
    exact congrArg (· + dn x) (s x)
  · intro x l y
    have h : atom dn (x::(l++[y])) = 0 := by cases l <;> rfl
    rw [Pi.add_apply, h, add_zero, a]
  · intro x
    change H [x] + (roof x - up x) = _
    rw [s]
    ring
  · intro x l y
    have h : atom (fun x => roof x - up x) (x::(l++[y])) = 0 := by cases l <;> rfl
    rw [Pi.add_apply, h, add_zero, a]

/-- The unique tile straddling the cut, if any, is indexed by its two endpoints. -/
theorem Renewal.split (h : Renewal P J) (u v : Word) :
    P (u++v) = P u * P v +
      cut u (fun l x r => cut v (fun s y t => P l * J (x::(r++s++[y])) * P t)) := by
  let G : Series := fun w => P (w++v)
  let C : Series := (unit-J) ⋄ G
  have e : P ⋄ C = G := by
    dsimp [C]
    rw [← conv_assoc, h.invRight, unit_conv]
  have c0 : C [] = P v := by simp [C, G, unit, h.zero]
  have c (x : Color) (w : Word) :
      C (x::w) = cut v (fun s y t => J (x::(w++s++[y])) * P t) := by
    have a := congrFun h.left ((x::w)++v)
    rw [Pi.add_apply, conv_append, show unit ((x::w)++v) = 0 from rfl, zero_add] at a
    dsimp only [C]
    rw [sub_conv, unit_conv, Pi.sub_apply]
    exact sub_eq_of_eq_add' a
  change G u = _
  rw [← e, conv_R, c0]
  congr 1
  apply cut_congr
  intro l x r _
  rw [c, mul_cut]
  exact cut_congr fun _ _ _ _ => (mul_assoc ..).symm

theorem Renewal.one_left (h : Renewal P J) (x : Color) (w : Word) :
    P (x::w) = J [x] * P w + cut w (fun s y t => J (x::(s++[y])) * P t) := by
  have a := congrFun h.left (x::w)
  rw [Pi.add_apply, conv_cons, h.zero, zero_mul, zero_add, show unit (x::w) = 0 from rfl,
    zero_add, conv_L] at a
  exact a

theorem Renewal.one_right (h : Renewal P J) (w : Word) (x : Color) :
    P (w++[x]) = P w * J [x] + cut w (fun l y r => P l * J (y::(r++[x]))) := by
  have a := h.split w [x]
  have e : P [x] = J [x] := by simpa [cut, h.nil] using h.one_left x []
  simpa only [e, cut, List.append_nil, h.nil, mul_one, add_zero] using a

theorem rev_tile {c : Color → ℝ} (h : Tiling P J V c) (hc : ∀ x, c (flip x) = c x)
    (w : Word) (ih : ∀ z : Word, z.length < w.length → V (rev z) = V z) :
    J (rev w) = J w := by
  cases w with
  | nil => rfl
  | cons x l =>
    induction l using List.reverseRecOn with
    | nil => simp [h.single, hc]
    | append_singleton l y _ =>
      have e := ih l (by simp; omega)
      rw [rev_cons, rev_append, rev_cons, rev_nil, List.nil_append,
        List.singleton_append, List.cons_append, h.arc, h.arc, e, rev_length,
        up_flip, dn_flip]
      ring

private theorem rev_by_length {c : Color → ℝ} (h : Tiling P J V c)
    (hc : ∀ x, c (flip x) = c x) (w : Word)
    (ih : ∀ z : Word, z.length < w.length → P (rev z) = P z)
    (iv : ∀ z : Word, z.length < w.length → V (rev z) = V z) :
    P (rev w) = P w := by
  have a := congrFun h.left (rev w)
  have b := congrFun h.right w
  rw [Pi.add_apply, conv_rev, conv_R] at a
  rw [Pi.add_apply, conv_R] at b
  have eu : unit (rev w) = unit w := by
    cases w with
    | nil => rfl
    | cons x xs =>
      rw [rev_cons]
      cases rev xs <;> rfl
  rw [eu, show (J ∘ rev) [] = 0 from h.zero, mul_zero, zero_add] at a
  rw [h.zero, mul_zero, zero_add] at b
  rw [a, b]
  congr 1
  apply cut_congr
  intro l x r e
  have hlt : l.length < w.length := by rw [e]; simp
  have hle : (x::r).length ≤ w.length := by rw [e]; simp
  simp only [Function.comp_apply]
  rw [ih l hlt, rev_tile h hc _ (fun _ hz => iv _ (hz.trans_le hle))]

theorem inner_rev (h : Tiling V J V both) (w : Word) : V (rev w) = V w := by
  induction w using (measure (fun u : Word => u.length)).wf.induction with
  | h w ih =>
    exact rev_by_length h (fun x => by simp [both, add_comm]) w ih ih

theorem outer_rev {K : Series} (h : Tiling P K V roof) (hv : Tiling V J V both)
    (w : Word) : P (rev w) = P w := by
  induction w using (measure (fun u : Word => u.length)).wf.induction with
  | h w ih =>
    exact rev_by_length h (fun _ => rfl) w ih (fun z _ => inner_rev hv z)

end
end Lucky.Mirror
