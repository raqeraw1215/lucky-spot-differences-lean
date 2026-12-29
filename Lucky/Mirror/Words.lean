import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Coefficients of series in noncommuting letters, indexed by finite words. -/
namespace Lucky.Mirror
noncomputable section

/-- A position has a weight for a lucky hit, an unlucky hit and an exterior singleton. -/
structure Color where
  yes : ℚ
  no : ℚ
  outer : ℚ
  deriving DecidableEq, Repr

abbrev Word := List Color
abbrev Series := Word → ℝ

def up (x : Color) : ℝ := x.yes
def dn (x : Color) : ℝ := x.no
def roof (x : Color) : ℝ := x.outer
def plain : Color := ⟨1,1,1⟩
def flip (x : Color) : Color := ⟨x.no, x.yes, x.outer⟩
def rev (l : Word) : Word := l.reverse.map flip

@[simp] theorem flip_flip (x : Color) : flip (flip x) = x := rfl
@[simp] theorem flip_plain : flip plain = plain := rfl
@[simp] theorem up_flip (x : Color) : up (flip x) = dn x := rfl
@[simp] theorem dn_flip (x : Color) : dn (flip x) = up x := rfl
@[simp] theorem roof_flip (x : Color) : roof (flip x) = roof x := rfl
@[simp] theorem rev_nil : rev [] = [] := rfl
@[simp] theorem rev_cons (x : Color) (l : Word) : rev (x::l) = rev l ++ [flip x] := by
  simp [rev]
@[simp] theorem rev_append (l r : Word) : rev (l++r) = rev r ++ rev l := by simp [rev]
@[simp] theorem rev_rev (l : Word) : rev (rev l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]
@[simp] theorem rev_length (l : Word) : (rev l).length = l.length := by simp [rev]

/-- Sum over all distinguished letters w = l ++ [x] ++ r. -/
def cut : Word → (Word → Color → Word → ℝ) → ℝ
  | [], _ => 0
  | x::s, h => h [] x s + cut s (fun l y r => h (x::l) y r)

variable {w : Word} {h g : Word → Color → Word → ℝ}

theorem cut_congr (e : ∀ l x r, w = l ++ x::r → h l x r = g l x r) : cut w h = cut w g := by
  induction w generalizing h g with
  | nil => rfl
  | cons x s ih =>
    rw [cut, cut, e [] x s rfl]
    exact congrArg (_ + ·) (ih fun l y r hl => e (x::l) y r (congrArg (x::·) hl))

theorem cut_zero (w : Word) : cut w (fun _ _ _ => 0) = 0 := by
  induction w <;> simp_all [cut]

theorem cut_eq_zero (e : ∀ l x r, w = l ++ x::r → h l x r = 0) : cut w h = 0 :=
  (cut_congr (g := fun _ _ _ => 0) e).trans (cut_zero w)

theorem cut_add (w : Word) (h g : Word → Color → Word → ℝ) :
    cut w (fun l x r => h l x r + g l x r) = cut w h + cut w g := by
  induction w generalizing h g with
  | nil => simp [cut]
  | cons x s ih => simp only [cut, ih]; ring

theorem mul_cut (c : ℝ) (w : Word) (h : Word → Color → Word → ℝ) :
    c * cut w h = cut w (fun l x r => c * h l x r) := by
  induction w generalizing h with
  | nil => simp [cut]
  | cons x s ih => rw [cut, cut, mul_add, ih]

theorem cut_mul (w : Word) (h : Word → Color → Word → ℝ) (c : ℝ) :
    cut w h * c = cut w (fun l x r => h l x r * c) := by
  rw [mul_comm, mul_cut]
  exact cut_congr fun _ _ _ _ => mul_comm _ _

theorem cut_append (u v : Word) (h : Word → Color → Word → ℝ) :
    cut (u++v) h = cut u (fun l x r => h l x (r++v)) + cut v (fun l x r => h (u++l) x r) := by
  induction u generalizing h with
  | nil => simp [cut]
  | cons x u ih => simp only [List.cons_append, cut, ih, add_assoc]

theorem cut_rev (w : Word) (h : Word → Color → Word → ℝ) :
    cut (rev w) h = cut w (fun l x r => h (rev r) (flip x) (rev l)) := by
  induction w generalizing h with
  | nil => rfl
  | cons x w ih =>
    rw [rev_cons, cut_append, ih]
    simp only [cut, rev_nil, rev_cons, List.append_nil, zero_add, add_comm]

theorem cut_comm (u v : Word) (z : Word → Color → Word → Word → Color → Word → ℝ) :
    cut u (fun l x r => cut v (z l x r)) =
      cut v (fun l x r => cut u (fun a b c => z a b c l x r)) := by
  induction u generalizing z with
  | nil => simp [cut, cut_zero]
  | cons x u ih =>
    simp only [cut]
    rw [cut_add, ih (fun a b c => z (x::a) b c)]

/-- Convolution by all prefix/suffix splits, including the empty words. -/
def conv : Series → Series → Series
  | f, g, [] => f [] * g []
  | f, g, x::s => f [] * g (x::s) + conv (fun l => f (x::l)) g s

scoped infixl:70 " ⋄ " => Lucky.Mirror.conv

def unit : Series
  | [] => 1
  | _::_ => 0

def atom (a : Color → ℝ) : Series
  | [x] => a x
  | _ => 0

def D (f : Series) : Series := fun w => w.length * f w

@[simp] theorem conv_nil (f g : Series) : (f ⋄ g) [] = f [] * g [] := rfl
theorem conv_cons (f g : Series) (x : Color) (s : Word) :
    (f ⋄ g) (x::s) = f [] * g (x::s) + ((fun l => f (x::l)) ⋄ g) s := rfl

theorem conv_R (f g : Series) (w : Word) :
    (f ⋄ g) w = f w * g [] + cut w (fun l x r => f l * g (x::r)) := by
  induction w generalizing f with
  | nil => simp [cut]
  | cons x w ih => rw [conv_cons, ih, cut]; ring

theorem conv_L (f g : Series) (w : Word) :
    (f ⋄ g) w = f [] * g w + cut w (fun l x r => f (l++[x]) * g r) := by
  induction w generalizing f with
  | nil => simp [cut]
  | cons x w ih => rw [conv_cons, ih, cut]; rfl

theorem conv_add (f g h : Series) : f ⋄ (g+h) = f ⋄ g + f ⋄ h := by
  funext w
  simp only [Pi.add_apply, conv_R, mul_add, cut_add]
  ring

theorem add_conv (f g h : Series) : (f+g) ⋄ h = f ⋄ h + g ⋄ h := by
  funext w
  simp only [Pi.add_apply, conv_R, add_mul, cut_add]
  ring

theorem sub_conv (f g h : Series) : (f-g) ⋄ h = f ⋄ h - g ⋄ h := by
  symm
  apply sub_eq_iff_eq_add.mpr
  rw [← add_conv, sub_add_cancel]

theorem conv_scale (c : ℝ) (f g : Series) :
    (fun w => c * f w) ⋄ g = fun w => c * (f ⋄ g) w := by
  funext w
  rw [conv_R, conv_R, mul_add, mul_cut]
  simp only [mul_assoc]

theorem conv_assoc (f g h : Series) : (f ⋄ g) ⋄ h = f ⋄ (g ⋄ h) := by
  funext w
  induction w generalizing f g with
  | nil => simp [mul_assoc]
  | cons x s ih =>
    rw [conv_cons, conv_cons f (g ⋄ h), conv_nil, conv_cons g h]
    have e : (fun l => (f ⋄ g) (x::l)) =
        (fun l => f [] * g (x::l)) + ((fun l => f (x::l)) ⋄ g) := rfl
    rw [e, add_conv, conv_scale (f []) (fun l => g (x::l)), Pi.add_apply, ih]
    ring

@[simp] theorem unit_conv (f : Series) : unit ⋄ f = f := by
  funext w
  rw [conv_L]
  have h : ∀ l x, unit (l++[x]) = 0 := by rintro (_|⟨a,l⟩) x <;> rfl
  simp only [h, zero_mul, cut_zero, add_zero, show unit [] = 1 from rfl, one_mul]

@[simp] theorem conv_unit (f : Series) : f ⋄ unit = f := by
  funext w
  simp [conv_R, unit, cut_zero]

theorem atom_conv (a : Color → ℝ) (f : Series) (x : Color) (w : Word) :
    (atom a ⋄ f) (x::w) = a x * f w := by
  rw [conv_cons]
  have e : (fun l => atom a (x::l)) = fun l => a x * unit l := by
    funext l
    cases l <;> simp [atom, unit]
  rw [e, conv_scale, unit_conv]
  simp [atom]

theorem marked (f : Series) (a : Color → ℝ) (g : Series) (w : Word) :
    (f ⋄ atom a ⋄ g) w = cut w (fun l x r => f l * a x * g r) := by
  rw [conv_assoc, conv_R]
  simp [atom_conv, atom, mul_assoc]

theorem D_add (f g : Series) : D (f+g) = D f + D g := by
  funext w; simp [D, mul_add]

@[simp] theorem D_unit : D unit = 0 := by
  funext w; cases w <;> simp [D, unit]

theorem D_conv (f g : Series) : D (f ⋄ g) = (D f) ⋄ g + f ⋄ (D g) := by
  funext w
  simp only [D, conv_R, Pi.add_apply, List.length_nil, Nat.cast_zero, zero_mul, mul_zero,
    zero_add, mul_add, mul_cut]
  simp only [mul_assoc, add_assoc]
  congr 1
  rw [← cut_add]
  apply cut_congr
  intro l x r e
  rw [e, List.length_append, Nat.cast_add]
  ring

end
end Lucky.Mirror
