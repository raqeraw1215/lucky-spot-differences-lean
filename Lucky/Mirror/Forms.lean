import Lucky.Mirror.Words
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite combinations of point evaluations and a cut that lowers the maximum length. -/
namespace Lucky.Mirror
open MeasureTheory
noncomputable section

abbrev Form := Series → ℝ
abbrev Kernel := Word → Word → ℝ

/-- Finite signed combinations supported on words of length at most m. -/
inductive Supported (m : ℕ) : Form → Prop
  | zero : Supported m (fun _ => 0)
  | point (u : Word) (hu : u.length ≤ m) : Supported m (fun f => f u)
  | add {v w : Form} : Supported m v → Supported m w → Supported m (fun f => v f + w f)
  | scale (c : ℝ) {v : Form} : Supported m v → Supported m (fun f => c * v f)

def atWord (w : Word) : Form := fun f => f w
def quad (v : Form) (k : Kernel) := v (fun l => v (k l))
def avg (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t

theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun t => f t + g t) = avg f + avg g :=
  intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

theorem avg_mul (c : ℝ) (f : ℝ → ℝ) : avg (fun t => c * f t) = c * avg f :=
  intervalIntegral.integral_const_mul c f

theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by simp [avg]

theorem avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ g t) : avg f ≤ avg g := by
  exact intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable ..) (hg.intervalIntegrable ..) h

theorem avg_pow (r : ℕ) :
    avg (fun t => t^r) = 1 / ((r:ℝ)+1) := by
  simp [avg, integral_pow]

theorem cut_cts (w : Word) {h : ℝ → Word → Color → Word → ℝ}
    (hc : ∀ l x r, Continuous (fun t => h t l x r)) : Continuous (fun t => cut w (h t)) := by
  induction w generalizing h with
  | nil => exact continuous_const
  | cons x w ih =>
    exact (hc [] x w).add (ih (h := fun t l y r => h t (x::l) y r) (fun _ _ _ => hc ..))

theorem avg_cut (w : Word) (h : ℝ → Word → Color → Word → ℝ)
    (hc : ∀ l x r, Continuous (fun t => h t l x r)) :
    avg (fun t => cut w (h t)) = cut w (fun l x r => avg (fun t => h t l x r)) := by
  induction w generalizing h with
  | nil => exact avg_const _
  | cons x w ih =>
    let h' := fun t l y r => h t (x::l) y r
    have c : ∀ l y r, Continuous (fun t => h' t l y r) := fun _ _ _ => hc ..
    exact (avg_add (hc [] x w) (cut_cts w c)).trans (congrArg (_ + ·) (ih h' c))

variable {m : ℕ} {v : Form}

theorem Supported.map_add (hv : Supported m v) (f g : Series) :
    v (fun w => f w + g w) = v f + v g := by
  induction hv with
  | zero => simp
  | point => rfl
  | add _ _ a b => dsimp only; rw [a, b]; ring
  | scale _ _ a => dsimp only; rw [a]; ring

theorem Supported.map_mul (hv : Supported m v) (c : ℝ) (f : Series) :
    v (fun w => c * f w) = c * v f := by
  induction hv with
  | zero => simp
  | point => rfl
  | add _ _ a b => dsimp only; rw [a, b]; ring
  | scale _ _ a => dsimp only; rw [a]; ring

theorem Supported.map_right (hv : Supported m v) (f : Series) (c : ℝ) :
    v (fun w => f w * c) = v f * c := by
  simpa only [mul_comm c] using hv.map_mul c f

theorem Supported.cts (hv : Supported m v) {f : ℝ → Series}
    (hc : ∀ w, Continuous (fun t => f t w)) : Continuous (fun t => v (f t)) := by
  induction hv with
  | zero => exact continuous_const
  | point w _ => exact hc w
  | add _ _ a b => exact a.add b
  | scale _ _ a => exact continuous_const.mul a

theorem Supported.integrate (hv : Supported m v) (f : ℝ → Series)
    (hc : ∀ w, Continuous (fun t => f t w)) :
    v (fun w => avg (fun t => f t w)) = avg (fun t => v (f t)) := by
  induction hv with
  | zero => exact (avg_const 0).symm
  | point => rfl
  | add va vb a b => dsimp only; rw [a, b, avg_add (va.cts hc) (vb.cts hc)]
  | scale c _ a => dsimp only; rw [a, avg_mul]

theorem Supported.sum_cut (hv : Supported m v) (u : Word)
    (f : Word → Color → Word → Series) :
    v (fun w => cut u (fun l x r => f l x r w)) = cut u (fun l x r => v (f l x r)) := by
  induction hv with
  | zero => exact (cut_zero u).symm
  | point => rfl
  | add _ _ a b => dsimp only; rw [a, b, cut_add]
  | scale _ _ a => dsimp only; rw [a, mul_cut]

def lower (P : Series) (t : ℝ) (v : Form) : Form :=
  fun f => v (fun w => cut w (fun l x r => P l * up x * t^r.length * f r))

theorem lower_point (P : Series) (t : ℝ) (w : Word) (hw : w.length ≤ m+1) :
    Supported m (lower P t (atWord w)) := by
  suffices e : ∀ (l : Word) (a : Word), a.length ≤ m+1 →
      Supported m (fun f => cut a (fun u x r => P (l++u) * up x * t^r.length * f r)) by
    simpa only [List.nil_append] using! e [] w hw
  intro l a
  induction a generalizing l with
  | nil => exact fun _ => .zero
  | cons x a ih =>
    intro ha
    have h : a.length ≤ m := by simp at ha; exact ha
    simp only [cut, List.append_nil]
    apply Supported.add
    · exact Supported.scale _ (.point a h)
    · simpa only [List.append_assoc, List.singleton_append] using ih (l++[x]) (by omega)

theorem Supported.lower (hv : Supported (m+1) v) (P : Series) (t : ℝ) :
    Supported m (Mirror.lower P t v) := by
  induction hv with
  | zero => exact .zero
  | point w hw => exact lower_point P t w hw
  | add _ _ a b => exact a.add b
  | scale c _ a => exact .scale c a

theorem Supported.lower_empty (hv : Supported 0 v) (P : Series) (t : ℝ) :
    Mirror.lower P t v = fun _ => 0 := by
  induction hv with
  | zero => rfl
  | point w hw =>
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    rfl
  | add _ _ a b =>
    funext f
    exact (congrArg₂ (· + ·) (congrFun a f) (congrFun b f)).trans (zero_add 0)
  | scale c _ a =>
    funext f
    exact (congrArg (c * ·) (congrFun a f)).trans (mul_zero _)

end
end Lucky.Mirror
