import Lucky.Mirror.Tiles
import Lucky.Mirror.Forms

/-! Decomposition at the midpoint. A letter on the right is read in reverse with
its two weights exchanged. The continuous parameter records the interior length. -/
namespace Lucky.Mirror
noncomputable section

def mirrorK (P : Series) (mid : Word) : Kernel :=
  fun u v => P (u ++ (mid ++ rev v))

def touch (P V : Series) (u : Word) : ℝ :=
  cut u (fun l x r => P l * (up x * V r / ((r.length:ℝ)+2)))

def across (P V : Series) (mid : Word) : Kernel := fun u v =>
  cut u fun l x r =>
  cut v fun a y b =>
    P l * (up x * mirrorK V mid r b * up y /
      ((r.length:ℝ) + b.length + mid.length + 2)) * P a

def twoCuts (P : Series) (k : Kernel) (t : ℝ) : Kernel := fun u v =>
  lower P t (atWord u) (fun r => lower P t (atWord v) (k r))

variable {P J V : Series} {c : Color → ℝ}

theorem Tiling.even (h : Tiling P J V c) (hP : ∀ w, P (rev w) = P w) (u v : Word) :
    mirrorK P [] u v = P u * P v + across P V [] u v := by
  rw [mirrorK, List.nil_append, h.split, hP]
  congr 1
  apply cut_congr
  intro l x r _
  rw [cut_rev]
  apply cut_congr
  intro a y b _
  rw [h.arc, hP, dn_flip]
  simp only [mirrorK, List.nil_append, List.length_append, rev_length, Nat.cast_add,
    List.length_nil, Nat.cast_zero, add_zero]

theorem Tiling.end_plain (h : Tiling P J V c) (u : Word) :
    P (u++[plain]) = P u * c plain + touch P V u := by
  rw [h.one_right, h.single, touch]
  congr 1
  apply cut_congr
  intro l x r _
  rw [h.arc, show dn plain = 1 by simp [dn, plain], mul_one]

theorem Tiling.odd (h : Tiling P J V c) (hP : ∀ w, P (rev w) = P w) (u v : Word) :
    mirrorK P [plain] u v = P u * (P v * c plain + touch P V v) +
      (touch P V u * P v + across P V [plain] u v) := by
  have e : P ([plain]++rev v) = P v * c plain + touch P V v := by
    rw [← hP, rev_append, rev_rev, rev_cons, rev_nil, List.nil_append, flip_plain, h.end_plain]
  rw [mirrorK, h.split, e]
  congr 1
  unfold touch across
  rw [cut_mul, ← cut_add]
  apply cut_congr
  intro l x r _
  rw [List.singleton_append, cut, h.arc, hP, show dn plain = 1 by simp [dn,plain],
    mul_one, List.append_nil, cut_rev]
  congr 1
  apply cut_congr
  intro a y b _
  rw [h.arc, hP, dn_flip]
  simp only [mirrorK, List.singleton_append, List.length_append,
    List.length_cons, List.length_nil, rev_length, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
  ring

theorem touch_avg (P V : Series) (u : Word) :
    touch P V u = avg (fun t => t * lower P t (atWord u) V) := by
  simp only [touch, lower, atWord, mul_cut]
  rw [avg_cut u (fun t l x r => t * (P l * up x * t ^ r.length * V r))
      (by intros; fun_prop)]
  apply cut_congr
  intro l x r _
  have e : (fun t : ℝ => t * (P l * up x * t ^ r.length * V r)) =
      fun t => P l * up x * V r * t^(r.length+1) := by
    funext t
    rw [pow_succ]
    ring
  rw [e, avg_mul, avg_pow, Nat.cast_add, Nat.cast_one]
  ring

theorem across_avg (P V : Series) (mid u v : Word) :
    across P V mid u v =
      avg (fun t => t^(mid.length+1) * twoCuts P (mirrorK V mid) t u v) := by
  let T := fun (t : ℝ) (l : Word) (x : Color) (r : Word) (a : Word) (y : Color) (b : Word) =>
    t^(mid.length+1) * (P l * up x * t^r.length *
      (P a * up y * t^b.length * mirrorK V mid r b))
  have hc (l x r a y b) : Continuous (fun t => T t l x r a y b) := by unfold T; fun_prop
  have eq (t : ℝ) : t^(mid.length+1) * twoCuts P (mirrorK V mid) t u v =
      cut u (fun l x r => cut v (T t l x r)) := by
    simp only [twoCuts, lower, atWord, mul_cut, T]
  simp_rw [eq]
  rw [avg_cut u (fun t l x r => cut v (T t l x r))
    (fun l x r => cut_cts v (h := fun t => T t l x r) (hc l x r))]
  apply cut_congr
  intro l x r _
  rw [avg_cut v (fun t => T t l x r) (hc l x r)]
  apply cut_congr
  intro a y b _
  have e : (fun t => T t l x r a y b) =
      fun t : ℝ => (P l * up x * mirrorK V mid r b * up y * P a) *
        t^(r.length+b.length+mid.length+1) := by
    funext t
    unfold T
    simp only [pow_add]
    ring
  rw [e, avg_mul, avg_pow]
  push_cast
  ring

end
end Lucky.Mirror
