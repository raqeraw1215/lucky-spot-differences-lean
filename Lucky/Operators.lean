import Lucky.Differences
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Interface with Mathlib's forward difference and iterated real derivative. -/
namespace Lucky
open Filter
open scoped Topology
noncomputable section

theorem delta_eq_fwdDiff (h : ℕ) (f : ℕ → ℝ) :
    delta h f = (fwdDiff (1:ℕ))^[h] f := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ← ih]; rfl

variable {a x : ℝ} {f g : ℝ → ℝ}

theorem NegSlope.next (hd : NegSlope a f g) (hx : a < x) (r : ℕ) :
    (-1:ℝ)^(r+1) * iteratedDeriv (r+1) f x = (-1:ℝ)^r * iteratedDeriv r g x := by
  have he : deriv f =ᶠ[𝓝 x] (fun y => -g y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (hd y hy).deriv
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq r, iteratedDeriv_fun_neg, pow_succ]
  ring

theorem StrictCM.iterated_pos {r : ℕ} (hf : StrictCM a r f) (hx : a < x) :
    0 < (-1:ℝ)^r * iteratedDeriv r f x := by
  induction r generalizing f with
  | zero => simpa using hf.pos x hx
  | succ r ih =>
    obtain ⟨_, g, d, hg⟩ := hf
    rw [d.next hx]
    exact ih hg

theorem real_derivatives {j : ℕ} (hj : 2 ≤ j) (hx : (j:ℝ) < x) (r : ℕ) :
    0 < (-1:ℝ)^(r+1) * iteratedDeriv (r+1) (fun y => Real.log (extension j y)) x ∧
    ∀ t : ℝ, 0 < t → 0 < (-1:ℝ)^r * iteratedDeriv r (fun y => (extension j y)^t) x := by
  obtain ⟨_, d, g⟩ := log_slope hj
  constructor
  · simp only [extension, Real.log_exp]
    rw [d.next hx]
    exact (g r).iterated_pos hx
  · intro t ht
    exact (power_cm hj ht r).iterated_pos hx

theorem powered_forward {j n h : ℕ} (hj : 2 ≤ j) (hn : j ≤ n) (hh : 1 ≤ h)
    {t : ℝ} (ht : 0 < t) :
    0 < (-1:ℝ)^h * (fwdDiff (1:ℕ))^[h] (fun k => Real.log (D j k)) n ∧
    0 < (-1:ℝ)^h * (fwdDiff (1:ℕ))^[h] (fun k => (D j k)^t) n := by
  rw [← delta_eq_fwdDiff, ← delta_eq_fwdDiff]
  exact ⟨log_differences hj hn hh, power_differences hj hn ht h⟩

end
end Lucky
