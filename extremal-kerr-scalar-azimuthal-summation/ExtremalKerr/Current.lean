import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ExtremalKerr.Radial
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology

/-- A classical solution of w'' + q w = 0 on the logarithmic radius. -/
structure Solves (q w v : ℝ → ℂ) : Prop where
  first : ∀ y, HasDerivAt w (v y) y
  second : ∀ y, HasDerivAt v (-(q y) * w y) y

def current (γ w v : ℂ) := (γ * conj w * v).im
def wr (f df g dg : ℂ) := f*dg - df*g

variable {q w v f df g dg : ℝ → ℂ}

theorem wronskian_constant (h : Solves q f df) (k : Solves q g dg)
    (x y : ℝ) : wr (f x) (df x) (g x) (dg x) = wr (f y) (df y) (g y) (dg y) := by
  have hh (t : ℝ) : HasDerivAt (fun z => wr (f z) (df z) (g z) (dg z)) 0 t := by
    convert ((h.first t).mul (k.second t)).sub ((h.second t).mul (k.first t)) using 1
    · rfl
    · ring
  exact is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) x y

theorem current_deriv (h : Solves q w v) (γ : ℂ) (t : ℝ) :
    HasDerivAt (fun y => current γ (w y) (v y))
      (γ.im * normSq (v t) - (γ * q t).im * normSq (w t)) t := by
  have hc : HasDerivAt (fun y => conj (w y)) (conj (v t)) t := (h.first t).star
  have hu := (hc.const_mul γ).mul (h.second t)
  have he : γ * conj (v t) * v t + γ * conj (w t) * (-q t * w t) =
      γ * ↑(normSq (v t)) - γ * q t * ↑(normSq (w t)) := by
    rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
    ring
  rw [he] at hu
  have hh := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  simpa only [Function.comp_def, Pi.mul_apply, imCLM_apply, sub_im, mul_im, ofReal_re, ofReal_im,
    mul_zero, zero_add, current] using hh

theorem conserved_flux (h : Solves q w v) (hq : ∀ y, (q y).im = 0)
    (x y : ℝ) : current 1 (w x) (v x) = current 1 (w y) (v y) := by
  have hh (t : ℝ) : HasDerivAt (fun z => current 1 (w z) (v z)) 0 t := by
    simpa [hq] using current_deriv h 1 t
  exact is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) x y

/-- A strictly dissipative rotated potential admits no nonzero solution
whose rotated current vanishes at both ends. -/
theorem zero_of_current_limits (h : Solves q w v) {γ : ℂ}
    (hγ : γ.im ≤ 0) (hq : ∀ t, 0 < (γ * q t).im)
    (hl : Tendsto (fun t => current γ (w t) (v t)) atBot (𝓝 0))
    (hr : Tendsto (fun t => current γ (w t) (v t)) atTop (𝓝 0)) :
    w = 0 ∧ v = 0 := by
  let J := fun t => current γ (w t) (v t)
  have hd := current_deriv h γ
  have hmono : Antitone J := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hγ (normSq_nonneg _)).trans
      (mul_nonneg (hq t).le (normSq_nonneg _)))
  have hj : J = fun _ => 0 := funext (fun t =>
    le_antisymm (hmono.ge_of_tendsto hl t) (hmono.le_of_tendsto hr t))
  have hw : w = 0 := by
    funext t
    have hz : HasDerivAt J 0 t := by rw [hj]; exact hasDerivAt_const t 0
    have hz' := (hd t).unique hz
    by_contra hn
    have h1 := mul_pos (hq t) (normSq_pos.mpr (show w t ≠ 0 from hn))
    have h2 := mul_nonpos_of_nonpos_of_nonneg hγ (normSq_nonneg (v t))
    linarith
  refine ⟨hw, ?_⟩
  funext t
  have h1 := h.first t
  rw [hw] at h1
  exact h1.unique (hasDerivAt_const t 0)

end
end ExtremalKerr.Radial

