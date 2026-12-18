import ExtremalKerr.KerrRay
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Logarithmic transformation of the scalar radial equation

R is a function of x = r - M on the open half-line, P = x² dR/dx.
The change of dependent variable is differentiated here, before the
separate issue of continuation off the real axis.
-/

namespace ExtremalKerr.Radial
noncomputable section
open Complex

def X (M y : ℝ) := M * Real.exp y
def H (M y : ℝ) : ℂ := Real.sqrt (X M y)
def K (M m : ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  (((x:ℂ)+M)^2 + (M:ℂ)^2) * ζ - M*m

def radialQ (M m E S : ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  K M m ζ x ^ 2 / (x:ℂ)^2 - angularValue M m E S ζ

structure RadialEquation (M m E S : ℝ) (ζ : ℂ) (R P : ℝ → ℂ) : Prop where
  field : ∀ x, 0 < x → HasDerivAt R (P x / (x:ℂ)^2) x
  momentum : ∀ x, 0 < x → HasDerivAt P (-radialQ M m E S ζ x * R x) x

def state (M : ℝ) (R : ℝ → ℂ) (y : ℝ) := H M y * R (X M y)
def velocity (M : ℝ) (R P : ℝ → ℂ) (y : ℝ) :=
  state M R y / 2 + P (X M y) / H M y

variable {M m E S : ℝ} {ζ : ℂ} {R P : ℝ → ℂ}

theorem X_pos (hM : 0 < M) (y : ℝ) : 0 < X M y := mul_pos hM (Real.exp_pos y)
theorem H_ne (hM : 0 < M) (y : ℝ) : H M y ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (X_pos hM y)).ne'

theorem H_sq (hM : 0 < M) (y : ℝ) : H M y ^ 2 = (X M y : ℂ) := by
  rw [H, ← ofReal_pow, Real.sq_sqrt (X_pos hM y).le]

theorem X_deriv (M y : ℝ) : HasDerivAt (X M) (X M y) y :=
  (Real.hasDerivAt_exp y).const_mul M

theorem H_deriv (hM : 0 < M) (y : ℝ) : HasDerivAt (H M) (H M y / 2) y := by
  have hh := ((X_deriv M y).sqrt (X_pos hM y).ne').ofReal_comp
  have hn := H_ne hM y
  convert hh using 1
  · rfl
  rw [ofReal_div, ofReal_mul, ofReal_ofNat, ← H_sq hM y]
  change H M y / 2 = H M y ^ 2 / (2 * H M y)
  field_simp

theorem normal_potential {x : ℝ} (hx : 0 < x) :
    potential M m E S ζ x = radialQ M m E S ζ x - 1/4 := by
  have hn := ofReal_ne_zero.mpr hx.ne'
  have hk : ζ * x + 2*M*ζ + kappa M m ζ / x = K M m ζ x / x := by
    unfold kappa K
    field_simp
    ring
  rw [potential, hk, div_pow, radialQ]

theorem state_deriv (hM : 0 < M) (h : RadialEquation M m E S ζ R P) (y : ℝ) :
    HasDerivAt (state M R) (velocity M R P y) y := by
  have hf := (h.field _ (X_pos hM y)).scomp y (X_deriv M y)
  have hh := (H_deriv hM y).mul hf
  have hn := H_ne hM y
  convert hh using 1
  · rfl
  · rw [Complex.real_smul, ← H_sq hM y]
    unfold velocity state
    simp only [Function.comp_apply]
    field_simp

theorem transformed (hM : 0 < M) (h : RadialEquation M m E S ζ R P) :
    Solves (fun y => potential M m E S ζ (X M y)) (state M R) (velocity M R P) := by
  refine ⟨state_deriv hM h, ?_⟩
  intro y
  have hp := (h.momentum _ (X_pos hM y)).scomp y (X_deriv M y)
  have hn := H_ne hM y
  have hh := ((state_deriv hM h y).div_const 2).add (hp.div (H_deriv hM y) hn)
  convert hh using 1
  · rfl
  · rw [normal_potential (X_pos hM y), Complex.real_smul, ← H_sq hM y]
    unfold velocity state
    simp only [Function.comp_apply]
    field_simp
    ring

end
end ExtremalKerr.Radial

