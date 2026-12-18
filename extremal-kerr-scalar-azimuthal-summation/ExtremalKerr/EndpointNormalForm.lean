import ExtremalKerr.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Normal form at the two radial ends

The same equation applies at the horizon, with the inverse radial
coordinate, and at infinity. We write the normalization in an
unscaled complex coordinate so that its frequency dependence is explicit.
-/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex

def slope (k b z : ℂ) := I * (k + b/z)
def phase (k b z : ℂ) := Complex.exp (I*k*z + I*b*Complex.log z)
def potential (k b c lam z : ℂ) := (k+b/z+c/z^2)^2 - lam/z^2
def residual (k b c lam z : ℂ) :=
  (2*k*c-lam-I*b)/z^2 + 2*b*c/z^3 + c^2/z^4

variable {k b c lam z : ℂ}

theorem phase_ne (k b z : ℂ) : phase k b z ≠ 0 := Complex.exp_ne_zero _

theorem phase_deriv (hz : z ∈ slitPlane) :
    HasDerivAt (phase k b) (slope k b z * phase k b z) z := by
  have hd : HasDerivAt (fun w : ℂ => I*k*w + I*b*log w) (I*k + I*b*z⁻¹) z := by
    have hh := (((hasDerivAt_id z).const_mul (I*k)).add
      ((Complex.hasDerivAt_log hz).const_mul (I*b)))
    rw [mul_one] at hh
    exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  change HasDerivAt (fun w => exp (I*k*w + I*b*log w)) _ z
  convert hd.cexp using 1
  unfold slope phase
  rw [div_eq_mul_inv]
  ring

theorem slope_deriv (hz : z ≠ 0) :
    HasDerivAt (slope k b) (-I*b/z^2) z := by
  have hd := ((((hasDerivAt_id z).inv hz).const_mul b).const_add k).const_mul I
  convert hd using 1
  · ext1 x
    change I * (k + b / x) = I * (k + b * x⁻¹)
    rw [div_eq_mul_inv]
  · change -I*b/z^2 = I*(b*(-1/z^2))
    ring

theorem phase_removal (hz : z ≠ 0) :
    slope k b z ^ 2 - I*b/z^2 + potential k b c lam z = residual k b c lam z := by
  unfold slope potential residual
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The logarithmic potential on the original radial coordinate
reduces to the endpoint potential for either choice of outward variable. -/
theorem infinity_potential (M m E S : ℝ) (ζ z : ℂ) (hz : z ≠ 0) :
    z^2 * potential ζ (2*M*ζ) (kappa M m ζ) (angularValue M m E S ζ) z =
      Radial.potential M m E S ζ z + 1/4 := by
  unfold potential Radial.potential
  field_simp
  ring

theorem horizon_potential (M m E S : ℝ) (ζ z : ℂ) (hz : z ≠ 0) :
    z^2 * potential (kappa M m ζ) (2*M*ζ) ζ (angularValue M m E S ζ) z =
      Radial.potential M m E S ζ z⁻¹ + 1/4 := by
  unfold potential Radial.potential
  field_simp
  ring

/-- If the regular amplitude solves the equation after removing the
outgoing phase, restoring the phase gives the second-order endpoint equation. -/
theorem restore_phase {a a' : ℂ → ℂ} (hz : z ∈ slitPlane)
    (ha : HasDerivAt a (a' z) z)
    (ha' : HasDerivAt a' (-(2*slope k b z)*a' z - residual k b c lam z*a z) z) :
    HasDerivAt (fun w => phase k b w * a w)
      (phase k b z * (slope k b z*a z+a' z)) z ∧
    HasDerivAt (fun w => phase k b w * (slope k b w*a w+a' w))
      (-potential k b c lam z * (phase k b z*a z)) z := by
  have hp := phase_deriv (k := k) (b := b) hz
  have hs := slope_deriv (k := k) (b := b) (slitPlane_ne_zero hz)
  constructor
  · convert hp.mul ha using 1
    ring
  · convert hp.mul (((hs.mul ha).add ha')) using 1
    rw [← phase_removal (k := k) (b := b) (c := c) (lam := lam)
      (slitPlane_ne_zero hz)]
    simp only [Pi.add_apply,Pi.mul_apply]
    ring

end
end ExtremalKerr.Radial.Endpoint
