import ExtremalKerr.KerrWeightedAxis
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The radial slice norm in the logarithmic coordinate used by the Green equation. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set MeasureTheory

/-- The shift from Boyer–Lindquist time to future regular time, with its
additive constant fixed to zero and \(x=r-M\). -/
def kerrFutureTimeShift (M x : ℝ) : ℝ :=
  2*M*Real.log x - 2*M^2/x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The change of variable \(x=e^y\) carries the slice density to the square of
the Green equation's weight after the rescaling \(u=\sqrt{x}R\). -/
theorem kerrAxisWeight_slice_density {M : ℝ} (hM : 0 < M) (η : ℝ) (R : ℝ → E) (y : ℝ) :
    ‖(kerrAxisWeight M η y:ℂ) • ((Real.exp (y/2):ℂ) • R (Real.exp y))‖^2 =
      Real.exp y * ((M+Real.exp y)^2 * Real.exp (-(2*η)*kerrFutureTimeShift M (Real.exp y)) *
        ‖R (Real.exp y)‖^2) := by
  have hw : kerrAxisWeight M η y =
      (M+Real.exp y)*Real.exp (-η*kerrFutureTimeShift M (Real.exp y)) := by
    rw [kerrAxisWeight,kerrFutureTimeShift,Real.log_exp,Real.exp_neg,div_eq_mul_inv]
    congr 2
    ring
  have hpow (t : ℝ) : Real.exp t ^ 2 = Real.exp (2*t) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hPhase : Real.exp (-η*kerrFutureTimeShift M (Real.exp y))^2 =
      Real.exp (-(2*η)*kerrFutureTimeShift M (Real.exp y)) := by
    rw [hpow]
    congr 1
    ring
  have hRad : Real.exp (y/2)^2 = Real.exp y := by
    rw [hpow]
    congr 1
    ring
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (kerrAxisWeight_pos hM η y).le,Real.norm_of_nonneg (Real.exp_pos _).le,hw]
  simp only [mul_pow,hPhase,hRad]
  ring

/-- The physical weighted condition in the exterior slice and the condition used
in the logarithmic radial equation are equivalent. -/
theorem kerrAxisWeight_integrable_iff {M : ℝ} (hM : 0 < M) (η : ℝ) (R : ℝ → E) :
    (Integrable fun y => ‖(kerrAxisWeight M η y:ℂ) • ((Real.exp (y/2):ℂ) • R (Real.exp y))‖^2) ↔
      IntegrableOn (fun x => (M+x)^2 * Real.exp (-(2*η)*kerrFutureTimeShift M x) * ‖R x‖^2) (Ioi 0) := by
  simp_rw [kerrAxisWeight_slice_density hM η R]
  simpa only [smul_eq_mul] using MeasureTheory.integrable_comp_exp
    (fun x : ℝ => (M+x)^2 * Real.exp (-(2*η)*kerrFutureTimeShift M x) * ‖R x‖^2)

end
end ExtremalKerr.Radial.Entire
