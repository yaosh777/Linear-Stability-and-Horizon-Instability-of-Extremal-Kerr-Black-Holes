import ExtremalKerr.Synthesis
import Mathlib.Analysis.Fourier.AddCircle

/-! Azimuthal derivatives and the normalized Parseval identity. -/

namespace ExtremalKerr
noncomputable section
open Real MeasureTheory Set
local instance period_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

def periodicLift (f : RingField) (x : ℝ) := f (x : Azimuth)

def AzDerivative (f g : RingField) : Prop :=
  ∀ x : ℝ, HasDerivAt (periodicLift f) (periodicLift g x) x

theorem periodicLift_cont (f : RingField) : Continuous (periodicLift f) :=
  f.continuous.comp (AddCircle.continuous_mk' _)

theorem coeff_on (f : RingField) (m : ℤ) :
    fourierCoeffOn (show 0 < 2*π by positivity) (periodicLift f) m = coeff f m := by
  have he (T : ℝ) (ht : T = 2*π) :
      (1/T) • (∫ x in (0:ℝ)..2*π,
        fourier (-m) (x : AddCircle T) • periodicLift f x) = coeff f m := by
    subst T
    rw [coeff, fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
    rfl
  rw [fourierCoeffOn_eq_integral]
  exact he _ (sub_zero _)

theorem AzDerivative.coeff_mul {f g : RingField} (h : AzDerivative f g)
    {m : ℤ} (hm : m ≠ 0) : coeff g m = Complex.I * m * coeff f m := by
  have hz : periodicLift f (2*π) = periodicLift f 0 := by
    simp [periodicLift, AddCircle.coe_period]
  have he := fourierCoeffOn_of_hasDerivAt (show 0 < 2*π by positivity) hm
    (fun x _ => h x) ((periodicLift_cont g).intervalIntegrable _ _)
  rw [hz, sub_self, mul_zero, zero_sub, coeff_on, coeff_on] at he
  rw [he]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hi := Complex.I_ne_zero
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  push_cast
  field_simp
  ring

theorem coeff_le (f : RingField) (m : ℤ) : ‖coeff f m‖ ≤ ‖f‖ := by
  have h := lipschitzWith_iff_norm_sub_le.mp (coeff_lipschitz m) f 0
  have hz : coeff 0 m = 0 := by simp [coeff,fourierCoeff]
  simpa [hz] using h

def meanSquare (f : RingField) : ℝ :=
  (2*π)⁻¹ * ∫ x in (0:ℝ)..(2*π), ‖periodicLift f x‖^2

theorem ring_parseval (f : RingField) :
    HasSum (fun m => ‖coeff f m‖^2) (meanSquare f) := by
  have h : MemLp (periodicLift f) 2 (volume.restrict (Ioc 0 (2*π))) :=
    (memLp_two_iff_integrable_sq_norm (periodicLift_cont f).aestronglyMeasurable).2
      (((periodicLift_cont f).norm.pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
  have he := hasSum_sq_fourierCoeffOn (show 0 < 2*π by positivity) h
  simpa only [coeff_on, sub_zero, smul_eq_mul,meanSquare] using he

end
end ExtremalKerr

