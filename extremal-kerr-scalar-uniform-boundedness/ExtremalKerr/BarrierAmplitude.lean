import ExtremalKerr.Current
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The amplitude and energy identities for a real radial mode with unit flux. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex
open scoped ComplexConjugate

def amplitude (w : ℝ → ℂ) (y : ℝ) := ‖w y‖

def amplitudeSlope (w v : ℝ → ℂ) (y : ℝ) := (conj (w y)*v y).re / amplitude w y

theorem real_prod_derivative {q w v : ℝ → ℂ} (hf : Solves q w v) (y : ℝ) :
    HasDerivAt (fun t => (conj (w t)*v t).re)
      (‖v y‖^2-(q y).re*‖w y‖^2) y := by
  have h := (current_deriv hf (-I) y).neg
  simp only [neg_im,I_im,neg_re,I_re,mul_im,neg_zero,zero_mul,neg_one_mul,zero_add,
    normSq_eq_norm_sq] at h
  apply (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv
  · ring
  · unfold current
    change _ = -((-I * conj (w t) * v t).im)
    rw [mul_assoc]
    simp only [mul_im,neg_re,neg_im,I_re,I_im,neg_zero,zero_mul,neg_one_mul,zero_add,neg_neg]

theorem amplitude_flux_square (w v : ℂ) :
    (conj w*v).re^2 + current 1 w v ^ 2 = ‖w‖^2*‖v‖^2 := by
  have h := Complex.sq_norm_sub_sq_re (conj w*v)
  rw [norm_mul,norm_conj,mul_pow] at h
  unfold current
  rw [one_mul]
  linarith

theorem amplitude_derivative {q w v : ℝ → ℂ} (hf : Solves q w v)
    {y : ℝ} (hw : w y ≠ 0) :
    HasDerivAt (amplitude w) (amplitudeSlope w v y) y := by
  have h := (hf.first y).norm_sq
  have h' : HasDerivAt (fun x => ‖w x‖^2) (2*(conj (w y)*v y).re) y := by
    simpa only [Complex.inner,mul_comm (v y) (conj (w y))] using h
  have hs := h'.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))
  unfold amplitudeSlope amplitude
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  apply hs.congr_deriv
  have hN : ‖w y‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp

theorem unit_flux_amplitude {q w v : ℝ → ℂ} (hf : Solves q w v)
    (hq : ∀ y, (q y).im = 0) (hJ : |current 1 (w 0) (v 0)| = 1) (y : ℝ) :
    0 < amplitude w y ∧
    HasDerivAt (amplitude w) (amplitudeSlope w v y) y ∧
    HasDerivAt (amplitudeSlope w v)
      (-(q y).re*amplitude w y + (amplitude w y ^ 3)⁻¹) y := by
  have hJ' : (current 1 (w y) (v y))^2 = 1 := by
    rw [conserved_flux hf hq y 0,← sq_abs,hJ,one_pow]
  have hw : w y ≠ 0 := by
    intro h
    simp [h,current] at hJ'
  have hu : 0 < amplitude w y := norm_pos_iff.mpr hw
  have hU := amplitude_derivative hf hw
  refine ⟨hu,hU,?_⟩
  have h := (real_prod_derivative hf y).div hU hu.ne'
  apply h.congr_deriv
  let u := amplitude w y
  let d := (conj (w y)*v y).re
  have he : d^2+1 = u^2*‖v y‖^2 := by
    have h := amplitude_flux_square (w y) (v y)
    rw [hJ'] at h
    exact h
  change ((‖v y‖^2-(q y).re*u^2)*u - d*(d/u))/u^2 = -(q y).re*u+(u^3)⁻¹
  have hu' : u ≠ 0 := hu.ne'
  field_simp
  linear_combination -he

theorem unit_flux_barrier_energy {q w v : ℝ → ℂ} (hf : Solves q w v)
    (hq : ∀ y, (q y).im = 0) (hJ : |current 1 (w 0) (v 0)| = 1) (y : ℝ) :
    HasDerivAt (fun t => amplitudeSlope w v t ^ 2 + (amplitude w t ^ 2)⁻¹)
      (-2*(q y).re*amplitude w y*amplitudeSlope w v y) y := by
  obtain ⟨hu,hU,hV⟩ := unit_flux_amplitude hf hq hJ y
  have h := (hV.pow 2).add ((hU.pow 2).inv (pow_ne_zero _ hu.ne'))
  apply h.congr_deriv
  let u := amplitude w y
  let d := amplitudeSlope w v y
  have hu' : u ≠ 0 := hu.ne'
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Pi.pow_apply]
  change 2*d*(-(q y).re*u+(u^3)⁻¹) + (-(2*u*d))/(u^2)^2 = -2*(q y).re*u*d
  field_simp
  ring

theorem unit_flux_energy_eq {q w v : ℝ → ℂ} (hf : Solves q w v)
    (hq : ∀ y, (q y).im = 0) (hJ : |current 1 (w 0) (v 0)| = 1) (y : ℝ) :
    amplitudeSlope w v y ^ 2 + (amplitude w y ^ 2)⁻¹ = ‖v y‖ ^ 2 := by
  have hu := (unit_flux_amplitude hf hq hJ y).1
  have hj : (current 1 (w y) (v y))^2 = 1 := by
    rw [conserved_flux hf hq y 0,← sq_abs,hJ,one_pow]
  have he := amplitude_flux_square (w y) (v y)
  rw [hj] at he
  have hn : amplitude w y ≠ 0 := hu.ne'
  change _ = amplitude w y ^ 2 * ‖v y‖^2 at he
  unfold amplitudeSlope
  field_simp
  linear_combination he

end
end ExtremalKerr.Radial.Entire
