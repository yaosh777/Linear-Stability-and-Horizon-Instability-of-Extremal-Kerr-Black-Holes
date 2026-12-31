import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.LIntegral

/-! An (L^2) bound for variable kernels with an integrable
translation-invariant majorant. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

private theorem ennreal_half_pow_two (a : ℝ≥0∞) : (a ^ (1/2 : ℝ))^2 = a := by
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

private theorem lintegral_mul_sq_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {b u : X → ℝ≥0∞} (hb : Measurable b) (hu : Measurable u) :
    (∫⁻ x, b x*u x ∂μ)^2 ≤ (∫⁻ x, b x ∂μ)*(∫⁻ x, b x*(u x)^2 ∂μ) := by
  let q (x : X) := b x ^ (1/2 : ℝ)
  have hq : Measurable q := hb.pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
      (p := 2) (q := 2) (by
        refine Real.holderConjugate_iff.mpr ⟨by norm_num,?_⟩
        norm_num)
      hq.aemeasurable (hq.mul hu).aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two,mul_pow,q,ennreal_half_pow_two,
    ← mul_assoc,← pow_two] at h
  exact (pow_le_pow_left' h 2).trans_eq (by rw [mul_pow,ennreal_half_pow_two,ennreal_half_pow_two])

/-- The squared (L^2) mass of an integral against a variable kernel
is bounded by the squared (L^1) mass of the translation envelope
times the squared (L^2) mass of the input. -/
theorem kernel_lintegral_sq_le {E V : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure E) [IsAddLeftInvariant μ] [IsNegInvariant μ] [SFinite μ]
    {K : E × E → V} {b u : E → ℝ≥0∞} (hb : Measurable b) (hu : Measurable u)
    (hK : ∀ x y, ‖K (x,y)‖ₑ ≤ b (x-y)*u y) :
    (∫⁻ x, ‖∫ y, K (x,y) ∂μ‖ₑ^2 ∂μ) ≤
      (∫⁻ x, b x ∂μ)^2 * (∫⁻ y, (u y)^2 ∂μ) := by
  let B := ∫⁻ x, b x ∂μ
  have hbxy : Measurable (fun xy : E × E => b (xy.1-xy.2)) :=
    hb.comp (measurable_fst.sub measurable_snd)
  have hprod : Measurable (fun xy : E × E => b (xy.1-xy.2)*(u xy.2)^2) :=
    hbxy.mul ((hu.comp measurable_snd).pow_const _)
  calc
    (∫⁻ x, ‖∫ y, K (x,y) ∂μ‖ₑ^2 ∂μ)
        ≤ ∫⁻ x, B*(∫⁻ y, b (x-y)*(u y)^2 ∂μ) ∂μ := by
          apply lintegral_mono
          intro x
          have hi : ‖∫ y, K (x,y) ∂μ‖ₑ ≤ ∫⁻ y, b (x-y)*u y ∂μ :=
            (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (hK x))
          refine (pow_le_pow_left' hi 2).trans ?_
          have h := lintegral_mul_sq_le μ (b := fun y => b (x-y))
            (hb.comp (measurable_const.sub measurable_id)) hu
          simpa only [lintegral_sub_left_eq_self] using h
    _ = B*(∫⁻ y, ∫⁻ x, b (x-y)*(u y)^2 ∂μ ∂μ) := by
      rw [lintegral_const_mul B hprod.lintegral_prod_right',
        lintegral_lintegral_swap hprod.aemeasurable]
    _ = (∫⁻ x, b x ∂μ)^2 * (∫⁻ y, (u y)^2 ∂μ) := by
      have he (y : E) : (∫⁻ x, b (x-y)*(u y)^2 ∂μ) = B*(u y)^2 := by
        have hm : Measurable (fun x => b (x-y)) := hb.comp (measurable_id.sub measurable_const)
        rw [lintegral_mul_const _ hm,lintegral_sub_right_eq_self]
      simp_rw [he]
      rw [lintegral_const_mul B (hu.pow_const 2),pow_two,mul_assoc]

end
end ExtremalKerr
