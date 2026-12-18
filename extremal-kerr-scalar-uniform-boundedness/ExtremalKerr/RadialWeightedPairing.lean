import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Dual observation of a weighted square-integrable radial field. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Filter MeasureTheory
open scoped InnerProductSpace

/-- A spatial pairing is absolutely convergent and obeys the dual weighted
Cauchy–Schwarz inequality. -/
theorem weighted_inner_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u ψ : ℝ → E} {L : ℝ → ℝ} (hL : Continuous L) (hLpos : ∀ x, 0 < L x)
    (hu : AEStronglyMeasurable u) (hψ : AEStronglyMeasurable ψ)
    (hu₂ : Integrable (fun x => (L x*‖u x‖)^2))
    (hψ₂ : Integrable (fun x => (‖ψ x‖/L x)^2)) :
    Integrable (fun x => ⟪ψ x,u x⟫_ℂ) ∧
      (∫ x, ‖⟪ψ x,u x⟫_ℂ‖) ≤
        Real.sqrt (∫ x, (‖ψ x‖/L x)^2)*Real.sqrt (∫ x, (L x*‖u x‖)^2) := by
  let a := fun x => ‖ψ x‖/L x
  let b := fun x => L x*‖u x‖
  have haM : AEStronglyMeasurable a := by
    simp only [a,div_eq_mul_inv]
    exact hψ.norm.mul (hL.inv₀ (fun x => (hLpos x).ne')).aestronglyMeasurable
  have ha : MemLp a 2 volume := (memLp_two_iff_integrable_sq haM).mpr hψ₂
  have hb : MemLp b 2 volume :=
    (memLp_two_iff_integrable_sq (hL.aestronglyMeasurable.mul hu.norm)).mpr hu₂
  have hprod : Integrable (fun x => a x*b x) := ha.integrable_mul hb
  have hp (x : ℝ) : ‖⟪ψ x,u x⟫_ℂ‖ ≤ a x*b x := by
    have he : a x*b x = ‖ψ x‖*‖u x‖ := by
      dsimp only [a,b]
      rw [← mul_assoc,div_mul_cancel₀ _ (hLpos x).ne']
    rw [he]
    exact norm_inner_le_norm _ _
  have hi := hprod.mono' (hψ.inner hu) (Eventually.of_forall hp)
  refine ⟨hi,(integral_mono hi.norm hprod hp).trans ?_⟩
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure ℝ)) (f := a) (g := b)
    Real.HolderConjugate.two_two (Eventually.of_forall fun x => div_nonneg (norm_nonneg _) (hLpos x).le)
    (Eventually.of_forall fun x => mul_nonneg (hLpos x).le (norm_nonneg _))
    (by simpa using ha) (by simpa using hb)
  simpa only [Real.sqrt_eq_rpow,Real.rpow_two,a,b] using hH

end
end ExtremalKerr.Radial
