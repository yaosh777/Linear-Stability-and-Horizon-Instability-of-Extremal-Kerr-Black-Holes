import ExtremalKerr.KerrModeDifferentiation
import ExtremalKerr.SmoothIntervalIntegral

/-! The azimuthal projection as a smooth rotation integral. -/

namespace ExtremalKerr
noncomputable section
open Real Complex MeasureTheory
open scoped ContDiff
attribute [local instance] positivePeriod

/-- The exponential weight in the azimuthal projection. -/
def azimuthalWeight (m : ℤ) (b : ℝ) : ℂ := fourier (-m) (b : Azimuth)

theorem azimuthalWeight_smooth (m : ℤ) : ContDiff ℝ ∞ (azimuthalWeight m) := by
  unfold azimuthalWeight
  simp only [fourier_coe_apply]
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

theorem chartMode_eq_intervalIntegral (m : ℤ) (f : ℝ → ℂ) :
    chartMode m f = (1/(2*π):ℝ) • ∫ b in (0:ℝ)..2*π, azimuthalWeight m b*f b := by
  have he (T : ℝ) (hT : T = 2*π) :
      (1/T) • (∫ b in (0:ℝ)..2*π, fourier (-m) (b : AddCircle T) • f b) =
        (1/(2*π):ℝ) • ∫ b in (0:ℝ)..2*π, azimuthalWeight m b*f b := by
    subst T
    rfl
  rw [chartMode,fourierCoeffOn_eq_integral]
  exact he _ (sub_zero _)

/-- Smooth dependence of a Fourier coefficient on all real parameters,
including parameters that enter through a rotation. -/
theorem chartMode_smooth_parameter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (m : ℤ) {f : E × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => chartMode m (fun b => f (x,b))) := by
  simp only [chartMode_eq_intervalIntegral]
  have hc : ContDiff ℝ ∞ (fun _ : E => (1/(2*π):ℝ)) := contDiff_const
  exact hc.smul (contDiff_parametric_intervalIntegral
    (((azimuthalWeight_smooth m).comp contDiff_snd).mul hf) _ _)

theorem chartMode_zero (m : ℤ) : chartMode m (fun _ => 0) = 0 := by
  simp [chartMode_eq_intervalIntegral]

theorem chartMode_add (m : ℤ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    chartMode m (fun b => f b+g b) = chartMode m f+chartMode m g := by
  have hw := (azimuthalWeight_smooth m).continuous
  have hfi : IntervalIntegrable (fun b => azimuthalWeight m b*f b) volume 0 (2*π) :=
    (hw.mul hf).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun b => azimuthalWeight m b*g b) volume 0 (2*π) :=
    (hw.mul hg).intervalIntegrable _ _
  simp only [chartMode_eq_intervalIntegral,mul_add]
  rw [intervalIntegral.integral_add hfi hgi,smul_add]

theorem chartMode_mul_left (m : ℤ) (c : ℂ) (f : ℝ → ℂ) :
    chartMode m (fun b => c*f b) = c*chartMode m f :=
  fourierCoeffOn.const_mul f c m Real.two_pi_pos

theorem chartMode_div_const (m : ℤ) (c : ℂ) (f : ℝ → ℂ) :
    chartMode m (fun b => f b/c) = chartMode m f/c := by
  simpa only [div_eq_mul_inv,mul_comm] using chartMode_mul_left m c⁻¹ f

theorem chartMode_sub (m : ℤ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    chartMode m (fun b => f b-g b) = chartMode m f-chartMode m g := by
  simp only [sub_eq_add_neg]
  rw [chartMode_add m (g := fun b => -g b) hf hg.neg]
  simpa only [neg_one_mul] using congrArg (chartMode m f + ·) (chartMode_mul_left m (-1) g)

private theorem azimuthalWeight_translate (m : ℤ) (a b : ℝ) :
    azimuthalWeight m b = fourier m (a : Azimuth)*azimuthalWeight m (b+a) := by
  simp only [azimuthalWeight,fourier_coe_apply,← Complex.exp_add,Int.cast_neg,Complex.ofReal_add]
  congr 1
  ring

/-- A shifted representative under the coefficient integral is exactly
the continuous azimuthal mode at the shift angle. -/
theorem chartMode_periodicLift_translate (m : ℤ) (f : RingField) (a : ℝ) :
    chartMode m (fun b => periodicLift f (b+a)) = mode f m (a : Azimuth) := by
  let h (b : ℝ) := azimuthalWeight m b*periodicLift f b
  have hp : Function.Periodic h (2*π) := by
    intro b
    have hb : ((b+2*π : ℝ) : Azimuth) = (b : Azimuth) := by
      rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
    unfold h azimuthalWeight periodicLift
    rw [hb]
  have he : (fun b => azimuthalWeight m b*periodicLift f (b+a)) =
      fun b => fourier m (a : Azimuth)*h (b+a) := by
    funext b
    change _ = fourier m (a : Azimuth)*(azimuthalWeight m (b+a)*periodicLift f (b+a))
    rw [← mul_assoc,← azimuthalWeight_translate m a b]
  rw [chartMode_eq_intervalIntegral,he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π) a,
    hp.intervalIntegral_add_eq a 0,zero_add]
  rw [mode,← chartMode_periodicLift m f,chartMode_eq_intervalIntegral]
  change (1/(2*π):ℝ) • (fourier m (a : Azimuth)*∫ b in (0:ℝ)..2*π, h b) =
    ((1/(2*π):ℝ) • (∫ b in (0:ℝ)..2*π, h b))*fourier m (a : Azimuth)
  rw [Algebra.smul_def,Algebra.smul_def]
  ring

/-- The continuous map whose value at each angle is the given azimuthal mode. -/
def ringProjection (m : ℤ) (f : RingField) : RingField :=
  coeff f m • fourier m

@[simp] theorem ringProjection_apply (m : ℤ) (f : RingField) (a : Azimuth) :
    ringProjection m f a = mode f m a := rfl

@[simp] theorem ringProjection_zero (m : ℤ) : ringProjection m 0 = 0 := by
  have h : coeff 0 m = 0 := by simp [coeff,fourierCoeff]
  simp [ringProjection,h]

end
end ExtremalKerr
