import ExtremalKerr.Azimuthal
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Azimuthal integration commutes with the spatial derivatives used in the stationary equation. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology
attribute [local instance] positivePeriod

/-- Fourier coefficient on one azimuthal period, for a real-coordinate representative. -/
def chartMode (m : ℤ) (f : ℝ → ℂ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (a := 0) f m

theorem chartMode_periodicLift (m : ℤ) (f : RingField) :
    chartMode m (periodicLift f) = coeff f m := coeff_on f m

/-- The azimuthal coefficient depends continuously on the remaining variables
when the unprojected profile is jointly continuous. -/
theorem chartMode_continuous_parameter {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] (m : ℤ)
    {f : X → ℝ → ℂ} (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) :
    Continuous (fun x => chartMode m (f x)) := by
  let W := fun a : ℝ => fourier (-m) (a : Azimuth)
  have hW : Continuous W := (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  have hJ : Continuous (fun p : X × ℝ => W p.2 • f p.1 p.2) :=
    (hW.comp continuous_snd).smul hf
  have hi : Continuous (fun x => ∫ a in Icc (0:ℝ) (2*Real.pi), W a • f x a) :=
    continuous_parametric_integral_of_continuous hJ isCompact_Icc
  have he (x : X) : chartMode m (f x) =
      (1/(2*Real.pi):ℝ) • (∫ a in Icc (0:ℝ) (2*Real.pi), W a • f x a) := by
    rw [chartMode,fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le Real.two_pi_pos.le,
      sub_zero,setIntegral_congr_set Ioc_ae_eq_Icc]
  simp_rw [he]
  exact (continuous_const : Continuous (fun _ : X => (1/(2*Real.pi):ℝ))).smul hi

/-- The azimuthal derivative multiplier includes the constant mode. -/
theorem chartMode_azimuth_deriv (m : ℤ) {f df : ℝ → ℂ}
    (hf : ∀ a ∈ Icc 0 (2*Real.pi), HasDerivAt f (df a) a)
    (hdf : Continuous df) (hPeriod : f (2*Real.pi) = f 0) :
    chartMode m df = I*(m:ℂ)*chartMode m f := by
  have hInt : IntervalIntegrable df volume 0 (2*Real.pi) := hdf.intervalIntegrable _ _
  by_cases hm : m = 0
  · subst m
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hf x (by rwa [uIcc_of_le Real.two_pi_pos.le] at hx)) hInt
    rw [hPeriod,sub_self] at h0
    simp [chartMode,fourierCoeffOn_eq_integral,h0]
  · have he := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hm
      (fun a ha => hf a (by rwa [uIcc_of_le Real.two_pi_pos.le] at ha)) hInt
    rw [hPeriod, sub_self, mul_zero, zero_sub] at he
    change chartMode m f = _ at he
    have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    rw [he]
    unfold chartMode
    push_cast
    field_simp [I_ne_zero]
    ring

/-- Taking an azimuthal Fourier coefficient of a jointly continuous spatial
jet commutes with differentiation in the spatial variable. -/
theorem chartMode_spatial_deriv (m : ℤ) {u du : ℝ → ℝ → ℂ} {x : ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hdc : Continuous (fun p : ℝ × ℝ => du p.1 p.2))
    {U : Set ℝ} (hU : U ∈ 𝓝 x)
    (hd : ∀ y ∈ U, ∀ a ∈ Icc 0 (2*Real.pi), HasDerivAt (u · a) (du y a) y) :
    HasDerivAt (fun y => chartMode m (u y)) (chartMode m (du x)) x := by
  let T := 2*Real.pi
  let W := fun a : ℝ => fourier (-m) (a : Azimuth)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let f := fun y a => W a • u y a
  let g := fun y a => W a • du y a
  have hW : Continuous W := (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  have hFc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := (hW.comp continuous_snd).smul hc
  have hGc : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := (hW.comp continuous_snd).smul hdc
  obtain ⟨d,hd₀,hdU⟩ := Metric.mem_nhds_iff.mp hU
  have hball : Metric.closedBall x (d/2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hd₀)).trans hdU
  let V := Metric.ball x (d/2)
  have hV : V ∈ 𝓝 x := Metric.ball_mem_nhds _ (half_pos hd₀)
  have hK := (isCompact_closedBall x (d/2)).prod (isCompact_Icc (a := (0:ℝ)) (b := T))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hGc.continuousOn
  have hFa (y : ℝ) : Continuous (f y) :=
    hFc.comp (continuous_const.prodMk continuous_id)
  have hGa (y : ℝ) : Continuous (g y) :=
    hGc.comp (continuous_const.prodMk continuous_id)
  have hDom : ∀ᵐ a ∂μ, ∀ y ∈ V, ‖g y a‖ ≤ B :=
    (ae_restrict_mem measurableSet_Ioc).mono fun a ha y hy =>
      hB (y,a) ⟨Metric.ball_subset_closedBall hy,Ioc_subset_Icc_self ha⟩
  have hDer : ∀ᵐ a ∂μ, ∀ y ∈ V, HasDerivAt (f · a) (g y a) y :=
    (ae_restrict_mem measurableSet_Ioc).mono fun a ha y hy =>
      (hd y (hball (Metric.ball_subset_closedBall hy)) a (Ioc_subset_Icc_self ha)).const_smul (W a)
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := f) (F' := g)
    hV (Eventually.of_forall (fun y => (hFa y).aestronglyMeasurable)) (hFa x).integrableOn_Ioc
    (hGa x).aestronglyMeasurable hDom (integrable_const B) hDer).2
  have hMode (v : ℝ → ℂ) : chartMode m v = (1/T) • ∫ a, W a • v a ∂μ := by
    rw [chartMode,fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le Real.two_pi_pos.le,
      sub_zero]
  simp_rw [hMode]
  exact hD.const_smul (1/T:ℝ)

end
end ExtremalKerr
