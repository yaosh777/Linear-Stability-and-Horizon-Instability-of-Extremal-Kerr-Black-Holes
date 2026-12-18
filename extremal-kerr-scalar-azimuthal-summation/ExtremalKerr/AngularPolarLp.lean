import ExtremalKerr.AngularPolarNorm

/-! The square-integrability class of the polar lift and its inverse. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Set
open scoped NNReal ENNReal Real

def lineJacobiMeasure (m : ℤ) : Measure ℝ :=
  cosineMeasure.withDensity (fun x => (Real.toNNReal (weightReal m x) : ℝ≥0∞))

theorem polarArea_ae_polarInterval : ∀ᵐ θ ∂polarArea, θ ∈ Ioo 0 π :=
  (withDensity_absolutelyContinuous Radial.polarMeasure _).ae_le
    (ae_restrict_mem measurableSet_Ioo)

theorem polarLift_memLp_iff (m : ℤ) {p : ℝ → ℂ} (hp : Measurable p) :
    MemLp (polarLift m.natAbs p) 2 polarArea ↔ MemLp p 2 (lineJacobiMeasure m) := by
  have hP : Measurable (polarLift m.natAbs p) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).measurable.pow_const _
      |>.mul (hp.comp Real.continuous_cos.measurable)
  have hw : Measurable (fun x => Real.toNNReal (weightReal m x)) := by
    unfold weightReal
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable]
  simp only [← normSq_eq_norm_sq,lineJacobiMeasure]
  rw [integrable_withDensity_iff_integrable_smul hw]
  let g := fun x => Real.toNNReal (weightReal m x) • normSq (p x)
  have hg : Measurable g := hw.smul (continuous_normSq.measurable.comp hp)
  have hi := integrable_map_measure (μ := polarArea) (f := Real.cos) (g := g)
    hg.aestronglyMeasurable Real.continuous_cos.measurable.aemeasurable
  rw [cos_measurePreserving.map_eq] at hi
  have he : (fun θ => normSq (polarLift m.natAbs p θ)) =ᵐ[polarArea] g ∘ Real.cos := by
    filter_upwards [polarArea_ae_polarInterval] with θ hθ
    have hx : Real.cos θ ∈ Ioo (-1) 1 := Real.cosPartialHomeomorph.map_source hθ
    rw [polarLift_normSq]
    change weightReal m (Real.cos θ)*normSq (p (Real.cos θ)) =
      (Real.toNNReal (weightReal m (Real.cos θ)) : ℝ)*normSq (p (Real.cos θ))
    rw [Real.coe_toNNReal _ (weightReal_nonneg m (Ioo_subset_Icc_self hx))]
  exact (integrable_congr he).trans hi.symm

theorem polarUnlift_memLp (m : ℤ) {f : ℝ → ℂ} (hf : Measurable f) (h : MemLp f 2 polarArea) :
    MemLp (polarUnlift m.natAbs f) 2 (lineJacobiMeasure m) := by
  have hg : Measurable (polarUnlift m.natAbs f) := by
    unfold polarUnlift
    fun_prop
  apply (polarLift_memLp_iff m hg).mp
  exact (memLp_congr_ae (polarArea_ae_polarInterval.mono fun θ hθ =>
    (polarLift_unlift _ f hθ).symm)).mp h

attribute [local instance] Measure.Subtype.measureSpace

theorem jacobiMeasure_subtype_val (m : ℤ) :
    MeasurePreserving (Subtype.val : ClosedCosineInterval → ℝ) (jacobiMeasure m) (lineJacobiMeasure m) := by
  let e : ClosedCosineInterval → ℝ := Subtype.val
  have hE : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hBase : Measure.map e (volume : Measure ClosedCosineInterval) = cosineMeasure := by
    change Measure.map Subtype.val (Measure.comap Subtype.val (volume : Measure ℝ)) = _
    rw [map_comap_subtype_coe measurableSet_Icc,cosineMeasure]
    exact Measure.restrict_congr_set (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc).symm
  refine ⟨hE.measurable,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hE.measurable hs,jacobiMeasure,lineJacobiMeasure,
    withDensity_apply _ (hE.measurable hs),withDensity_apply _ hs]
  let d := fun x => (Real.toNNReal (weightReal m x) : ℝ≥0∞)
  calc
    _ = ∫⁻ x : ClosedCosineInterval, s.indicator d (e x) := by
      rw [← lintegral_indicator (hE.measurable hs)]
      apply lintegral_congr
      intro x
      by_cases hx : e x ∈ s
      · simp only [indicator_of_mem hx, indicator_of_mem (show x ∈ e ⁻¹' s from hx),d]
        congr 1
        apply NNReal.eq
        exact (Real.coe_toNNReal _ (weightReal_nonneg m x.property)).symm
      · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ e ⁻¹' s from hx)]
    _ = ∫⁻ x, s.indicator d x ∂cosineMeasure := by rw [← hE.lintegral_map,hBase]
    _ = _ := lintegral_indicator hs d

theorem polarLift_memLp_jacobi_iff (m : ℤ) {p : ℝ → ℂ} (hp : Measurable p) :
    MemLp (polarLift m.natAbs p) 2 polarArea ↔
      MemLp (fun x : ClosedCosineInterval => p x) 2 (jacobiMeasure m) := by
  rw [polarLift_memLp_iff m hp,← (jacobiMeasure_subtype_val m).map_eq]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).memLp_map_measure_iff

end
end ExtremalKerr.AngularSpectral
