import ExtremalKerr.RadialGreenVector
import ExtremalKerr.HolomorphicIntegral

/-! Dependence of radial source integrals on compact parameter sets. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]
  {E : Type*} [NormedAddCommGroup E]

private theorem compactSection_continuous {K : Set X} {a b : ℝ} {F : X → ℝ → E}
    (hF : ContinuousOn (fun p : X × ℝ => F p.1 p.2) (K ×ˢ Icc a b)) {p : X} (hp : p ∈ K) :
    ContinuousOn (F p) (Icc a b) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hp,hx⟩)

theorem compactRadialIntegral_continuous [NormedSpace ℝ E] [CompleteSpace E] {K : Set X} (hK : IsCompact K) {a b : ℝ}
    {F : X → ℝ → E} (hF : ContinuousOn (fun p : X × ℝ => F p.1 p.2) (K ×ˢ Icc a b)) :
    ContinuousOn (fun p => ∫ x in Icc a b, F p x) K := by
  obtain ⟨B,hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hAE : ∀ᵐ x ∂(volume.restrict (Icc a b)), x ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  exact continuousOn_of_dominated
    (fun p hp => (compactSection_continuous hF hp).aestronglyMeasurable measurableSet_Icc)
    (fun p hp => hAE.mono fun x hx => hB (p,x) ⟨hp,hx⟩)
    (integrable_const B)
    (hAE.mono fun x hx => hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp,hx⟩))

theorem compactRadialIntegral_hol [NormedSpace ℂ E] [CompleteSpace E]
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) {a b : ℝ} {F : ℂ → ℝ → E}
    (hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (K ×ˢ Icc a b))
    (hHol : ∀ x ∈ Icc a b, DifferentiableOn ℂ (F · x) U) :
    DifferentiableOn ℂ (fun p => ∫ x in Icc a b, F p x) U := by
  classical
  let G := fun (p : ℂ) (x : ℝ) => if p ∈ K then F p x else 0
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  obtain ⟨B,hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hAE : ∀ᵐ x ∂μ, x ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have hg (p : ℂ) : AEStronglyMeasurable (G p) μ := by
    by_cases hp : p ∈ K
    · simpa only [G,ite_eq_left hp,μ] using
        (compactSection_continuous hF hp).aestronglyMeasurable (μ := volume) measurableSet_Icc
    · simp only [G,ite_eq_right hp]
      exact aestronglyMeasurable_const
  have h := Endpoint.differentiable_integral hU hg (integrable_const B)
    (hAE.mono fun x hx => ⟨(hHol x hx).congr (fun p hp => ite_eq_left (hUK hp)),
      fun p hp => by rw [show G p x = F p x from ite_eq_left (hUK hp)]; exact hB (p,x) ⟨hUK hp,hx⟩⟩)
  exact h.congr (fun p hp => integral_congr_ae (Eventually.of_forall fun x => (ite_eq_left (hUK hp) : G p x = F p x).symm))

/-- Both moving endpoint integrals are continuous for a jointly continuous compact source. -/
theorem radialPrimitives_continuous [NormedSpace ℝ E] [CompleteSpace E] {K : Set X} (hK : IsCompact K) {a b : ℝ} {F : X → ℝ → E}
    (hF : ContinuousOn (fun p : X × ℝ => F p.1 p.2) (K ×ˢ univ))
    (hSupport : ∀ p ∈ K, ∀ x ∉ Icc a b, F p x = 0)
    {Y : X → ℝ} (hY : ContinuousOn Y K) :
    ContinuousOn (fun p => leftIntegral (F p) (Y p)) K ∧
    ContinuousOn (fun p => rightIntegral (F p) (Y p)) K := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let G := fun (p : X) => (Iio (Y p)).indicator (F p)
  have hSec (p : X) (hp : p ∈ K) : Continuous (F p) := continuousOn_univ.mp
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hp,mem_univ _⟩))
  have hEq (p : X) (hp : p ∈ K) : (∫ x, G p x ∂μ) = leftIntegral (F p) (Y p) := by
    rw [show (∫ x, G p x ∂μ) = ∫ x in Icc a b, G p x from rfl,
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := G p)
        (fun x hx => by simp [G,hSupport p hp x hx])]
    exact integral_indicator measurableSet_Iio
  have hComp : ContinuousOn (fun p : X × ℝ => F p.1 p.2) (K ×ˢ Icc a b) :=
    hF.mono (prod_mono_right (subset_univ _))
  obtain ⟨B,hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hComp
  have hB₀ : ∀ p ∈ K, ∀ x ∈ Icc a b, ‖G p x‖ ≤ max B 0 := by
    intro p hp x hx
    by_cases h : x ∈ Iio (Y p)
    · simpa only [G,indicator_of_mem h] using (hB (p,x) ⟨hp,hx⟩).trans (le_max_left B 0)
    · simp only [G,indicator_of_notMem h,norm_zero,le_max_right]
  have hLeft : ContinuousOn (fun p => leftIntegral (F p) (Y p)) K := by
    apply ContinuousOn.congr _ (fun p hp => (hEq p hp).symm)
    intro p hp
    have hmem : ∀ᶠ q in 𝓝[K] p, q ∈ K := self_mem_nhdsWithin
    apply continuousWithinAt_of_dominated
      (hmem.mono fun q hq => ((hSec q hq).aestronglyMeasurable (μ := μ)).indicator measurableSet_Iio)
      (hmem.mono fun q hq => (ae_restrict_mem measurableSet_Icc).mono fun x hx => hB₀ q hq x hx)
      (integrable_const (max B 0))
    have hAway : ∀ᵐ x ∂μ, x ≠ Y p := μ.ae_ne _
    filter_upwards [hAway] with x hx
    rcases lt_or_gt_of_ne hx with hl|hg
    · have hEv := (hY p hp).tendsto.eventually (Ioi_mem_nhds hl)
      have hc := hF.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
        (fun q hq => ⟨hq,mem_univ x⟩)
      exact (hc p hp).congr_of_eventuallyEq_of_mem (hEv.mono fun q hq => indicator_of_mem (show x ∈ Iio (Y q) from hq) (F q)) hp
    · have hEv := (hY p hp).tendsto.eventually (Iio_mem_nhds hg)
      have hz : ContinuousWithinAt (fun _ : X => (0:E)) K p := continuousWithinAt_const
      exact hz.congr_of_eventuallyEq_of_mem
                (hEv.mono fun q hq => indicator_of_notMem (show x ∉ Iio (Y q) from
          not_lt_of_ge (show Y q < x from hq).le) (F q)) hp
  refine ⟨hLeft,?_⟩
  have hWhole : ContinuousOn (fun p => ∫ x, F p x) K :=
    (compactRadialIntegral_continuous hK hComp).congr (fun p hp =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hSupport p hp)).symm)
  apply (hWhole.sub hLeft).congr
  intro p hp
  have hInt : Integrable (F p) := (hSec p hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun x hx => by
        by_contra h
        exact hx (hSupport p hp x h)))
  have hDisj : Disjoint (Iio (Y p)) (Ici (Y p)) :=
    disjoint_left.mpr fun x h₁ h₂ => (not_lt_of_ge (show Y p ≤ x from h₂)) (show x < Y p from h₁)
  have hSplit : (∫ x, F p x) = leftIntegral (F p) (Y p)+rightIntegral (F p) (Y p) := by
    rw [← setIntegral_univ,← union_compl_self (Iio (Y p)),compl_Iio]
    exact (setIntegral_union hDisj measurableSet_Ici hInt.integrableOn hInt.integrableOn).trans
      (congrArg ((∫ x in Iio (Y p), F p x)+·) integral_Ici_eq_integral_Ioi)
  change rightIntegral (F p) (Y p) = (∫ x, F p x) - leftIntegral (F p) (Y p)
  rw [hSplit,add_sub_cancel_left]

end
end ExtremalKerr.Radial
