import ExtremalKerr.KerrInitialExtension
import ExtremalKerr.KerrGalerkinWeakSolution

/-! The compact-slab weak solution for arbitrary localized smooth
geometric data on the closed Kerr initial slice. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section

open MeasureTheory Set StationarySymmetricSystem InnerProductSpace
open scoped ContDiff RealInnerProductSpace

/-- A weak Kerr first-order solution on a finite slab with locally
smooth, radially localized displacement and normal datum.
The ambient representatives agree with both original data at every
point of the initial exterior, including its boundary. -/
theorem exists_kerrGalerkin_weakSolution_of_sliceData {M R₀ : ℝ} (hM : 0 < M)
    {K : Set WaveCoordinates} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T)
    (f g : kerrInitialSlice M → ℝ) (hf : SmoothOnKerrInitialSlice f)
    (hg : SmoothOnKerrInitialSlice g)
    (hRf : ∀ x : kerrInitialSlice M, R₀ < x.val 0 → f x = 0)
    (hRg : ∀ x : kerrInitialSlice M, R₀ < x.val 0 → g x = 0) :
    ∃ (F G : Smooth Ambient) (w : GalerkinSlabL2 (Fin 6) volume K T),
      (∀ x : kerrInitialSlice M, F.val (waveEvent 0 x) = f x ∧ G.val (waveEvent 0 x) = g x) ∧
      let c := kerrCoordinateSystem M hM
      let u₀ := coordinateState (kerrInitialState M hM F G) 0
      ∀ (v : WaveCoordinates → Fin 6 → ℝ), (∀ i, ContDiff ℝ ∞ (fun x => v x i)) →
        (∀ x ∉ K, v x = 0) → ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
          (∫ z, ⟪w z,c.slabTest v η z⟫_ℝ ∂galerkinSlabMeasure volume K T) =
            -(η 0*(∫ x, matrixPair (c.mass x) (v x) (u₀ x))) := by
  obtain ⟨F,G,K₀,hK₀,hF,hG,hdata⟩ := exists_kerrInitial_pair_extension f g hf hg hRf hRg
  obtain ⟨w,hw⟩ := exists_kerrGalerkin_weakSolution hM hK hT F G hK₀ hF hG
  exact ⟨F,G,w,hdata,hw⟩

end
end ExtremalKerr.Chart.Energy.Frame

namespace ExtremalKerr
noncomputable section
open Chart Chart.Energy.Frame

/-- Radial localization of the real and imaginary data on the
geometric slice gives the localization predicate of the scalar estimates. -/
theorem Localized.of_geometric_slice {M R₀ : ℝ} {f₁ f₂ g₁ g₂ : Smooth Ambient}
    (h : ∀ x : kerrInitialSlice M, R₀ < x.val 0 →
      f₁.val (waveEvent 0 x) = 0 ∧ f₂.val (waveEvent 0 x) = 0 ∧
      g₁.val (waveEvent 0 x) = 0 ∧ g₂.val (waveEvent 0 x) = 0) :
    Localized M R₀ (fun r θ => Smooth.field f₁ f₂ 0 r θ)
      (fun r θ => Smooth.field g₁ g₂ 0 r θ) := by
  intro r hr hR θ _
  have hz (a : ℝ) :
      lift (Smooth.field f₁ f₂) 0 r θ a = 0 ∧ lift (Smooth.field g₁ g₂) 0 r θ a = 0 := by
    let x : kerrInitialSlice M :=
      ⟨waveSpatial (embed (0,r,θ,a)),waveSpatial_embed_mem_kerrInitialSlice hr.le θ a⟩
    obtain ⟨hf₁,hf₂,hg₁,hg₂⟩ := h x hR
    rw [Smooth.values,Smooth.values]
    change combine (f₁.val (waveEvent 0 x)) (f₂.val (waveEvent 0 x)) = 0 ∧
      combine (g₁.val (waveEvent 0 x)) (g₂.val (waveEvent 0 x)) = 0
    simp [hf₁,hf₂,hg₁,hg₂,combine]
  constructor
  · ext1 a
    induction a using QuotientAddGroup.induction_on with
    | _ a => exact (hz a).1
  · ext1 a
    induction a using QuotientAddGroup.induction_on with
    | _ a => exact (hz a).2

end
end ExtremalKerr
