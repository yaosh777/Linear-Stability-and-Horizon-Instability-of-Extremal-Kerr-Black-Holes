import ExtremalKerr.KerrRealSpatialInversion
import ExtremalKerr.KerrClosedAngularLimit

/-! Identification of the tested inverse transform with the exterior angular limit. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace Real
attribute [local instance] positivePeriod

/-- Real Fourier inversion of the switched field paired with spatial tests. -/
abbrev CauchyEstimates.RealProfileInversion
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E)
    (U : ℤ → ℝ → ℝ → AngularCoefficients) : Prop :=
      ∀ {ψ : ℝ → AngularCoefficients}, Continuous ψ → HasCompactSupport ψ →
        let g := fun m ω y => (Real.exp (-y/2):ℂ)*⟪ψ y,U m ω y⟫_ℂ
        let Z := fun m ω => ∫ y, g m ω y
        (∀ m ω, Integrable (g m ω)) ∧
        (∀ m, Integrable (Z m)) ∧ Summable (fun m => ∫ ω, ‖Z m ω‖) ∧
        ∀ (m : ℤ) (d : ℝ),
          kerrSpatialCauchySignal M h.cont timeCutoff m ψ d =
            ((2*π:ℝ):ℂ)⁻¹ * ∫ ω, oscillate d (ExtremalKerr.line 0 ω)*Z m ω

set_option maxHeartbeats 1150000 in
/-- One choice of the full real-frequency Green profile works simultaneously
for every compactly supported spatial test. It satisfies both the fixed-distance
frequency estimate and the estimate uniform up to the radial ends. -/
theorem CauchyEstimates.spatialCauchySignal_real_profile_inversion_continuous
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) :
    ∃ (B D : ℝ) (U : ℤ → ℝ → ℝ → AngularCoefficients), 0 ≤ B ∧ 0 ≤ D ∧
      (∀ m ω y, SphericalDomain m (U m ω y)) ∧
      (∀ (m : ℤ) (ω y : ℝ) {δ : ℝ}, 0 < δ → δ ≤ Real.exp y →
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤
          (1+M/δ)*(Real.sqrt |ω|)⁻¹*(realFrequencyLog M m ω)^2*
            (B/((1+|ω|)^2*(1+|(m:ℝ)|)^2))) ∧
      (∀ (m : ℤ) (ω y : ℝ),
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤
          D*realClosedFrequencyWeight M m ω) ∧
      (∀ (m : ℤ) (ω y : ℝ), Tendsto (fun n =>
        (kerrRadialFactor M (m:ℝ) (ω:ℂ) y)⁻¹ • kerrRealPolarCutoffProfile hM m n
          (logarithmicFrequencySource M 2 (h.components.continuous 0) m) y ω) atTop
        (𝓝 (exteriorPolarProfile M m (ω:ℂ) y (U m ω y)))) ∧
      (∀ (m : ℤ) (ω : ℝ), Continuous (fun y => exteriorPolarProfile M m (ω:ℂ) y (U m ω y))) ∧
      h.RealProfileInversion U := by
  classical
  obtain ⟨B,hB,hMode⟩ := h.cumulativeFrequencyResponse_real_exterior_decay_continuous hM hF 2
  obtain ⟨D,hD,hCutoff⟩ := h.cumulativeFrequencyResponse_real_closed_cutoff_decay hM hF
  choose n₀ hn V hCont hV using fun (m : ℤ) (ω : ℝ) (hω : ω ≠ 0)
    (hκ : realKappa M (m:ℝ) ω ≠ 0) => hMode m hω hκ
  let U : ℤ → ℝ → ℝ → AngularCoefficients := fun m ω =>
    if hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 then V m ω hc.1 hc.2 else 0
  refine ⟨B,D,U,hB,hD,?_,?_,?_,?_,?_,?_⟩
  · intro m ω y
    by_cases hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
    · simpa only [U,dite_eq_left hc] using (hV m ω hc.1 hc.2 y).1
    · simp only [U,dite_eq_right hc,Pi.zero_apply,SphericalDomain]
      rw [show (fun n => (sphericalValue m n:ℂ)*(0:AngularCoefficients) n) =
          ⇑(0:AngularCoefficients) by
        funext n
        rw [lp.coeFn_zero,Pi.zero_apply,mul_zero]]
      exact lp.memℓp (0:AngularCoefficients)
  · intro m ω y δ hδ hδy
    by_cases hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
    · simpa only [U,dite_eq_left hc] using (hV m ω hc.1 hc.2 y).2.2.2 hδ hδy
    · simp [U,hc,exteriorPolarProfile,sphericalPolarSeries]
      positivity
  · intro m ω y
    by_cases hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
    · have hP := (hV m ω hc.1 hc.2 y).2.2.1
      have hLim := le_of_tendsto (hP.norm.const_mul (M+Real.exp y))
        (Eventually.of_forall fun k =>
          hCutoff m (n₀ m ω hc.1 hc.2+k) hc.1 hc.2 (hn m ω hc.1 hc.2 k) y)
      simpa only [U,dite_eq_left hc] using hLim
    · simpa [U,hc,exteriorPolarProfile,sphericalPolarSeries] using
        mul_nonneg hD (realClosedFrequencyWeight_nonneg hM m ω)
  · intro m ω y
    by_cases hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
    · have hP := (hV m ω hc.1 hc.2 y).2.2.1
      simp only [U,dite_eq_left hc]
      apply (tendsto_add_atTop_iff_nat (n₀ m ω hc.1 hc.2)).1
      refine hP.congr fun k => ?_
      have he : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
          8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀ m ω hc.1 hc.2+k) :=
        ⟨hc.1,hc.2,hn m ω hc.1 hc.2 k⟩
      simp only [Nat.add_comm k (n₀ m ω hc.1 hc.2),kerrRealPolarCutoffProfile,
        dite_eq_left he,exteriorPolarProfile]
    · have hZ (n : ℕ) : ¬ (ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
          8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) :=
        fun hGood => hc ⟨hGood.1,hGood.2.1⟩
      simpa only [U,dite_eq_right hc,exteriorPolarProfile,sphericalPolarSeries,
        lp.coeFn_zero,Pi.zero_apply,zero_smul,tsum_zero,smul_zero] using
        (tendsto_const_nhds.congr (fun n => by simp only [kerrRealPolarCutoffProfile,
          dite_eq_right (hZ n),smul_zero]) :
          Tendsto (fun n => (kerrRadialFactor M (m:ℝ) (ω:ℂ) y)⁻¹ •
            kerrRealPolarCutoffProfile hM m n
              (logarithmicFrequencySource M 2 (h.components.continuous 0) m) y ω) atTop
            (𝓝 (0 : C(PolarInterval,ℂ))))
  · intro m ω
    by_cases hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
    · simpa only [U,dite_eq_left hc] using hCont m ω hc.1 hc.2
    · simpa [U,hc,exteriorPolarProfile,sphericalPolarSeries] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : C(PolarInterval,ℂ))))
  · intro ψ hψ hψc
    obtain ⟨Z,hZ,hZi,hZs,hInv⟩ := h.spatialCauchySignal_real_inversion hM hF hψ hψc
    let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
    let g := fun m ω y => (Real.exp (-y/2):ℂ)*⟪ψ y,U m ω y⟫_ℂ
    have hg (m : ℤ) (ω : ℝ) :
        Integrable (g m ω) ∧ Z m ω = ∫ y, g m ω y := by
      by_cases hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
      · have hp := h.realCutoffSpatialPairing_tendsto_of_response hM hF m hc.1 hc.2 hψ hψc
          (hn m ω hc.1 hc.2) (fun y => (hV m ω hc.1 hc.2 y).2.1)
        have hi : Integrable (g m ω) := by simpa only [g,U,dite_eq_left hc] using hp.1
        refine ⟨hi,tendsto_nhds_unique (hZ m ω) ?_⟩
        simpa only [g,U,dite_eq_left hc] using hp.2
      · have hg0 : g m ω = 0 := by
          funext y
          simp [g,U,hc]
        have h0 : Tendsto (fun n => kerrRealCutoffSpatialPairing hM m n (L m) ψ ω) atTop (𝓝 0) := by
          apply tendsto_const_nhds.congr
          intro n
          have hn' : ¬(ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
              8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) := fun j => hc ⟨j.1,j.2.1⟩
          simp only [kerrRealCutoffSpatialPairing,dite_eq_right hn']
        rw [hg0]
        change Integrable (fun _ : ℝ => (0:ℂ)) ∧ Z m ω = ∫ _ : ℝ, (0:ℂ)
        rw [integral_zero]
        exact ⟨integrable_zero _ _ _,tendsto_nhds_unique (hZ m ω) h0⟩
    have he : Z = fun m ω => ∫ y, g m ω y := funext fun m => funext fun ω => (hg m ω).2
    rw [he] at hZi hZs hInv
    exact ⟨fun m ω => (hg m ω).1,hZi,hZs,hInv⟩

/-- Real profile inversion together with the finite-contour approximation. -/
theorem CauchyEstimates.spatialCauchySignal_real_profile_inversion_both_ends_with_cutoff
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) :
    ∃ (B D : ℝ) (U : ℤ → ℝ → ℝ → AngularCoefficients), 0 ≤ B ∧ 0 ≤ D ∧
      (∀ m ω y, SphericalDomain m (U m ω y)) ∧
      (∀ (m : ℤ) (ω y : ℝ) {δ : ℝ}, 0 < δ → δ ≤ Real.exp y →
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤
          (1+M/δ)*(Real.sqrt |ω|)⁻¹*(realFrequencyLog M m ω)^2*
            (B/((1+|ω|)^2*(1+|(m:ℝ)|)^2))) ∧
      (∀ (m : ℤ) (ω y : ℝ),
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤
          D*realClosedFrequencyWeight M m ω) ∧
      (∀ (m : ℤ) (ω y : ℝ), Tendsto (fun n =>
        (kerrRadialFactor M (m:ℝ) (ω:ℂ) y)⁻¹ • kerrRealPolarCutoffProfile hM m n
          (logarithmicFrequencySource M 2 (h.components.continuous 0) m) y ω) atTop
        (𝓝 (exteriorPolarProfile M m (ω:ℂ) y (U m ω y)))) ∧
      h.RealProfileInversion U := by
  obtain ⟨B,D,U,hB,hD,hDom,hExt,hClosed,hCut,_,hInv⟩ :=
    h.spatialCauchySignal_real_profile_inversion_continuous hM hF
  exact ⟨B,D,U,hB,hD,hDom,hExt,hClosed,hCut,hInv⟩

/-- The tested inverse transform with both qualitative frequency bounds. -/
theorem CauchyEstimates.spatialCauchySignal_real_profile_inversion_both_ends
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) :
    ∃ (B D : ℝ) (U : ℤ → ℝ → ℝ → AngularCoefficients), 0 ≤ B ∧ 0 ≤ D ∧
      (∀ m ω y, SphericalDomain m (U m ω y)) ∧
      (∀ (m : ℤ) (ω y : ℝ) {δ : ℝ}, 0 < δ → δ ≤ Real.exp y →
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤
          (1+M/δ)*(Real.sqrt |ω|)⁻¹*(realFrequencyLog M m ω)^2*
            (B/((1+|ω|)^2*(1+|(m:ℝ)|)^2))) ∧
      (∀ (m : ℤ) (ω y : ℝ),
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤
          D*realClosedFrequencyWeight M m ω) ∧
      h.RealProfileInversion U := by
  obtain ⟨B,D,U,hB,hD,hDom,hExterior,hClosed,_,hInv⟩ :=
    h.spatialCauchySignal_real_profile_inversion_both_ends_with_cutoff hM hF
  exact ⟨B,D,U,hB,hD,hDom,hExterior,hClosed,hInv⟩

/-- The fixed-distance version of the real profile inversion. -/
theorem CauchyEstimates.spatialCauchySignal_real_profile_inversion
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) :
    ∃ (B : ℝ) (U : ℤ → ℝ → ℝ → AngularCoefficients), 0 ≤ B ∧
      (∀ m ω y, SphericalDomain m (U m ω y)) ∧
      (∀ (m : ℤ) (ω y : ℝ) {δ : ℝ}, 0 < δ → δ ≤ Real.exp y →
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤
          (1+M/δ)*(Real.sqrt |ω|)⁻¹*(realFrequencyLog M m ω)^2*
            (B/((1+|ω|)^2*(1+|(m:ℝ)|)^2))) ∧
      ∀ {ψ : ℝ → AngularCoefficients}, Continuous ψ → HasCompactSupport ψ →
        let g := fun m ω y => (Real.exp (-y/2):ℂ)*⟪ψ y,U m ω y⟫_ℂ
        let Z := fun m ω => ∫ y, g m ω y
        (∀ m ω, Integrable (g m ω)) ∧
        (∀ m, Integrable (Z m)) ∧ Summable (fun m => ∫ ω, ‖Z m ω‖) ∧
        ∀ (m : ℤ) (d : ℝ),
          kerrSpatialCauchySignal M h.cont timeCutoff m ψ d =
            ((2*π:ℝ):ℂ)⁻¹ * ∫ ω, oscillate d (ExtremalKerr.line 0 ω)*Z m ω := by
  obtain ⟨B,_,U,hB,_,hDom,hBound,_,hTest⟩ :=
    h.spatialCauchySignal_real_profile_inversion_both_ends hM hF
  exact ⟨B,U,hB,hDom,hBound,hTest⟩

end
end ExtremalKerr

