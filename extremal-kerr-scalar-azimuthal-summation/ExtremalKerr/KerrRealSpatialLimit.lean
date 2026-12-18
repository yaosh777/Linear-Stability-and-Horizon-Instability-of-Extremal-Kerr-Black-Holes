import ExtremalKerr.KerrNearRealEdges
import Mathlib.Analysis.Normed.Group.Tannery

/-! Absolute convergence of the real-frequency spatial pairings. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace
attribute [local instance] positivePeriod

/-- The real tested cutoff profile with zero values at the two critical
frequencies and at points where the cutoff is inadmissible. -/
def kerrRealCutoffSpatialPairing {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ)
    (L : ℂ → ℝ → AngularCoefficients) (ψ : ℝ → AngularCoefficients) (ω : ℝ) : ℂ := by
  classical
  exact if h : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
      8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n then
    kerrRealSpatialPairing hM m n L ψ h.1 h.2.1 h.2.2 else 0

private theorem CauchyEstimates.realCutoffSpatialPairing_measurable
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    AEStronglyMeasurable (kerrRealCutoffSpatialPairing hM m n
      (logarithmicFrequencySource M b (h.components.continuous 0) m) ψ) volume := by
  classical
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let S : Set ℝ := {ω | ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
    8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n}
  let V := kerrRealCutoffSpatialPairing hM m n L ψ
  let E := kerrExtendedSpatialPairing hM m n L ψ
  let e := Complex.ofReal
  have hK : Continuous (realKappa M (m:ℝ)) := by unfold realKappa; fun_prop
  have hV : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hSize : Continuous (fun ω : ℝ => 8*‖kerrModePotential M m (ω:ℂ)‖) :=
    (hV.continuous.comp continuous_ofReal).norm.const_mul _
  have hS : IsOpen S := (isOpen_ne (x := (0:ℝ))).inter
    ((isOpen_ne_fun hK continuous_const).inter (isOpen_lt hSize continuous_const))
  have hE : ContinuousOn E (e '' S) := by
    apply h.extendedSpatialPairing_continuousOn hM m n _ hψ hψc
    rintro _ ⟨ω,hω,rfl⟩
    exact ⟨by simp [e],hω.2.2,fun _ => by
      change ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
      exact ⟨hω.1,hω.2.1⟩⟩
  have hC : ContinuousOn V S := by
    apply (hE.comp continuous_ofReal.continuousOn (fun ω hω => mem_image_of_mem e hω)).congr
    intro ω hω
    have ho : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
        8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n := hω
    change kerrRealCutoffSpatialPairing hM m n L ψ ω = kerrExtendedSpatialPairing hM m n L ψ (ω:ℂ)
    rw [kerrRealCutoffSpatialPairing,dite_eq_left ho]
    exact (h.extendedSpatialPairing_eq_real hM m n ho.1 ho.2.1 ho.2.2 hψ hψc).symm
  have hInd : S.indicator V = V := by
    funext ω
    by_cases hw : ω ∈ S
    · exact indicator_of_mem hw _
    · rw [indicator_of_notMem hw]
      change 0 = kerrRealCutoffSpatialPairing hM m n L ψ ω
      have ho : ¬(ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
        8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) := hw
      rw [kerrRealCutoffSpatialPairing,dite_eq_right ho]
  change AEStronglyMeasurable V volume
  rw [← hInd]
  exact (aestronglyMeasurable_indicator_iff hS.measurableSet).mpr
    (hC.aestronglyMeasurable hS.measurableSet)

set_option maxHeartbeats 850000 in
/-- Pairing the full real Green response against a compact spatial test
commutes with passing to the limit of the angular cutoffs. -/
theorem CauchyEstimates.realCutoffSpatialPairing_tendsto_of_response
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (m : ℤ) {ω : ℝ} (hω : ω ≠ 0)
    (hκ : realKappa M (m:ℝ) ω ≠ 0)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {n₀ : ℕ} (hn : ∀ k, 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k))
    {U : ℝ → AngularCoefficients}
    (hU : ∀ y, Tendsto (fun k => kerrRealCumulativeResponse hM m (n₀+k) ω hω hκ (hn k)
      (logarithmicFrequencySource M 2 (h.components.continuous 0) m (ω:ℂ)) y) atTop (𝓝 (U y))) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    let g := fun y => (Real.exp (-y/2):ℂ)*⟪ψ y,U y⟫_ℂ
    Integrable g ∧ Tendsto (fun n => kerrRealCutoffSpatialPairing hM m n L ψ ω) atTop
      (𝓝 (∫ y, g y)) := by
  classical
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let G := fun k => kerrRealCumulativeResponse hM m (n₀+k) ω hω hκ (hn k) (L (ω:ℂ))
  let f := fun k y => (Real.exp (-y/2):ℂ)*⟪ψ y,G k y⟫_ℂ
  let g := fun y => (Real.exp (-y/2):ℂ)*⟪ψ y,U y⟫_ℂ
  let Q := fun y : ℝ => Real.exp (-y/2)*‖ψ y‖
  obtain ⟨B,_,hB⟩ := h.realFrequencyResponse_norm_decay hM hF 0
  let D := B*(realFrequencyLog M m ω)^2
  have hQi : Integrable Q := by
    have he : Continuous (fun y : ℝ => Real.exp (-y/2)) := by fun_prop
    exact (he.mul hψ.norm).integrable_of_hasCompactSupport
      ((hasCompactSupport_norm_iff.mpr hψc).mul_left)
  have hmm (k : ℕ) : AEStronglyMeasurable (f k) volume := by
    have hw := h.realFrequencyResponse_radius_measurable hM m (n₀+k) hω hκ (hn k)
    have he : AEStronglyMeasurable (fun y : ℝ => (Real.exp (-y/2):ℂ)) volume :=
      (by fun_prop : Continuous (fun y : ℝ => (Real.exp (-y/2):ℂ))).aestronglyMeasurable
    exact he.mul (hψ.aestronglyMeasurable.inner hw)
  have hBound (k : ℕ) (y : ℝ) : ‖f k y‖ ≤ D*Q y := by
    have hg : ‖G k y‖ ≤ D := by
      simpa only [G,D,pow_zero,one_mul,div_one] using hB m (n₀+k) hω hκ (hn k) y
    change ‖(Real.exp (-y/2):ℂ)*⟪ψ y,G k y⟫_ℂ‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-y/2)*(‖ψ y‖*D) := mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
        (Real.exp_pos _).le
      _ = _ := by dsimp only [Q]; ring
  have ht (y : ℝ) : Tendsto (fun k => f k y) atTop (𝓝 (g y)) := by
    have hGy : Tendsto (fun k => G k y) atTop (𝓝 (U y)) := hU y
    exact (((innerSL ℂ (ψ y)).continuous.tendsto _).comp hGy).const_mul (Real.exp (-y/2):ℂ)
  have hI := tendsto_integral_filter_of_dominated_convergence (fun y => D*Q y)
    (Eventually.of_forall hmm) (Eventually.of_forall fun k => Eventually.of_forall (hBound k))
    (hQi.const_mul D) (Eventually.of_forall ht)
  refine ⟨?_,(tendsto_add_atTop_iff_nat n₀).1 (hI.congr fun k => ?_)⟩
  · apply (hQi.const_mul D).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hmm (Eventually.of_forall ht))
    exact Eventually.of_forall fun y => le_of_tendsto' (ht y).norm (fun k => hBound k y)
  · have he : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
        8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k) := ⟨hω,hκ,hn k⟩
    simp only [Nat.add_comm k n₀,kerrRealCutoffSpatialPairing,dite_eq_left he,f,G,L,kerrRealSpatialPairing]

private theorem CauchyEstimates.realCutoffSpatialPairing_tendsto
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (m : ℤ) (ω : ℝ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    ∃ z : ℂ, Tendsto (fun n => kerrRealCutoffSpatialPairing hM m n L ψ ω) atTop (𝓝 z) := by
  classical
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  by_cases hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
  · obtain ⟨C,_,hAngular⟩ := h.cumulativeFrequencyResponse_real_exterior_decay hM hF 0
    obtain ⟨n₀,hn,U,hU⟩ := hAngular m hc.1 hc.2
    exact ⟨_,(h.realCutoffSpatialPairing_tendsto_of_response hM hF m hc.1 hc.2 hψ hψc hn
      (fun y => (hU y).2.1)).2⟩
  · refine ⟨0,tendsto_const_nhds.congr fun n => ?_⟩
    have hb : ¬(ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
        8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) := fun ho => hc ⟨ho.1,ho.2.1⟩
    rw [kerrRealCutoffSpatialPairing,dite_eq_right hb]

private theorem spatialPairing_thresholdWeight_bound {M u C : ℝ} (hC : 0 ≤ C)
    (m : ℤ) (hu : u ≠ 0) :
    C*(realFrequencyLog M m u)^2/((1+|u|)^3*(1+|(m:ℝ)|)^3) ≤
      C*realExteriorFrequencyWeight M m u := by
  let a := 1+|u|
  let b := 1+|(m:ℝ)|
  let s := Real.sqrt |u|
  let T := C*(realFrequencyLog M m u)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have hs : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr hu)
  have hS : s ≤ a := by
    dsimp only [a,s]
    nlinarith [Real.sq_sqrt (abs_nonneg u),sq_nonneg (Real.sqrt |u| - 1/2)]
  have hi : (a*b)⁻¹ ≤ s⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hs
      (hS.trans (le_mul_of_one_le_right ha.le hb))
  have hT : 0 ≤ T := mul_nonneg hC (sq_nonneg _)
  change T/(a^3*b^3) ≤ C*(s⁻¹*(realFrequencyLog M m u)^2/(a^2*b^2))
  calc
    _ = (a*b)⁻¹*(T/(a^2*b^2)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring_nf
    _ ≤ s⁻¹*(T/(a^2*b^2)) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by dsimp only [T]; simp only [div_eq_mul_inv]; ring_nf

set_option maxHeartbeats 950000 in
/-- The real tested response is the all-angular limit of the tested finite
Green profiles. The limits and approximation errors are absolutely
integrable in frequency and summable over all azimuthal modes. -/
theorem CauchyEstimates.realSpatialPairing_L1_summable
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
    let W := fun (m : ℤ) (n : ℕ) => kerrRealCutoffSpatialPairing hM m n (L m) ψ
    ∃ Z : ℤ → ℝ → ℂ,
      (∀ m ω, Tendsto (fun n => W m n ω) atTop (𝓝 (Z m ω))) ∧
      (∀ m, Integrable (Z m)) ∧ Summable (fun m => ∫ ω, ‖Z m ω‖) ∧
      (∀ n m, Integrable (W m n)) ∧ (∀ n, Summable (fun m => ∫ ω, ‖W m n ω-Z m ω‖)) ∧
      Tendsto (fun n => ∑' m, ∫ ω, ‖W m n ω-Z m ω‖) atTop (𝓝 0) := by
  classical
  let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let W := fun (m : ℤ) (n : ℕ) => kerrRealCutoffSpatialPairing hM m n (L m) ψ
  choose Z hZ using fun (m : ℤ) (ω : ℝ) => h.realCutoffSpatialPairing_tendsto hM hF m ω hψ hψc
  obtain ⟨C,hC,hBound⟩ := h.realSpatialPairing_decay hM hF 3 hψ hψc
  obtain ⟨hInt,hMass⟩ := realExteriorFrequencyWeight_integrable_summable hM
  let ρ := fun m ω => C*realExteriorFrequencyWeight M m ω
  have hρ (m : ℤ) : Integrable (ρ m) := (hInt m).const_mul C
  have hρ₀ (m : ℤ) (ω : ℝ) : 0 ≤ ρ m ω := by dsimp [ρ,realExteriorFrequencyWeight]; positivity
  have hMeas (m : ℤ) (n : ℕ) : AEStronglyMeasurable (W m n) volume :=
    h.realCutoffSpatialPairing_measurable hM m n hψ hψc
  have hWB (m : ℤ) (n : ℕ) (ω : ℝ) : ‖W m n ω‖ ≤ ρ m ω := by
    by_cases ho : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
      8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n
    · have hb := hBound m n ho.1 ho.2.1 ho.2.2
      have hw : ‖W m n ω‖ ≤ C*(realFrequencyLog M m ω)^2/((1+|ω|)^3*(1+|(m:ℝ)|)^3) := by
        simpa only [W,kerrRealCutoffSpatialPairing,dite_eq_left ho] using hb
      exact hw.trans (spatialPairing_thresholdWeight_bound hC m ho.1)
    · simp only [W,kerrRealCutoffSpatialPairing,dite_eq_right ho,norm_zero]
      exact hρ₀ m ω
  have hZB (m : ℤ) (ω : ℝ) : ‖Z m ω‖ ≤ ρ m ω :=
    le_of_tendsto (hZ m ω).norm (Eventually.of_forall fun n => hWB m n ω)
  have hZi (m : ℤ) : Integrable (Z m) :=
    (hρ m).mono' (aestronglyMeasurable_of_tendsto_ae atTop (hMeas m) (Eventually.of_forall (hZ m)))
      (Eventually.of_forall (hZB m))
  have hWi (m : ℤ) (n : ℕ) : Integrable (W m n) :=
    (hρ m).mono' (hMeas m n) (Eventually.of_forall (hWB m n))
  have hρmass (D : ℝ) : Summable (fun m => D*(∫ ω, ρ m ω)) := by
    simp only [ρ,integral_const_mul]
    exact (hMass.mul_left C).mul_left D
  have hZnorm (m : ℤ) : (∫ ω, ‖Z m ω‖) ≤ 1*(∫ ω, ρ m ω) := by
    rw [one_mul]
    exact integral_mono (hZi m).norm (hρ m) (hZB m)
  let e := fun n m => ∫ ω, ‖W m n ω-Z m ω‖
  have hErr₀ (n : ℕ) (m : ℤ) : 0 ≤ e n m := integral_nonneg fun _ => norm_nonneg _
  have hErrBound (n : ℕ) (m : ℤ) (ω : ℝ) : ‖W m n ω-Z m ω‖ ≤ 2*ρ m ω := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hWB m n ω) (hZB m ω))
  have hErr (n : ℕ) (m : ℤ) : e n m ≤ 2*(∫ ω, ρ m ω) := by
    rw [← integral_const_mul]
    exact integral_mono ((hWi m n).sub (hZi m)).norm ((hρ m).const_mul 2) (hErrBound n m)
  have hT (m : ℤ) : Tendsto (fun n => e n m) atTop (𝓝 0) := by
    have hE := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
      (F := fun (n : ℕ) (ω : ℝ) => ‖W m n ω-Z m ω‖) (f := fun _ : ℝ => (0:ℝ)) (fun ω => 2*ρ m ω)
      (Eventually.of_forall fun n => (((hWi m n).sub (hZi m)).norm.aestronglyMeasurable))
      (Eventually.of_forall fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hErrBound n m ω)
      ((hρ m).const_mul 2)
      (Eventually.of_forall fun ω => by
        have hh : Tendsto (fun n => W m n ω) atTop (𝓝 (Z m ω)) := hZ m ω
        have hg : Tendsto (fun _ : ℕ => Z m ω) atTop (𝓝 (Z m ω)) := tendsto_const_nhds
        simpa only [sub_self,norm_zero] using (hh.sub hg).norm)
    simpa only [e,integral_zero] using hE
  refine ⟨Z,hZ,hZi,Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    hZnorm (hρmass 1),fun n m => hWi m n,fun n => Summable.of_nonneg_of_le (hErr₀ n) (hErr n) (hρmass 2),?_⟩
  have hSum := tendsto_tsum_of_dominated_convergence (f := e) (g := fun _ : ℤ => (0:ℝ))
    (hρmass 2) hT (Eventually.of_forall fun n m => by
      rw [Real.norm_of_nonneg (hErr₀ n m)]
      exact hErr n m)
  simpa only [e,tsum_zero] using hSum

end
end ExtremalKerr

