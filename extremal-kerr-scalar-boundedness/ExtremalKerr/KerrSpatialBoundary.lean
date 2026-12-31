import ExtremalKerr.KerrSpatialPairing
import ExtremalKerr.KerrCumulativeBoundary
import ExtremalKerr.Contour
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.ExtendFrom

/-! Spatially tested Green responses at ordinary points of the real axis. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Metric Set AngularSpectral Radial.Entire Chart
open scoped BigOperators Topology InnerProductSpace
attribute [local instance] positivePeriod

/-- The real Green response paired with the same spatial profile as the
upper-half-plane formula. -/
def kerrRealSpatialPairing {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ)
    (J : ℂ → ℝ → AngularCoefficients) (ψ : ℝ → AngularCoefficients)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hAd : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) : ℂ :=
  ∫ y, (Real.exp (-y/2):ℂ)*
    ⟪ψ y,kerrRealCumulativeResponse hM m n ω hω hκ hAd (J (ω:ℂ)) y⟫_ℂ

/-- The extension from the upper half-plane. Its boundary formula below
applies at ordinary real frequencies with an admissible angular cutoff. -/
def kerrExtendedSpatialPairing {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ)
    (J : ℂ → ℝ → AngularCoefficients) (ψ : ℝ → AngularCoefficients) : ℂ → ℂ :=
  extendFrom upper (kerrCumulativeSpatialPairing hM m n J ψ)

private theorem CauchyEstimates.cumulativeFrequencyResponse_radius_measurable
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    (ζ : ℂ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    AEStronglyMeasurable (kerrCumulativeResponse hM m n ζ (L ζ)) volume := by
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  change AEStronglyMeasurable (kerrCumulativeResponse hM m n ζ (L ζ)) volume
  by_cases hz : 0 < ζ.im ∧ 8*‖kerrModePotential M m ζ‖ < midpointMargin m n
  · obtain ⟨Y,_,_,hY,_,hI⟩ := h.logarithmicFrequencySource_bounds hM m (isCompact_singleton (x := ζ))
    let e := fun y : ℝ => (ζ,y)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hc : Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e) :=
      (logarithmicFrequencySource_continuous M b (h.components.continuous 0) m).comp he
    exact kerrCumulativeResponse_aestronglyMeasurable_radius hM m n hz.1 hz.2 hc
      (hI ζ (mem_singleton ζ)) (hY ζ (mem_singleton ζ))
  · have he : kerrCumulativeResponse hM m n ζ (L ζ) = fun _ => 0 := by
      funext y
      unfold kerrCumulativeResponse
      exact dite_eq_right hz
    rw [he]
    exact aestronglyMeasurable_const


theorem CauchyEstimates.realFrequencyResponse_radius_measurable
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hAd : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    AEStronglyMeasurable (kerrRealCumulativeResponse hM m n ω hω hκ hAd (L (ω:ℂ))) volume := by
  have hC : (ω:ℂ) ∈ closure upper := by simp [upper,closure_setOfPred_lt_im]
  have hNe : NeBot (𝓝[upper] (ω:ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp hC
  exact aestronglyMeasurable_of_tendsto_ae (𝓝[upper] (ω:ℂ))
    (h.cumulativeFrequencyResponse_radius_measurable hM m n)
    (Eventually.of_forall (h.cumulativeFrequencyResponse_real_tendsto hM m n hω hκ hAd))

set_option maxHeartbeats 1100000 in
private theorem CauchyEstimates.cumulativeFrequencyResponse_local_exterior_envelope
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    (a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hAd : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ δ A : ℝ, 0 < δ ∧ 0 ≤ A ∧ ∀ ζ ∈ ball (ω:ℂ) δ, 0 < ζ.im →
      ∀ y ≥ a, ‖kerrCumulativeResponse hM m n ζ (L ζ) y‖ ≤ A*Real.exp (-y/2) := by
  classical
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let N : KerrClosedClusterNeighborhood hM m (ω:ℂ) 0 (midpointRadius m n) :=
    Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
      (kerrModeParameters_real_noncritical hω hκ) n hAd)
  have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hOpen : IsOpen {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m n} :=
    isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const
  obtain ⟨d,hd,hdSub⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hAd)
  let δ := min N.width (d/2)
  have hδ : 0 < δ := lt_min N.width_pos (half_pos hd)
  let K := closedUpperFrequencyDisk (ω:ℂ) δ
  have hK : IsCompact K := isCompact_closedUpperFrequencyDisk _ _
  have hKW : K ⊆ closedUpperFrequencyDisk (ω:ℂ) N.width :=
    fun ζ hz => ⟨closedBall_subset_closedBall (min_le_left _ _) hz.1,hz.2⟩
  have hGap (ζ : ℂ) (hζ : ζ ∈ K) : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n :=
    hdSub (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hd)) hζ.1)
  obtain ⟨Y,B,hB,hY,hWJ,hI⟩ := h.logarithmicFrequencySource_bounds hM m hK
  have hLc : Continuous (fun p : ℂ × ℝ => L p.1 p.2) :=
    logarithmicFrequencySource_continuous M b (h.components.continuous 0) m
  have hLocal (ν : ℂ) (hν : ν ∈ N.centers) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ K, ∀ y ≥ a,
        ‖kerrContourSource hM m ν (N.radius ν) ζ (L ζ) y‖ ≤ C*Real.exp (-y/2) := by
    obtain ⟨C,hC,hBd⟩ := kerrContourSource_exterior_graph_bound hM m a
      (N.radius_pos ν hν).le (J := L) hK
      (N.separated ν hν) (fun ζ hζ => N.unit ζ (hKW hζ) ν hν)
      (fun p hp => N.regular p.1 (hKW hp.1) ν hν p.2 (sphere_subset_closedBall hp.2))
      hLc.continuousOn hY hB hWJ
    exact ⟨C,hC,fun ζ hz y hy => by
      obtain ⟨_,hb⟩ := hBd ζ hz y hy
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans hb⟩
  let C := fun ν => if hv : ν ∈ N.centers then (hLocal ν hv).choose else 0
  have hC (ν : ℂ) (hν : ν ∈ N.centers) : 0 ≤ C ν := by
    rw [show C ν = (hLocal ν hν).choose from dite_eq_left hν]
    exact (hLocal ν hν).choose_spec.1
  let A := ∑ ν ∈ N.centers, C ν
  refine ⟨δ,A,hδ,Finset.sum_nonneg hC,?_⟩
  intro ζ hζ hi y hy
  have hzK : ζ ∈ K := ⟨ball_subset_closedBall hζ,show 0 ≤ ζ.im from hi.le⟩
  let e := fun x : ℝ => (ζ,x)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hLζ : Continuous (L ζ) := by
    change Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e)
    exact hLc.comp he
  have hEq : kerrCumulativeResponse hM m n ζ (L ζ) y = N.response ζ (L ζ) y :=
    kerrCumulativeResponse_eq_closedLocal hM m n N (ω := ζ) (J := L ζ) (Y := Y)
      (ball_subset_ball (min_le_left _ _) hζ) hi (hGap ζ hzK) hLζ (hI ζ hzK) (hY ζ hzK) y
  change ‖kerrCumulativeResponse hM m n ζ (L ζ) y‖ ≤ A*Real.exp (-y/2)
  rw [hEq]
  unfold KerrClosedClusterNeighborhood.response
  apply (norm_sum_le _ _).trans
  rw [show A*Real.exp (-y/2) = ∑ ν ∈ N.centers, C ν*Real.exp (-y/2) from Finset.sum_mul N.centers C _]
  apply Finset.sum_le_sum
  intro ν hν
  rw [show C ν = (hLocal ν hν).choose from dite_eq_left hν]
  exact (hLocal ν hν).choose_spec.2 ζ hzK y hy

set_option maxHeartbeats 800000 in
/-- At every ordinary real frequency the complex spatial pairing tends to
the real pairing of the same finite Green response. -/
theorem CauchyEstimates.cumulativeSpatialPairing_real_tendsto
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hAd : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    Tendsto (kerrCumulativeSpatialPairing hM m n L ψ) (𝓝[upper] (ω:ℂ))
      (𝓝 (kerrRealSpatialPairing hM m n L ψ hω hκ hAd)) := by
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  obtain ⟨a,ha⟩ := (hψc.isCompact.bddBelow : BddBelow (tsupport ψ))
  obtain ⟨δ,A,hδ,hA,hBd⟩ := h.cumulativeFrequencyResponse_local_exterior_envelope hM m n a hω hκ hAd
  let f := fun ζ y => (Real.exp (-y/2):ℂ)*⟪ψ y,kerrCumulativeResponse hM m n ζ (L ζ) y⟫_ℂ
  let g := fun y => (Real.exp (-y/2):ℂ)*
    ⟪ψ y,kerrRealCumulativeResponse hM m n ω hω hκ hAd (L (ω:ℂ)) y⟫_ℂ
  let ρ := fun y : ℝ => A*Real.exp (-y)*‖ψ y‖
  have hρ : Integrable ρ :=
    (((Real.continuous_exp.comp continuous_neg).const_mul A).mul hψ.norm).integrable_of_hasCompactSupport
      ((hasCompactSupport_norm_iff.mpr hψc).mul_left)
  have hMeas (ζ : ℂ) : AEStronglyMeasurable (f ζ) volume := by
    have he : AEStronglyMeasurable (fun y : ℝ => (Real.exp (-y/2):ℂ)) volume :=
      (by fun_prop : Continuous (fun y : ℝ => (Real.exp (-y/2):ℂ))).aestronglyMeasurable
    have hS : AEStronglyMeasurable (kerrCumulativeResponse hM m n ζ (L ζ)) volume :=
      h.cumulativeFrequencyResponse_radius_measurable hM m n ζ
    exact he.mul (hψ.aestronglyMeasurable.inner hS)
  have hDom : ∀ᶠ ζ : ℂ in 𝓝[upper] (ω:ℂ), ∀ᵐ y ∂volume, ‖f ζ y‖ ≤ ρ y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (ω:ℂ) hδ),
      self_mem_nhdsWithin (a := (ω:ℂ)) (s := upper)] with ζ hz hi
    refine Eventually.of_forall fun y => ?_
    change ‖(Real.exp (-y/2):ℂ)*⟪ψ y,kerrCumulativeResponse hM m n ζ (L ζ) y⟫_ℂ‖ ≤ ρ y
    by_cases hy : ψ y = 0
    · simp [hy,ρ]
    · have hya : a ≤ y := ha (subset_tsupport _ (show y ∈ Function.support ψ from hy))
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (-y/2)*(‖ψ y‖*‖kerrCumulativeResponse hM m n ζ (L ζ) y‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Real.exp_pos _).le
        _ ≤ Real.exp (-y/2)*(‖ψ y‖*(A*Real.exp (-y/2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBd ζ hz hi y hya) (norm_nonneg _))
            (Real.exp_pos _).le
        _ = ρ y := by
          dsimp only [ρ]
          rw [show Real.exp (-y) = Real.exp (-y/2)*Real.exp (-y/2) by
            rw [← Real.exp_add,show -y/2 + -y/2 = -y by ring]]
          ring
  have ht (y : ℝ) : Tendsto (f · y) (𝓝[upper] (ω:ℂ)) (𝓝 (g y)) := by
    have hT := h.cumulativeFrequencyResponse_real_tendsto hM m n hω hκ hAd y
    exact (((innerSL ℂ (ψ y)).continuous.tendsto _).comp hT).const_mul (Real.exp (-y/2):ℂ)
  exact tendsto_integral_filter_of_dominated_convergence ρ (Eventually.of_forall hMeas)
    hDom hρ (Eventually.of_forall ht)

private theorem CauchyEstimates.cumulativeSpatialPairing_tendsto_upper
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ζ : ℂ} (hi : 0 < ζ.im) (hAd : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    Tendsto (kerrCumulativeSpatialPairing hM m n L ψ) (𝓝[upper] ζ)
      (𝓝 (kerrCumulativeSpatialPairing hM m n L ψ ζ)) := by
  let Ω := {z : ℂ | 0 < z.im} ∩ {z : ℂ | 8*‖kerrModePotential M m z‖ < midpointMargin m n}
  have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const)
  have hζ : ζ ∈ Ω := ⟨hi,hAd⟩
  have hHol := h.cumulativeSpatialPairing_hol hM m n hΩ (fun z hz => hz) hψ hψc
  exact ((hHol.continuousOn ζ hζ).continuousAt (hΩ.mem_nhds hζ)).continuousWithinAt

theorem CauchyEstimates.extendedSpatialPairing_eq_upper
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ζ : ℂ} (hi : 0 < ζ.im) (hAd : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    kerrExtendedSpatialPairing hM m n L ψ ζ = kerrCumulativeSpatialPairing hM m n L ψ ζ :=
  extendFrom_eq (subset_closure (show ζ ∈ upper from hi))
    (h.cumulativeSpatialPairing_tendsto_upper hM m n hi hAd hψ hψc)

theorem CauchyEstimates.extendedSpatialPairing_eq_real
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hAd : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    kerrExtendedSpatialPairing hM m n L ψ (ω:ℂ) = kerrRealSpatialPairing hM m n L ψ hω hκ hAd := by
  have hωC : (ω:ℂ) ∈ closure upper := by simp [upper,closure_setOfPred_lt_im]
  exact extendFrom_eq hωC (h.cumulativeSpatialPairing_real_tendsto hM m n hω hκ hAd hψ hψc)

/-- The actual finite pairing is continuous jointly up to every ordinary
part of the real boundary on which the cutoff remains admissible. -/
theorem CauchyEstimates.extendedSpatialPairing_continuousOn
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {K : Set ℂ} (hK : ∀ ζ ∈ K, 0 ≤ ζ.im ∧
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n ∧
      (ζ.im = 0 → ζ.re ≠ 0 ∧ realKappa M (m:ℝ) ζ.re ≠ 0))
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ContinuousOn (kerrExtendedSpatialPairing hM m n
      (logarithmicFrequencySource M b (h.components.continuous 0) m) ψ) K := by
  unfold kerrExtendedSpatialPairing
  apply continuousOn_extendFrom
  · intro ζ hζ
    simpa only [upper,closure_setOfPred_lt_im,mem_ofPred_eq] using (hK ζ hζ).1
  · intro ζ hζ
    obtain ⟨hi,hAd,hReal⟩ := hK ζ hζ
    rcases eq_or_lt_of_le hi with he|hp
    · have hr := hReal he.symm
      have heq : (ζ.re:ℂ) = ζ := Complex.ext (by simp) (by simpa using he)
      have hAd' : 8*‖kerrModePotential M m (ζ.re:ℂ)‖ < midpointMargin m n := by rwa [heq]
      exact ⟨_,by
        simpa only [heq] using h.cumulativeSpatialPairing_real_tendsto hM m n hr.1 hr.2 hAd' hψ hψc⟩
    · exact ⟨_,h.cumulativeSpatialPairing_tendsto_upper hM m n hp hAd hψ hψc⟩


/-- Cauchy–Goursat on a rectangle with base on an ordinary real-frequency
interval. The lower horizontal integrand is the actual real Green pairing. -/
theorem CauchyEstimates.extendedSpatialPairing_real_rectangle
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {x₁ x₂ H : ℝ} (hH : 0 < H) (t : ℝ)
    (hOrd : ∀ ω ∈ uIcc x₁ x₂, ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0)
    (hAd : ∀ ζ ∈ Complex.reProdIm (uIcc x₁ x₂) (Icc 0 H),
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    let V := fun ζ => oscillate t ζ*kerrExtendedSpatialPairing hM m n L ψ ζ
    (∫ x in x₁..x₂, V (ExtremalKerr.line 0 x)) -
      (∫ x in x₁..x₂, oscillate t (ExtremalKerr.line H x)*
        kerrCumulativeSpatialPairing hM m n L ψ (ExtremalKerr.line H x)) +
      I*(∫ η in 0..H, V (ExtremalKerr.line η x₂)) -
      I*(∫ η in 0..H, V (ExtremalKerr.line η x₁)) = 0 := by
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let V := fun ζ => oscillate t ζ*kerrExtendedSpatialPairing hM m n L ψ ζ
  let K := Complex.reProdIm (uIcc x₁ x₂) (Icc 0 H)
  let U := Complex.reProdIm (Ioo (min x₁ x₂) (max x₁ x₂)) (Ioo 0 H)
  have hOU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hSub : U ⊆ K := fun _ hz =>
    let hz' := Complex.mem_reProdIm.mp hz
    Complex.mem_reProdIm.mpr ⟨Ioo_subset_Icc_self hz'.1,Ioo_subset_Icc_self hz'.2⟩
  have hU (ζ : ℂ) (hz : ζ ∈ U) : 0 < ζ.im ∧
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n :=
    ⟨(Complex.mem_reProdIm.mp hz).2.1,hAd ζ (hSub hz)⟩
  have hPhase : Differentiable ℂ (oscillate t) := by unfold oscillate; fun_prop
  have hc : ContinuousOn V K := hPhase.continuous.continuousOn.mul
    (h.extendedSpatialPairing_continuousOn hM m n (K := K) (fun ζ hz =>
      let hz' := Complex.mem_reProdIm.mp hz
      ⟨hz'.2.1,hAd ζ hz,fun _ => hOrd ζ.re hz'.1⟩) hψ hψc)
  have hd : DifferentiableOn ℂ V U := hPhase.differentiableOn.mul
    ((h.cumulativeSpatialPairing_hol hM m n hOU hU hψ hψc).congr
      (fun ζ hz => h.extendedSpatialPairing_eq_upper hM m n (hU ζ hz).1 (hU ζ hz).2 hψ hψc))
  have he := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn V
    (ExtremalKerr.line 0 x₁) (ExtremalKerr.line H x₂)
    (by simpa only [line_re,line_im,uIcc_of_le hH.le] using hc)
    (by simpa only [line_re,line_im,min_eq_left hH.le,max_eq_right hH.le] using hd)
  simp only [line_re,line_im,smul_eq_mul] at he
  have hTop : (∫ x in x₁..x₂, V (ExtremalKerr.line H x)) =
      ∫ x in x₁..x₂, oscillate t (ExtremalKerr.line H x)*
        kerrCumulativeSpatialPairing hM m n L ψ (ExtremalKerr.line H x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hζ : ExtremalKerr.line H x ∈ K := Complex.mem_reProdIm.mpr
      ⟨by simpa only [line_re] using hx,by simp [line_im,hH.le]⟩
    change oscillate t (ExtremalKerr.line H x)*kerrExtendedSpatialPairing hM m n L ψ
      (ExtremalKerr.line H x) = _
    rw [h.extendedSpatialPairing_eq_upper hM m n (by simpa only [line_im] using hH)
      (hAd _ hζ) hψ hψc]
  change (∫ x in x₁..x₂, V (ExtremalKerr.line 0 x)) -
    (∫ x in x₁..x₂, oscillate t (ExtremalKerr.line H x)*
      kerrCumulativeSpatialPairing hM m n L ψ (ExtremalKerr.line H x)) +
    I*(∫ η in 0..H, V (ExtremalKerr.line η x₂)) -
    I*(∫ η in 0..H, V (ExtremalKerr.line η x₁)) = 0
  rw [← hTop]
  exact he

end
end ExtremalKerr

