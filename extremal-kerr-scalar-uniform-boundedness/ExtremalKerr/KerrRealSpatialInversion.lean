import ExtremalKerr.KerrCompactSpatialBoundary
import ExtremalKerr.KerrRealBoundaryReduction

/-! Real-axis inversion of the tested switched Cauchy solution. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set Metric AngularSpectral Chart
open scoped Topology InnerProductSpace Real
attribute [local instance] positivePeriod

set_option maxHeartbeats 1800000 in
/-- The absolutely integrable real Green limit is the inverse transform of
the tested switched Cauchy solution. The contour height is chosen after
the common angular cutoff on each finite frequency interval. -/
theorem CauchyEstimates.spatialCauchySignal_real_inversion
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
    ∃ Z : ℤ → ℝ → ℂ, (∀ m ω,
      Tendsto (fun n => kerrRealCutoffSpatialPairing hM m n (L m) ψ ω) atTop (𝓝 (Z m ω))) ∧
      (∀ m, Integrable (Z m)) ∧ Summable (fun m => ∫ ω, ‖Z m ω‖) ∧
      ∀ (m : ℤ) (d : ℝ),
        kerrSpatialCauchySignal M h.cont timeCutoff m ψ d =
          ((2*π:ℝ):ℂ)⁻¹ * ∫ ω, oscillate d (ExtremalKerr.line 0 ω)*Z m ω := by
  classical
  obtain ⟨Z,hZlim,hZi,hZsumm,hWi,hSum,hL1⟩ := h.realSpatialPairing_L1_summable hM hF hψ hψc
  obtain ⟨σ,hσ,hInv⟩ := h.varyingHeight_spatialCauchySignal_inversion hM hF hψ hψc
  let b := σ+1
  have hb : σ < b := lt_add_of_pos_right _ zero_lt_one
  have hb₀ : 0 < b := hσ.trans_lt hb
  refine ⟨Z,hZlim,hZi,hZsumm,?_⟩
  intro m d
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let W := fun n => kerrRealCutoffSpatialPairing hM m n L ψ
  let c := (m:ℝ)/(2*M)
  let K := fun R : ℝ => Icc (-R) R
  obtain ⟨N₀,hN₀,hRect⟩ := exists_exhausting_rectangle_cutoffs M m 0 (max 1 b)
  let N := fun R : ℝ => N₀ (R+1)
  have hN : Tendsto N atTop atTop := hN₀.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have hGap (R : ℝ) (hR : 0 ≤ R) :
      ∀ ζ ∈ Complex.reProdIm (Icc (-R-1) (R+1)) (Icc 0 (max 1 b)),
        8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R) := by
    have hR' : -R-1 ≤ R+1 := by linarith
    have he : -(R+1) = -R-1 := by ring
    have hHb : (0:ℝ) ≤ max 1 b := hb₀.le.trans (le_max_right _ _)
    simpa only [N,uIcc_of_le hR',uIcc_of_le hHb,he] using hRect (R+1)
  have hGap' (R : ℝ) (hR : 0 ≤ R) :
      ∀ ζ ∈ Complex.reProdIm (K R) (Icc 0 b),
        8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R) := by
    intro ζ hζ
    have hz := Complex.mem_reProdIm.mp hζ
    exact hGap R hR ζ (Complex.mem_reProdIm.mpr
      ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2.1,hz.2.2.trans (le_max_right _ _)⟩)
  let U := fun R η ω => kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line η ω)
  have hChoose (R : ℝ) : ∃ η, η ∈ Ioc 0 b ∧ η ≤ windowWidth R ∧
      (|c| ≤ R → (∫ ω in K R, ‖U R η ω-W (N R) ω‖) ≤ windowWidth R) := by
    by_cases hR : |c| ≤ R
    · have hR₀ := (abs_nonneg c).trans hR
      have hc : c ∈ K R := abs_le.mp hR
      have h0 : (0:ℝ) ∈ K R := ⟨neg_nonpos.mpr hR₀,hR₀⟩
      obtain ⟨_,hLim⟩ := h.cumulativeSpatialPairing_real_L1_compact hM hF m (N R)
        hb₀ h0 hc (hGap' R hR₀) hψ hψc
      have hNear : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioc 0 b ∧ η ≤ windowWidth R := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb₀),
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (windowWidth_pos R))] with η h₀ h₁ h₂
        exact ⟨⟨h₀,h₁.le⟩,h₂.le⟩
      obtain ⟨η,hη,hErr⟩ := (hNear.and
        (hLim.eventually (Iio_mem_nhds (windowWidth_pos R)))).exists
      exact ⟨η,hη.1,hη.2,fun _ => hErr.le⟩
    · let t := min (b/2) (windowWidth R)
      exact ⟨t,⟨lt_min (half_pos hb₀) (windowWidth_pos R),
        (min_le_left _ _).trans (half_lt_self hb₀).le⟩,min_le_right _ _,fun hn => (hR hn).elim⟩
  choose η hη hηSmall hNear using hChoose
  have hηLim : Tendsto η atTop (𝓝 0) :=
    squeeze_zero (fun R => (hη R).1.le) hηSmall windowWidth_tendsto_zero
  let p := fun ω : ℝ => oscillate d (ExtremalKerr.line 0 ω)
  let S₁ := fun R => ∫ ω in K R, p ω*U R (η R) ω
  let S₂ := fun R => ∫ ω in K R, p ω*W (N R) ω
  let Q := fun ω => p ω*Z m ω
  have hp : Continuous p := by unfold p oscillate ExtremalKerr.line; fun_prop
  have hp₁ (ω : ℝ) : ‖p ω‖ = 1 := by simp [p,oscillate_norm]
  have hpB : ∀ᵐ ω : ℝ, ‖p ω‖ ≤ 1 := Eventually.of_forall fun ω => (hp₁ ω).le
  have hQ : Integrable Q := (hZi m).bdd_mul hp.aestronglyMeasurable hpB
  have hW (R : ℝ) : Integrable (fun ω => p ω*W (N R) ω) :=
    (hWi (N R) m).bdd_mul hp.aestronglyMeasurable hpB
  have hTrim : Tendsto (fun R => ∫ ω in K R, Q ω) atTop (𝓝 (∫ ω, Q ω)) := by
    let F := fun R => (K R).indicator Q
    have hFmeas (R : ℝ) : AEStronglyMeasurable (F R) volume :=
      hQ.aestronglyMeasurable.indicator measurableSet_Icc
    have hFb (R x : ℝ) : ‖F R x‖ ≤ ‖Q x‖ := by
      by_cases hx : x ∈ K R
      · simp [F,hx]
      · simp [F,hx]
    have hFpt (x : ℝ) : Tendsto (fun R => F R x) atTop (𝓝 (Q x)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop |x|] with R hR
      have hx : x ∈ K R := abs_le.mp hR
      exact (indicator_of_mem hx Q).symm
    have ht := tendsto_integral_filter_of_dominated_convergence (fun ω => ‖Q ω‖)
      (Eventually.of_forall hFmeas) (Eventually.of_forall fun R => Eventually.of_forall (hFb R))
      hQ.norm (Eventually.of_forall hFpt)
    exact ht.congr fun R => integral_indicator measurableSet_Icc
  have hErrW : Tendsto (fun R => ∫ ω, ‖W (N R) ω-Z m ω‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun R => ?_) (hL1.comp hN)
    exact (hSum (N R)).le_tsum m (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  have hCompW : Tendsto (fun R => S₂ R-(∫ ω in K R, Q ω)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hErrW
    refine Eventually.of_forall fun R => ?_
    change ‖(∫ x in K R, p x*W (N R) x)-(∫ x in K R, Q x)‖ ≤ _
    rw [← integral_sub (hW R).integrableOn hQ.integrableOn]
    calc
      _ ≤ ∫ x in K R, ‖p x*W (N R) x-Q x‖ := norm_integral_le_integral_norm _
      _ = ∫ x in K R, ‖W (N R) x-Z m x‖ := by
        apply integral_congr_ae (Eventually.of_forall fun x => ?_)
        change ‖p x*W (N R) x-p x*Z m x‖ = _
        rw [← mul_sub,norm_mul,hp₁,one_mul]
      _ ≤ _ := setIntegral_le_integral (((hWi (N R) m).sub (hZi m)).norm)
        (Eventually.of_forall fun _ => norm_nonneg _)
  have hS₂ : Tendsto S₂ atTop (𝓝 (∫ x, Q x)) := by
    simpa only [sub_add_cancel,zero_add] using hCompW.add hTrim
  have hCompU : Tendsto (fun R => S₁ R-S₂ R) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ windowWidth_tendsto_zero
    filter_upwards [eventually_ge_atTop |c|] with R hR
    have hR₀ := (abs_nonneg c).trans hR
    let Ω := {ζ : ℂ | 0 < ζ.im} ∩ {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)}
    have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
    have hΩ : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const)
    have hU := h.cumulativeSpatialPairing_hol hM m (N R) hΩ (fun ζ hζ => hζ) hψ hψc
    have hLine : Continuous (ExtremalKerr.line (η R)) := by unfold ExtremalKerr.line; fun_prop
    have hMap : MapsTo (ExtremalKerr.line (η R)) (K R) Ω := by
      intro ω hω
      have hG := hGap' R hR₀ (ExtremalKerr.line (η R) ω) (Complex.mem_reProdIm.mpr (by simpa only [line_re,line_im] using
        (show ω ∈ K R ∧ η R ∈ Icc 0 b from ⟨hω,(hη R).1.le,(hη R).2⟩)))
      refine ⟨?_,hG⟩
      change 0 < (ExtremalKerr.line (η R) ω).im
      simpa only [line_im] using (hη R).1
    have hUI : IntegrableOn (fun x => p x*U R (η R) x) (K R) :=
      (hp.continuousOn.mul (hU.continuousOn.comp hLine.continuousOn hMap)).integrableOn_compact isCompact_Icc
    change ‖(∫ x in K R, p x*U R (η R) x)-(∫ x in K R, p x*W (N R) x)‖ ≤ windowWidth R
    rw [← integral_sub hUI (hW R).integrableOn]
    calc
      _ ≤ ∫ x in K R, ‖p x*U R (η R) x-p x*W (N R) x‖ := norm_integral_le_integral_norm _
      _ = ∫ x in K R, ‖U R (η R) x-W (N R) x‖ := by
        apply integral_congr_ae (Eventually.of_forall fun x => ?_)
        rw [← mul_sub,norm_mul,hp₁,one_mul]
      _ ≤ windowWidth R := hNear R hR
  have hS₁ : Tendsto S₁ atTop (𝓝 (∫ x, Q x)) := by
    simpa only [sub_add_cancel,zero_add] using hCompU.add hS₂
  let k : ℂ := ((2*π:ℝ):ℂ)⁻¹
  have hExp : Tendsto (fun R => (Real.exp (d*η R):ℂ)) atTop (𝓝 (1:ℂ)) := by
    have hC : Continuous (fun t : ℝ => (Real.exp (d*t):ℂ)) := by fun_prop
    have hT : Tendsto ((fun t : ℝ => (Real.exp (d*t):ℂ)) ∘ η) atTop
        (𝓝 (↑(Real.exp (d*0)):ℂ)) :=
      (hC.continuousAt (x := (0:ℝ))).tendsto.comp hηLim
    have hT' : Tendsto (fun R => (Real.exp (d*η R):ℂ)) atTop
        (𝓝 (↑(Real.exp (d*0)):ℂ)) := hT.congr (fun _ => rfl)
    simpa only [mul_zero,Real.exp_zero,ofReal_one] using hT'
  have hFull : Tendsto (fun R => k*((Real.exp (d*η R):ℂ)*S₁ R)) atTop (𝓝 (k*∫ x, Q x)) := by
    simpa only [one_mul] using (hExp.mul hS₁).const_mul k
  have hSame : Tendsto (fun R => k*∫ x in -R..R, oscillate d (ExtremalKerr.line (η R) x)*
      U R (η R) x) atTop (𝓝 (k*∫ x, Q x)) := by
    apply hFull.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    congr 1
    change (Real.exp (d*η R):ℂ)*(∫ x in Icc (-R) R, p x*U R (η R) x) =
      ∫ x in -R..R, oscillate d (ExtremalKerr.line (η R) x)*U R (η R) x
    rw [← integral_const_mul,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (neg_le_self hR)]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (Real.exp (d*η R):ℂ)*(oscillate d (ExtremalKerr.line 0 x)*U R (η R) x) = _
    rw [phase_split d (η R) x,phase_split d 0 x,mul_zero,Real.exp_zero,ofReal_one,one_mul]
    exact (mul_assoc _ _ _).symm
  exact tendsto_nhds_unique
    (hInv hb d m N η hN (Eventually.of_forall hη) ((eventually_ge_atTop (0:ℝ)).mono hGap)) hSame

end
end ExtremalKerr
