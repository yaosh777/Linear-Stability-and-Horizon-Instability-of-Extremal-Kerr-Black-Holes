import ExtremalKerr.KerrBoundaryInversion
import ExtremalKerr.KerrRealSpatialLimit

/-! Reduction of the real-axis identification to the two shrinking
critical frequency windows. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Metric MeasureTheory Set AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace Real
attribute [local instance] positivePeriod

def windowWidth (R : ℝ) : ℝ := (1+|R|)⁻¹

/-- The truncated real interval with neighborhoods of both critical
frequencies removed. The neighborhood at the superradiant frequency is
measured by the absolute value of the radial horizon parameter. -/
def ordinaryRealWindow (M : ℝ) (m : ℤ) (R : ℝ) : Set ℝ :=
  Icc (-R) R ∩ {ω | windowWidth R ≤ |ω|} ∩ {ω | windowWidth R ≤ |realKappa M (m:ℝ) ω|}

theorem windowWidth_pos (R : ℝ) : 0 < windowWidth R := by
  unfold windowWidth
  positivity

theorem windowWidth_tendsto_zero : Tendsto windowWidth atTop (𝓝 0) := by
  unfold windowWidth
  have h : Tendsto (fun R : ℝ => 1+|R|) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

private theorem ordinaryRealWindow_compact (M : ℝ) (m : ℤ) (R : ℝ) :
    IsCompact (ordinaryRealWindow M m R) := by
  have hc : Continuous (realKappa M (m:ℝ)) := by unfold realKappa; fun_prop
  exact (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)).inter_right
    (isClosed_le continuous_const hc.abs)

private theorem ordinaryRealWindow_ordinary {M R ω : ℝ} {m : ℤ}
    (hω : ω ∈ ordinaryRealWindow M m R) : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 :=
  ⟨abs_pos.mp ((windowWidth_pos R).trans_le hω.1.2),
    abs_pos.mp ((windowWidth_pos R).trans_le hω.2)⟩

private theorem ordinaryRealWindow_eventually_mem {M ω : ℝ} {m : ℤ}
    (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ω ∈ ordinaryRealWindow M m R := by
  filter_upwards [eventually_ge_atTop |ω|,
    windowWidth_tendsto_zero.eventually (Iio_mem_nhds (abs_pos.mpr hω)),
    windowWidth_tendsto_zero.eventually (Iio_mem_nhds (abs_pos.mpr hκ))] with R hR h₁ h₂
  exact ⟨⟨⟨by linarith [neg_abs_le ω],(le_abs_self ω).trans hR⟩,h₁.le⟩,h₂.le⟩

set_option maxHeartbeats 900000 in
private theorem CauchyEstimates.ordinaryWindow_height_choice
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    {b : ℝ} (hb : 0 < b) (d : ℝ) (m : ℤ) (N : ℝ → ℕ)
    (hGap : ∀ R : ℝ, 0 ≤ R → ∀ ζ ∈ Complex.reProdIm (Icc (-R-1) (R+1)) (Icc 0 (max 1 b)),
      8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R))
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    ∃ a : ℝ → ℝ, (∀ R, a R ∈ Ioc 0 b ∧ a R ≤ windowWidth R) ∧
      ∀ R ω : ℝ, ω ∈ ordinaryRealWindow M m R →
        ‖oscillate d (ExtremalKerr.line (a R) ω)*
            kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line (a R) ω) -
          oscillate d (ExtremalKerr.line 0 ω)*kerrRealCutoffSpatialPairing hM m (N R) L ψ ω‖ ≤
          (windowWidth R)^2 := by
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  have hChoose (R : ℝ) :
      ∃ a : ℝ, a ∈ Ioc 0 b ∧ a ≤ windowWidth R ∧
        ∀ ω ∈ ordinaryRealWindow M m R,
          ‖oscillate d (ExtremalKerr.line a ω)*
              kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line a ω) -
            oscillate d (ExtremalKerr.line 0 ω)*kerrRealCutoffSpatialPairing hM m (N R) L ψ ω‖ ≤
            (windowWidth R)^2 := by
    let K := Complex.reProdIm (ordinaryRealWindow M m R) (Icc 0 b)
    let V := fun ζ => oscillate d ζ*kerrExtendedSpatialPairing hM m (N R) L ψ ζ
    have hK : IsCompact K := (ordinaryRealWindow_compact M m R).reProdIm isCompact_Icc
    have hSmall (ζ : ℂ) (hζ : ζ ∈ K) : 8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R) := by
      have hRe := (Complex.mem_reProdIm.mp hζ).1.1.1
      have hIm := (Complex.mem_reProdIm.mp hζ).2
      exact hGap R (by linarith [hRe.1,hRe.2]) ζ (Complex.mem_reProdIm.mpr
        ⟨⟨by linarith [hRe.1],by linarith [hRe.2]⟩,hIm.1,hIm.2.trans (le_max_right _ _)⟩)
    have hp : Differentiable ℂ (oscillate d) := by unfold oscillate; fun_prop
    have hV : ContinuousOn V K := hp.continuous.continuousOn.mul
      (h.extendedSpatialPairing_continuousOn hM m (N R) (K := K)
        (fun ζ hz => ⟨(Complex.mem_reProdIm.mp hz).2.1,hSmall ζ hz,
          fun _ => ordinaryRealWindow_ordinary (Complex.mem_reProdIm.mp hz).1⟩) hψ hψc)
    obtain ⟨δ,hδ,hUC⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hV)
      ((windowWidth R)^2) (pow_pos (windowWidth_pos R) 2)
    let a := min (δ/2) (min b (windowWidth R))
    have ha : 0 < a := lt_min (half_pos hδ) (lt_min hb (windowWidth_pos R))
    have hab : a ≤ b := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨a,⟨ha,hab⟩,(min_le_right _ _).trans (min_le_right _ _),fun ω hω => ?_⟩
    let ζ := ExtremalKerr.line a ω
    let ζ₀ := ExtremalKerr.line 0 ω
    have hz : ζ ∈ K := Complex.mem_reProdIm.mpr ⟨by simpa only [ζ,line_re] using hω,
      by simpa only [ζ,line_im] using (show a ∈ Icc 0 b from ⟨ha.le,hab⟩)⟩
    have hz₀ : ζ₀ ∈ K := Complex.mem_reProdIm.mpr ⟨by simpa only [ζ₀,line_re] using hω,
      by simp [ζ₀,line_im,hb.le]⟩
    have hDist : dist ζ ζ₀ < δ := by
      rw [dist_eq_norm,show ζ-ζ₀ = (a:ℂ)*I by simp [ζ,ζ₀,ExtremalKerr.line]]
      rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg ha.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hAt : kerrExtendedSpatialPairing hM m (N R) L ψ ζ =
        kerrCumulativeSpatialPairing hM m (N R) L ψ ζ :=
      h.extendedSpatialPairing_eq_upper hM m (N R) (by simpa only [ζ,line_im] using ha)
        (hSmall ζ hz) hψ hψc
    have he : ζ₀ = (ω:ℂ) := by simp [ζ₀,ExtremalKerr.line]
    obtain ⟨hω₀,hκ⟩ := ordinaryRealWindow_ordinary hω
    have hAd : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (N R) :=
      he ▸ hSmall ζ₀ hz₀
    have hAt₀ : kerrExtendedSpatialPairing hM m (N R) L ψ ζ₀ =
        kerrRealCutoffSpatialPairing hM m (N R) L ψ ω := by
      rw [he,kerrRealCutoffSpatialPairing,dite_eq_left ⟨hω₀,hκ,hAd⟩]
      exact h.extendedSpatialPairing_eq_real hM m (N R) hω₀ hκ hAd hψ hψc
    have hB := (hUC ζ hz ζ₀ hz₀ hDist).le
    rw [dist_eq_norm] at hB
    change ‖oscillate d ζ*kerrExtendedSpatialPairing hM m (N R) L ψ ζ -
      oscillate d ζ₀*kerrExtendedSpatialPairing hM m (N R) L ψ ζ₀‖ ≤ _ at hB
    rwa [hAt,hAt₀] at hB
  choose a ha hab hNear using hChoose
  exact ⟨a,fun R => ⟨ha R,hab R⟩,hNear⟩

set_option maxHeartbeats 1350000 in
/-- For the tested switched Cauchy solution, the difference between the
time-domain pairing and the full real inverse integral is the limit of
upper Green integrals over the two shrinking critical windows. -/
theorem CauchyEstimates.spatialCauchySignal_criticalWindows_residual
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∃ Z : ℤ → ℝ → ℂ, (∀ m, Integrable (Z m)) ∧ Summable (fun m => ∫ ω, ‖Z m ω‖) ∧
      ∀ (m : ℤ) (d : ℝ), ∃ (N : ℝ → ℕ) (a : ℝ → ℝ),
        Tendsto N atTop atTop ∧ (∀ R, 0 < a R) ∧ Tendsto a atTop (𝓝 0) ∧
        let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
        let k : ℂ := ((2*π:ℝ):ℂ)⁻¹
        Tendsto (fun R => k * ∫ ω in (Icc (-R) R \ ordinaryRealWindow M m R),
          oscillate d (ExtremalKerr.line (a R) ω) *
          kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line (a R) ω))
          atTop (𝓝 (kerrSpatialCauchySignal M h.cont timeCutoff m ψ d -
            k * ∫ ω, oscillate d (ExtremalKerr.line 0 ω)*Z m ω)) := by
  obtain ⟨Z,hZlim,hZi,hZsumm,hWi,hSum,hL1⟩ := h.realSpatialPairing_L1_summable hM hF hψ hψc
  obtain ⟨σ,hσ,hInv⟩ := h.varyingHeight_spatialCauchySignal_inversion hM hF hψ hψc
  let b := σ+1
  have hb : σ < b := lt_add_of_pos_right _ zero_lt_one
  have hb₀ : 0 < b := hσ.trans_lt hb
  refine ⟨Z,hZi,hZsumm,fun m d => ?_⟩
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let k : ℂ := ((2*π:ℝ):ℂ)⁻¹
  let K := ordinaryRealWindow M m
  let W := fun n => kerrRealCutoffSpatialPairing hM m n L ψ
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
  obtain ⟨a,ha,hNear⟩ := h.ordinaryWindow_height_choice hM hb₀ d m N hGap hψ hψc
  have haLim : Tendsto a atTop (𝓝 0) :=
    squeeze_zero (fun R => (ha R).1.1.le) (fun R => (ha R).2) windowWidth_tendsto_zero
  refine ⟨N,a,hN,fun R => (ha R).1.1,haLim,?_⟩
  let V := fun R ω => oscillate d (ExtremalKerr.line (a R) ω)*
    kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line (a R) ω)
  let ph := fun ω => oscillate d (ExtremalKerr.line 0 ω)
  let P := fun ω => ph ω*Z m ω
  let Q := fun R ω => ph ω*W (N R) ω
  have hPh : Continuous ph := by unfold ph oscillate ExtremalKerr.line; fun_prop
  have hPh₁ (ω : ℝ) : ‖ph ω‖ = 1 := by simp [ph,oscillate_norm]
  have hZi' : Integrable P := (hZi m).bdd_mul hPh.aestronglyMeasurable
    (Eventually.of_forall fun ω => (hPh₁ ω).le)
  have hQ (R : ℝ) : Integrable (Q R) := (hWi (N R) m).bdd_mul hPh.aestronglyMeasurable
    (Eventually.of_forall fun ω => (hPh₁ ω).le)
  have hK (R : ℝ) : IsCompact (K R) := ordinaryRealWindow_compact _ _ _
  have hKm (R : ℝ) : MeasurableSet (K R) := (hK R).measurableSet
  have hCut0 (ω : ℝ) (ho : ¬(ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0)) : Z m ω = 0 := by
    have hW0 (n : ℕ) : W n ω = 0 := by
      have hbad : ¬(ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
          8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) := fun hh => ho ⟨hh.1,hh.2.1⟩
      simp only [W,kerrRealCutoffSpatialPairing,dite_eq_right hbad]
    have h0 : Tendsto (fun n => W n ω) atTop (𝓝 (0:ℂ)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0)).congr
        (fun n => (hW0 n).symm)
    exact tendsto_nhds_unique (hZlim m ω) h0
  have hTrimZ : Tendsto (fun R => ∫ ω in K R, P ω) atTop (𝓝 (∫ ω, P ω)) := by
    let F := fun R => (K R).indicator P
    have hm (R : ℝ) : AEStronglyMeasurable (F R) volume :=
      hZi'.aestronglyMeasurable.indicator (hKm R)
    have hDom (R ω : ℝ) : ‖F R ω‖ ≤ ‖P ω‖ := by
      change ‖(K R).indicator P ω‖ ≤ _
      by_cases hx : ω ∈ K R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,norm_zero]; exact norm_nonneg _
    have hP (ω : ℝ) : Tendsto (fun R => F R ω) atTop (𝓝 (P ω)) := by
      by_cases ho : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
      · apply tendsto_const_nhds.congr'
        filter_upwards [ordinaryRealWindow_eventually_mem ho.1 ho.2] with R hR
        exact (indicator_of_mem hR P).symm
      · have h0 : P ω = 0 := by simp [P,hCut0 ω ho]
        apply tendsto_const_nhds.congr
        intro R
        by_cases hx : ω ∈ K R
        · exact (indicator_of_mem hx P).symm
        · exact h0.trans (indicator_of_notMem hx P).symm
    have hh := tendsto_integral_filter_of_dominated_convergence (fun ω => ‖P ω‖)
      (Eventually.of_forall hm) (Eventually.of_forall fun R => Eventually.of_forall (hDom R))
      hZi'.norm (Eventually.of_forall hP)
    exact hh.congr fun R => integral_indicator (hKm R)
  have hErr : Tendsto (fun R => ∫ ω, ‖W (N R) ω-Z m ω‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun R => ?_) (hL1.comp hN)
    exact (hSum (N R)).le_tsum m (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  have hDiff₁ : Tendsto (fun R => (∫ ω in K R, Q R ω) - (∫ ω in K R, P ω)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hErr
    refine Eventually.of_forall fun R => ?_
    rw [← integral_sub (hQ R).integrableOn hZi'.integrableOn]
    calc
      _ ≤ ∫ ω in K R, ‖Q R ω-P ω‖ := norm_integral_le_integral_norm _
      _ = ∫ ω in K R, ‖W (N R) ω-Z m ω‖ := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        change ‖ph ω*W (N R) ω-ph ω*Z m ω‖ = _
        rw [← mul_sub,norm_mul,hPh₁,one_mul]
      _ ≤ _ := setIntegral_le_integral (((hWi (N R) m).sub (hZi m)).norm)
        (Eventually.of_forall fun _ => norm_nonneg _)
  have hTrimReal : Tendsto (fun R => ∫ ω in K R, Q R ω) atTop (𝓝 (∫ ω, P ω)) := by
    simpa only [sub_add_cancel,zero_add] using hDiff₁.add hTrimZ
  have hVi (R : ℝ) (hR : 0 ≤ R) : IntegrableOn (V R) (Icc (-R) R) := by
    let Ω := {ζ : ℂ | 0 < ζ.im} ∩ {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)}
    let l := ExtremalKerr.line (a R)
    have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
    have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const)
    have hp : Differentiable ℂ (oscillate d) := by unfold oscillate; fun_prop
    have hl : Continuous l := by
      change Continuous (fun ω : ℝ => (ω:ℂ)+(a R:ℂ)*I)
      exact continuous_ofReal.add continuous_const
    have hMap (ω : ℝ) (hω : ω ∈ Icc (-R) R) : l ω ∈ Ω := by
      refine ⟨?_,hGap R hR _ (Complex.mem_reProdIm.mpr ?_)⟩
      · change 0 < (l ω).im
        simpa only [l,line_im] using (ha R).1.1
      · simp only [l,line_re,line_im,mem_Icc]
        exact ⟨⟨by linarith [hω.1],by linarith [hω.2]⟩,(ha R).1.1.le,
          (ha R).1.2.trans (le_max_right _ _)⟩
    exact (((hp.differentiableOn.mul (h.cumulativeSpatialPairing_hol hM m (N R) hΩ
      (fun ζ hz => hz) hψ hψc)).continuousOn).comp hl.continuousOn hMap).integrableOn_compact isCompact_Icc
  have hErr₂ : Tendsto (fun R : ℝ => 2*windowWidth R) atTop (𝓝 0) := by
    simpa only [mul_zero] using windowWidth_tendsto_zero.const_mul 2
  have hDiff₂ : Tendsto (fun R => (∫ ω in K R, V R ω)-(∫ ω in K R, Q R ω)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hErr₂
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    have hSub : K R ⊆ Icc (-R) R := fun _ hw => hw.1.1
    rw [← integral_sub ((hVi R hR).mono_set hSub) (hQ R).integrableOn]
    have hMeas : volume (K R) < ⊤ := (hK R).measure_lt_top
    have hIcc : volume.real (K R) ≤ 2*R := by
      have hh := measureReal_mono (μ := (volume : Measure ℝ)) hSub isCompact_Icc.measure_lt_top.ne
      rw [Real.volume_real_Icc_of_le (neg_le_self hR),show R - -R = 2*R by ring] at hh
      exact hh
    have hMul : R*windowWidth R ≤ 1 := by
      rw [windowWidth,← div_eq_mul_inv,div_le_one (by positivity)]
      linarith [le_abs_self R]
    calc
      _ ≤ (windowWidth R)^2*volume.real (K R) :=
        norm_setIntegral_le_of_norm_le_const hMeas (hNear R)
      _ ≤ (windowWidth R)^2*(2*R) := mul_le_mul_of_nonneg_left hIcc (sq_nonneg _)
      _ = (R*windowWidth R)*(2*windowWidth R) := by ring
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hMul (mul_nonneg (by norm_num) (windowWidth_pos R).le)
  have hTrim : Tendsto (fun R => ∫ ω in K R, V R ω) atTop (𝓝 (∫ ω, P ω)) := by
    simpa only [sub_add_cancel,zero_add] using hDiff₂.add hTrimReal
  have hFull := hInv hb d m N a hN (Eventually.of_forall fun R => (ha R).1)
    ((eventually_ge_atTop (0:ℝ)).mono hGap)
  have hResidual := hFull.sub (hTrim.const_mul k)
  refine (hResidual.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  change k*(∫ ω in -R..R, V R ω) - k*(∫ ω in K R, V R ω) =
    k*(∫ ω in (Icc (-R) R \ K R), V R ω)
  rw [setIntegral_sdiff (hKm R) (hVi R hR) (fun ω hω => hω.1.1),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (neg_le_self hR),mul_sub]

end
end ExtremalKerr

