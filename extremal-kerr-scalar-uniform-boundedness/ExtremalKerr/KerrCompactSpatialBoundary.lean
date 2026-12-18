import ExtremalKerr.KerrCriticalSpatialBoundary
import ExtremalKerr.KerrRealSpatialLimit

/-! Combining the two critical neighborhoods with the ordinary real axis. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Metric Set AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace
attribute [local instance] positivePeriod

private theorem integral_Icc_translate {f : ℝ → ℝ} {s c : ℝ} (hs : 0 ≤ s) :
    (∫ x in Icc (c-s) (c+s), f x) = ∫ x in Icc (-s) s, f (c+x) := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show c-s ≤ c+s by linarith),
    ← intervalIntegral.integral_of_le (neg_le_self hs),intervalIntegral.integral_comp_add_left,sub_eq_add_neg]

private theorem setIntegral_union_le_of_nonnegative {g : ℝ → ℝ} {s t : Set ℝ}
    (ht : MeasurableSet t) (hs : IntegrableOn g s) (hf : IntegrableOn g t)
    (hg : ∀ x, 0 ≤ g x) :
    (∫ x in s ∪ t, g x) ≤ (∫ x in s, g x)+(∫ x in t, g x) := by
  calc
    _ = (∫ x in s \ t, g x)+(∫ x in t, g x) := by
      rw [← setIntegral_union disjoint_sdiff_left ht (hs.mono_set sdiff_subset) hf,sdiff_union_self]
    _ ≤ _ := add_le_add
      (setIntegral_mono_set hs (Filter.Eventually.of_forall hg) sdiff_subset.eventuallyLE) le_rfl

private theorem regular_realKappa_iff {M : ℝ} (hM : 0 < M) (m : ℤ) (ω : ℝ) :
    realKappa M (m:ℝ) ω ≠ 0 ↔ ω ≠ (m:ℝ)/(2*M) := by
  have h : realKappa M (m:ℝ) ω = (2*M^2)*(ω-(m:ℝ)/(2*M)) := by
    unfold realKappa
    field_simp [hM.ne']
  rw [h,mul_ne_zero_iff,sub_ne_zero]
  have hn : 2*M^2 ≠ 0 := by positivity
  exact ⟨And.right,fun H => ⟨hn,H⟩⟩

set_option maxHeartbeats 2000000 in
/-- On an admissible compact real interval containing the two thresholds,
the finite tested response tends in L¹ to the actual real cutoff profile. -/
theorem CauchyEstimates.cumulativeSpatialPairing_real_L1_compact
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (m : ℤ) (n : ℕ) {a b H₀ : ℝ} (hH : 0 < H₀)
    (h0 : (0:ℝ) ∈ Icc a b) (hc : (m:ℝ)/(2*M) ∈ Icc a b)
    (hGap : ∀ ζ ∈ Complex.reProdIm (Icc a b) (Icc 0 H₀),
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    let W := kerrRealCutoffSpatialPairing hM m n L ψ
    Integrable W ∧
    Tendsto (fun η : ℝ => ∫ ω in Icc a b,
      ‖kerrCumulativeSpatialPairing hM m n L ψ (ExtremalKerr.line η ω)-W ω‖)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let V := kerrExtendedSpatialPairing hM m n L ψ
  let W := kerrRealCutoffSpatialPairing hM m n L ψ
  let U := kerrCumulativeSpatialPairing hM m n L ψ
  let c := (m:ℝ)/(2*M)
  let K := Icc a b
  have hAd₀ (x : ℝ) (hx : x ∈ K) :
      8*‖kerrModePotential M m (x:ℂ)‖ < midpointMargin m n := by
    apply hGap
    exact Complex.mem_reProdIm.mpr ⟨by simpa only [ofReal_re] using hx,
      by simpa only [ofReal_im] using (show (0:ℝ) ∈ Icc 0 H₀ from ⟨le_rfl,hH.le⟩)⟩
  obtain ⟨_,_,_,_,hIntW,_,_⟩ := h.realSpatialPairing_L1_summable hM hF hψ hψc
  have hW : Integrable W := hIntW n m
  refine ⟨hW,?_⟩
  obtain ⟨R₀',hR₀,_,hG₀,_,hL₀⟩ := h.extendedSpatialPairing_critical_L1 hM hF m n
    (c := 0) (d := c) (Or.inl ⟨rfl,rfl⟩) (hAd₀ 0 h0) hψ hψc
  obtain ⟨R₁,hR₁,_,hG₁,_,hL₁⟩ := h.extendedSpatialPairing_critical_L1 hM hF m n
    (c := c) (d := 0) (Or.inr ⟨rfl,rfl⟩) (hAd₀ c hc) hψ hψc
  let R := fun i : Bool => if i then R₁ else R₀'
  let j := fun i : Bool => if i then c else 0
  let Wd := fun i => Icc (j i-R i/2) (j i+R i/2)
  let O := K \ (Ioo (j false-R false/2) (j false+R false/2) ∪
    Ioo (j true-R true/2) (j true+R true/2))
  let err := fun η x => ‖V (ExtremalKerr.line η x)-V (x:ℂ)‖
  have hR (i : Bool) : 0 < R i := by cases i <;> simp [R,hR₀,hR₁]
  have hG (i : Bool) (ζ : ℂ) (hζ : ζ ∈ closedBall (j i:ℂ) (R i)) :
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n := by
    cases i
    · exact hG₀ ζ hζ
    · exact hG₁ ζ hζ
  have hLoc (i : Bool) :
      Tendsto (fun η : ℝ => ∫ x in Wd i, err η x) (𝓝[>] 0) (𝓝 0) := by
    have hShift : Tendsto (fun η : ℝ => ∫ x in Icc (-(R i/2)) (R i/2),
        err η (j i+x)) (𝓝[>] 0) (𝓝 0) := by
      cases i
      · simpa [R,j,err] using hL₀
      · simpa [R,j,err] using hL₁
    exact hShift.congr fun η => (integral_Icc_translate (f := err η) (half_pos (hR i)).le).symm
  have hO : IsCompact O := isCompact_Icc.inter_right ((isOpen_Ioo.union isOpen_Ioo).isClosed_compl)
  have hOK : O ⊆ K := sdiff_subset
  have hOord (x : ℝ) (hx : x ∈ O) : x ≠ 0 ∧ x ≠ c := by
    have hN := hx.2
    constructor
    · intro he
      apply hN
      refine Or.inl ?_
      rw [he,show j false = 0 from rfl]
      exact ⟨by linarith [half_pos (hR false)],by linarith [half_pos (hR false)]⟩
    · intro he
      apply hN
      refine Or.inr ?_
      rw [he,show j true = c from rfl]
      exact ⟨by linarith [half_pos (hR true)],by linarith [half_pos (hR true)]⟩
  let D := Complex.reProdIm O (Icc 0 H₀)
  have hD : IsCompact D := hO.reProdIm isCompact_Icc
  have hVC : ContinuousOn V D := by
    apply h.extendedSpatialPairing_continuousOn hM m n _ hψ hψc
    intro ζ hζ
    have hq := Complex.mem_reProdIm.mp hζ
    exact ⟨hq.2.1,hGap ζ (Complex.mem_reProdIm.mpr ⟨hOK hq.1,hq.2⟩),
      fun _ => ⟨(hOord _ hq.1).1,(regular_realKappa_iff hM m _).mpr (hOord _ hq.1).2⟩⟩
  have hLineD (η : ℝ) (hη : η ∈ Icc 0 H₀) (x : ℝ) (hx : x ∈ O) :
      ExtremalKerr.line η x ∈ D :=
    Complex.mem_reProdIm.mpr (by simpa only [line_im,line_re] using And.intro hx hη)
  have hSlice (η : ℝ) (hη : η ∈ Icc 0 H₀) : ContinuousOn (fun x => V (ExtremalKerr.line η x)) O :=
    hVC.comp ((by unfold ExtremalKerr.line; fun_prop : Continuous (ExtremalKerr.line η)).continuousOn)
      (fun _ hx => hLineD η hη _ hx)
  have hNear : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioc 0 H₀ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hH)] with η hη hη'
    exact ⟨hη,hη'.le⟩
  obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn hVC
  have hZO : (0:ℝ) ∈ Icc 0 H₀ := ⟨le_rfl,hH.le⟩
  have hVS (x : ℝ) (hx : x ∈ O) :
      Tendsto (fun η : ℝ => V (ExtremalKerr.line η x)) (𝓝[>] 0) (𝓝 (V (x:ℂ))) := by
    have he : Continuous (fun η : ℝ => ExtremalKerr.line η x) := by unfold ExtremalKerr.line; fun_prop
    have h0' : ExtremalKerr.line 0 x = (x:ℂ) := by simp [ExtremalKerr.line]
    have hVD := hVC _ (hLineD 0 hZO x hx)
    rw [← h0']
    exact hVD.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨he.continuousAt.continuousWithinAt.tendsto,hNear.mono fun η hη => hLineD η ⟨hη.1.le,hη.2⟩ x hx⟩)
  have hLO : Tendsto (fun η : ℝ => ∫ x in O, err η x) (𝓝[>] 0) (𝓝 0) := by
    let μ := volume.restrict O
    have hOae : ∀ᵐ x ∂μ, x ∈ O := ae_restrict_mem hO.measurableSet
    suffices Tendsto (fun η : ℝ => ∫ x, err η x ∂μ) (𝓝[>] 0)
        (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) by simpa only [integral_zero] using this
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (fun _ => 2*C) ?_ ?_ (integrableOn_const hO.measure_lt_top.ne) ?_
    · refine hNear.mono fun η hη => ?_
      have h := (hSlice η ⟨hη.1.le,hη.2⟩).sub (hSlice 0 hZO)
      simpa only [err,Pi.sub_apply,ExtremalKerr.line,ofReal_zero,zero_mul,add_zero] using h.norm.aestronglyMeasurable hO.measurableSet
    · refine hNear.mono fun η hη => hOae.mono fun x hx => ?_
      have h0' : ExtremalKerr.line 0 x = (x:ℂ) := by simp [ExtremalKerr.line]
      change ‖‖V (ExtremalKerr.line η x)-V (x:ℂ)‖‖ ≤ 2*C
      rw [Real.norm_of_nonneg (norm_nonneg _),two_mul,← h0']
      exact (norm_sub_le _ _).trans (add_le_add (hC _ (hLineD η ⟨hη.1.le,hη.2⟩ x hx))
        (hC _ (hLineD 0 hZO x hx)))
    · refine hOae.mono fun x hx => ?_
      simpa only [err,sub_self,norm_zero] using ((hVS x hx).sub (tendsto_const_nhds (x := V (x:ℂ)))).norm
  have hNear' : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioc 0 (min H₀ (min (R false/2) (R true/2))) := by
    have hp := lt_min hH (lt_min (half_pos (hR false)) (half_pos (hR true)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with η hη hη'
    exact ⟨hη,hη'.le⟩
  have hWindow (i : Bool) {η x : ℝ} (hx : x ∈ Wd i) (hη : η ∈ Icc 0 (R i/2)) :
      ExtremalKerr.line η x ∈ closedBall (j i:ℂ) (R i) := by
    rw [mem_closedBall,dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [sub_re,sub_im,line_re,line_im,ofReal_re,ofReal_im,sub_zero,abs_of_nonneg hη.1]
    have hx' : x-j i ∈ Icc (-(R i/2)) (R i/2) :=
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
    linarith [abs_le.mpr hx',hη.2]
  have hAeeq (s : Set ℝ) (hs : MeasurableSet s)
      (hAd : ∀ x ∈ s, 8*‖kerrModePotential M m (x:ℂ)‖ < midpointMargin m n) :
      (fun x : ℝ => V (x:ℂ)) =ᵐ[volume.restrict s] W := by
    filter_upwards [ae_restrict_mem (μ := volume) hs,
      (volume.ae_ne (0:ℝ)).filter_mono (ae_mono Measure.restrict_le_self),
      (volume.ae_ne c).filter_mono (ae_mono Measure.restrict_le_self)] with x hx h0' hc'
    have hκ := (regular_realKappa_iff hM m x).mpr hc'
    change V (x:ℂ) = kerrRealCutoffSpatialPairing hM m n L ψ x
    rw [show V (x:ℂ) = _ from h.extendedSpatialPairing_eq_real hM m n h0' hκ (hAd x hx) hψ hψc,
      kerrRealCutoffSpatialPairing,dite_eq_left ⟨h0',hκ,hAd x hx⟩]
  have hIntWin (i : Bool) {η : ℝ} (hη : η ∈ Ioc 0 (R i/2)) : IntegrableOn (err η) (Wd i) := by
    have hUp := h.extendedSpatialPairing_continuousOn hM m n
      (K := ExtremalKerr.line η '' Wd i)
      (by rintro ζ ⟨x,hx,rfl⟩; exact
        ⟨by simp [hη.1.le],hG i _ (hWindow i hx ⟨hη.1.le,hη.2⟩),
          fun hi => (hη.1.ne' (by simpa using hi)).elim⟩) hψ hψc
    have hU' : ContinuousOn (fun x => V (ExtremalKerr.line η x)) (Wd i) :=
      hUp.comp ((by unfold ExtremalKerr.line; fun_prop : Continuous (ExtremalKerr.line η)).continuousOn)
        (fun x hx => mem_image_of_mem _ hx)
    have hA := hAeeq (Wd i) measurableSet_Icc (fun x hx => by
      simpa only [ExtremalKerr.line,ofReal_zero,zero_mul,add_zero] using
        hG i _ (hWindow i hx ⟨le_rfl,(half_pos (hR i)).le⟩))
    exact ((hU'.integrableOn_compact isCompact_Icc).sub (hW.integrableOn.congr hA.symm)).norm
  have hL : Tendsto (fun η : ℝ => ∫ x in K, err η x) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun η => integral_nonneg (fun _ => norm_nonneg _))
      ?_ (by simpa only [add_zero] using hLO.add ((hLoc false).add (hLoc true)))
    filter_upwards [hNear'] with η hη
    have hηH : η ∈ Icc 0 H₀ := ⟨hη.1.le,hη.2.trans (min_le_left _ _)⟩
    have hη₀ : η ∈ Ioc 0 (R false/2) :=
      ⟨hη.1,hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hη₁ : η ∈ Ioc 0 (R true/2) :=
      ⟨hη.1,hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hI₀ := hIntWin false hη₀
    have hI₁ := hIntWin true hη₁
    have hIO : IntegrableOn (err η) O := by
      have h := (hSlice η hηH).sub (hSlice 0 hZO)
      simpa only [err,Pi.sub_apply,ExtremalKerr.line,ofReal_zero,zero_mul,add_zero] using
        h.norm.integrableOn_compact hO
    have hCov : K ⊆ O ∪ (Wd false ∪ Wd true) := by
      intro x hx
      by_cases hx' : x ∈ O
      · exact Or.inl hx'
      · right
        have hh : x ∈ Ioo (j false-R false/2) (j false+R false/2) ∪
            Ioo (j true-R true/2) (j true+R true/2) := by
          by_contra he
          exact hx' ⟨hx,he⟩
        exact hh.elim (fun e => Or.inl (Ioo_subset_Icc_self e)) (fun e => Or.inr (Ioo_subset_Icc_self e))
    calc
      _ ≤ ∫ x in O ∪ (Wd false ∪ Wd true), err η x :=
        setIntegral_mono_set (hIO.union (hI₀.union hI₁))
          (Eventually.of_forall fun _ => norm_nonneg _) hCov.eventuallyLE
      _ ≤ (∫ x in O, err η x)+∫ x in Wd false ∪ Wd true, err η x :=
        setIntegral_union_le_of_nonnegative (measurableSet_Icc.union measurableSet_Icc)
          hIO (hI₀.union hI₁) (fun _ => norm_nonneg _)
      _ ≤ _ := add_le_add le_rfl
        (setIntegral_union_le_of_nonnegative measurableSet_Icc hI₀ hI₁ (fun _ => norm_nonneg _))
  apply hL.congr'
  filter_upwards [hNear] with η hη
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := K) measurableSet_Icc,
    hAeeq K measurableSet_Icc hAd₀] with x hx he
  have hAdη : 8*‖kerrModePotential M m (ExtremalKerr.line η x)‖ < midpointMargin m n :=
    hGap _ (Complex.mem_reProdIm.mpr (by simpa only [line_re,line_im] using
      (show x ∈ K ∧ η ∈ Icc 0 H₀ from ⟨hx,hη.1.le,hη.2⟩)))
  change ‖V (ExtremalKerr.line η x)-V (x:ℂ)‖ = ‖U (ExtremalKerr.line η x)-W x‖
  have hp : V (ExtremalKerr.line η x) = U (ExtremalKerr.line η x) :=
    h.extendedSpatialPairing_eq_upper hM m n (by simpa using hη.1) hAdη hψ hψc
  rw [he,hp]

end
end ExtremalKerr
