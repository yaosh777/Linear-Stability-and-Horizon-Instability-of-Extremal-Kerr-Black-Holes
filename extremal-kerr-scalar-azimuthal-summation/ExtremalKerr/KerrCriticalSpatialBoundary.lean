import ExtremalKerr.KerrSimpleAngularResponse
import ExtremalKerr.KerrNearRealEdges
import ExtremalKerr.CriticalBoundaryValue
import ExtremalKerr.KerrCriticalFrequency
import ExtremalKerr.KerrCriticalSource

/-! Local critical boundary values of the actual switched Green pairing. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Metric Set AngularSpectral Radial.Entire Chart Projection
open scoped Topology InnerProductSpace
attribute [local instance] positivePeriod

/-- A finite spatially tested response satisfies the complex polynomial
estimate on a simple angular neighborhood, for the switched Cauchy source. -/
theorem CauchyEstimates.cumulativeSpatialPairing_simple_polynomial
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ) {c : ℝ}
    (T : KerrSimpleAngularNeighborhood M m c 0 (midpointRadius m n))
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N : ℕ, ∀ ζ ∈ closedBall (c:ℂ) T.width,
      0 < ζ.im → 8*‖kerrModePotential M m ζ‖ < midpointMargin m n →
      ‖kerrCumulativeSpatialPairing hM m n L ψ ζ‖ ≤
        A / ((‖ζ‖*‖Radial.kappa M (m:ℝ) ζ‖)^N*Real.sqrt (‖ζ‖*‖Radial.kappa M (m:ℝ) ζ‖)) := by
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let K := closedBall (c:ℂ) T.width ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨Y,_,_,hY,_,hI⟩ := h.logarithmicFrequencySource_bounds hM m hK
  have hHeight (ζ : ℂ) (hζ : ζ ∈ K) : ζ.im ∈ Icc 0 T.width := by
    have hIm := Complex.abs_im_le_norm (ζ-(c:ℂ))
    rw [sub_im,ofReal_im,sub_zero,abs_of_nonneg hζ.2,← dist_eq_norm] at hIm
    exact ⟨hζ.2,hIm.trans (mem_closedBall.mp hζ.1)⟩
  obtain ⟨D,hD,hDζ⟩ := Chart.CauchyEstimates.logarithmicFrequencySource_integrable_compact_upper h hM m hK hHeight
  have hComp := HasCompactSupport.isCompact hψc
  obtain ⟨a,ha⟩ := hComp.bddBelow
  obtain ⟨b',hb'⟩ := hComp.bddAbove
  let B := max |a| |b'|
  have hB : 0 ≤ B := (abs_nonneg a).trans (le_max_left _ _)
  have hψB (y : ℝ) (hy : |y| > B) : ψ y = 0 := by
    by_contra he
    have hs : y ∈ tsupport ψ := subset_closure (show y ∈ Function.support ψ from he)
    have h₁ := ha hs
    have h₂ := hb' hs
    exact (not_le.mpr hy) (abs_le.mpr
      ⟨by linarith [neg_abs_le a,le_max_left |a| |b'|],
        h₂.trans ((le_abs_self b').trans (le_max_right _ _))⟩)
  obtain ⟨C,hC,N,hBound⟩ := T.cumulative_realShell_polynomial hM m n hB
  let Q := fun y => Real.exp (-y/2)*‖ψ y‖
  have hQi : Integrable Q := by
    have he : Continuous (fun y : ℝ => Real.exp (-y/2)) := by fun_prop
    exact (he.mul hψ.norm).integrable_of_hasCompactSupport
      ((hasCompactSupport_norm_iff.mpr hψc).mul_left)
  have hQ₀ : 0 ≤ ∫ y, Q y := integral_nonneg fun y => by dsimp only [Q]; positivity
  refine ⟨(C*D)*(∫ y, Q y),by positivity,N,?_⟩
  intro ζ hζ hIm hAd
  have hζK : ζ ∈ K := ⟨hζ,hIm.le⟩
  obtain ⟨hL₁,hLBound⟩ := hDζ ζ hζK
  let e : ℝ → ℂ × ℝ := fun y => (ζ,y)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hLc : Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e) :=
    (logarithmicFrequencySource_continuous M b (h.components.continuous 0) m).comp he
  let V := kerrCumulativeResponse hM m n ζ (L ζ)
  let P := (‖ζ‖*‖Radial.kappa M (m:ℝ) ζ‖)^N*Real.sqrt (‖ζ‖*‖Radial.kappa M (m:ℝ) ζ‖)
  let A := (C/P)*D
  have hA : 0 ≤ A := by dsimp only [A,P]; positivity
  have hU (y : ℝ) (hy : |y| ≤ B) : ‖V y‖ ≤ A :=
    (hBound hζ hIm hAd hLc hL₁ (hI ζ hζK) (hY ζ hζK) hy).trans
      (mul_le_mul_of_nonneg_left hLBound (by positivity))
  have hNorm (y : ℝ) : ‖(Real.exp (-y/2):ℂ)*⟪ψ y,V y⟫_ℂ‖ ≤ A*Q y := by
    by_cases hy : |y| ≤ B
    · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (-y/2)*(‖ψ y‖*A) := mul_le_mul_of_nonneg_left
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hU y hy) (norm_nonneg _)))
          (Real.exp_pos _).le
        _ = _ := by dsimp only [Q]; ring
    · simp [hψB y (lt_of_not_ge hy),Q]
  change ‖∫ y, (Real.exp (-y/2):ℂ)*⟪ψ y,V y⟫_ℂ‖ ≤ (C*D)*(∫ y, Q y)/P
  calc
    _ ≤ ∫ y, A*Q y := norm_integral_le_of_norm_le (hQi.const_mul A) (Eventually.of_forall hNorm)
    _ = _ := by rw [integral_const_mul]; unfold A; simp only [div_eq_mul_inv]; ring

set_option maxHeartbeats 1700000 in
/-- Near either critical frequency, the actual finite tested Green formula
has an integrable boundary value in the horizontal frequency variable. -/
theorem CauchyEstimates.extendedSpatialPairing_critical_L1
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (m : ℤ) (n : ℕ) {c d : ℝ}
    (hc : (c = 0 ∧ d = (m:ℝ)/(2*M)) ∨ (d = 0 ∧ c = (m:ℝ)/(2*M)))
    (hAd₀ : 8*‖kerrModePotential M m (c:ℂ)‖ < midpointMargin m n)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    let V := kerrExtendedSpatialPairing hM m n L ψ
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      (∀ ζ ∈ closedBall (c:ℂ) R, 8*‖kerrModePotential M m ζ‖ < midpointMargin m n) ∧
      let K := Icc (-(R/2)) (R/2)
      (∀ η ∈ Icc 0 (R/2), IntegrableOn (fun ω => V (ExtremalKerr.line η (c+ω))) K) ∧
      Tendsto (fun η : ℝ => ∫ ω in K, ‖V (ExtremalKerr.line η (c+ω))-V ((c+ω:ℝ):ℂ)‖)
        (𝓝[>] 0) (𝓝 0) := by
  classical
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let V := kerrExtendedSpatialPairing hM m n L ψ
  let f := fun z : ℂ => V ((c:ℂ)+z)
  let U := {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m n}
  have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hU : IsOpen U := isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const
  obtain ⟨δ,hδ,hUδ⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hAd₀)
  obtain ⟨T⟩ := kerrSimpleCumulativeAngularNeighborhood_exists M m c n hAd₀
  let r₀ := if c = d then 1 else |c-d|/2
  have hr₀ : 0 < r₀ := by
    by_cases he : c = d
    · simp [r₀,he]
    · simpa [r₀,he] using half_pos (abs_pos.mpr (sub_ne_zero.mpr he))
  let R := min r₀ (min 1 (min T.width (δ/2)))
  have hR : 0 < R := lt_min hr₀ (lt_min one_pos (lt_min T.width_pos (half_pos hδ)))
  have hR₁ : R ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hRT : R ≤ T.width :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRδ : R < δ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ)
  have hSepR (he : c ≠ d) : 2*R ≤ |c-d| := by
    have h : R ≤ r₀ := min_le_left _ _
    rw [show r₀ = |c-d|/2 from ite_eq_right he] at h
    linarith
  have hAd (ζ : ℂ) (hζ : ζ ∈ closedBall (c:ℂ) R) :
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n := hUδ (closedBall_subset_ball hRδ hζ)
  have hDist (z : ℂ) : dist ((c:ℂ)+z) (c:ℂ) = ‖z‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  have hBall (z : ℂ) (hz : ‖z‖ ≤ R) : (c:ℂ)+z ∈ closedBall (c:ℂ) R := by
    rwa [mem_closedBall,hDist]
  have hIm (z : ℂ) : ((c:ℂ)+z).im = z.im := by simp
  have hProd (z : ℂ) (hz : ‖z‖ ≤ R) :
      (M*‖z‖)^2 ≤ ‖(c:ℂ)+z‖*‖Radial.kappa M (m:ℝ) ((c:ℂ)+z)‖ :=
    translatedCriticalProduct_lower hM m hc hSepR hz
  have hOrd (z : ℂ) (hz : ‖z‖ ≤ R) (h0 : z ≠ 0) (hi : z.im = 0) :
      let ω := ((c:ℂ)+z).re
      ((ω:ℂ) = (c:ℂ)+z) ∧ ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 := by
    let w := (c:ℂ)+z
    have hW : (w.re:ℂ) = w := Complex.ext (by simp) (by simpa [w,hIm] using hi.symm)
    have hPos := (pow_pos (mul_pos hM (norm_pos_iff.mpr h0)) 2).trans_le (hProd z hz)
    change 0 < ‖w‖*‖Radial.kappa M (m:ℝ) w‖ at hPos
    rw [← hW,kappa_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hPos
    have hn := mul_ne_zero_iff.mp hPos.ne'
    exact ⟨hW,abs_ne_zero.mp hn.1,abs_ne_zero.mp hn.2⟩
  let Ω := {ζ : ℂ | 0 < ζ.im} ∩ U
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_im).inter hU
  have hAd' (ζ : ℂ) (hζ : ζ ∈ Ω) :
      0 < ζ.im ∧ 8*‖kerrModePotential M m ζ‖ < midpointMargin m n := hζ
  have hVh : DifferentiableOn ℂ V Ω :=
    (h.cumulativeSpatialPairing_hol hM m n hΩ hAd' hψ hψc).congr
      (fun ζ hζ => h.extendedSpatialPairing_eq_upper hM m n hζ.1 hζ.2 hψ hψc)
  have hShift : Differentiable ℂ (fun z : ℂ => (c:ℂ)+z) := by fun_prop
  have hfh : DifferentiableOn ℂ f (disk R) := by
    refine hVh.comp hShift.differentiableOn fun z hz => ⟨?_,hAd _ (hBall z hz.2.le)⟩
    change 0 < ((c:ℂ)+z).im
    rw [hIm]
    exact hz.1
  have hVc := h.extendedSpatialPairing_continuousOn hM m n
    (K := (fun z : ℂ => (c:ℂ)+z) '' (cap R \ {0}))
    (by
      rintro ζ ⟨z,hz,rfl⟩
      refine ⟨by rw [hIm]; exact hz.1.1,hAd _ (hBall z hz.1.2),?_⟩
      intro hi
      rw [hIm] at hi
      exact (hOrd z hz.1.2 hz.2 hi).2) hψ hψc
  have hfc : ContinuousOn f (cap R \ {0}) :=
    hVc.comp hShift.continuous.continuousOn (fun z hz => mem_image_of_mem _ hz)
  obtain ⟨A,hA,q,hUpper⟩ := h.cumulativeSpatialPairing_simple_polynomial hM m n T hψ hψc
  let q' := 2*q+2
  let A' := A/M^(2*q+1)
  have hPolyU (z : ℂ) (hz : z ∈ cap R \ {0}) (hi : 0 < z.im) : ‖f z‖ ≤ A'/‖z‖^q' := by
    let w := (c:ℂ)+z
    have hz₀ := norm_pos_iff.mpr (show z ≠ 0 from hz.2)
    have hp : 0 < M*‖z‖ := mul_pos hM hz₀
    have hw : w ∈ closedBall (c:ℂ) T.width := closedBall_subset_closedBall hRT (hBall z hz.1.2)
    have hwIm : 0 < w.im := by rw [hIm]; exact hi
    have hD := hAd w (hBall z hz.1.2)
    have hW := hUpper w hw hwIm hD
    have hE : V w = kerrCumulativeSpatialPairing hM m n L ψ w :=
      h.extendedSpatialPairing_eq_upper hM m n hwIm hD hψ hψc
    have hP := hProd z hz.1.2
    change (M*‖z‖)^2 ≤ ‖w‖*‖Radial.kappa M (m:ℝ) w‖ at hP
    have hS := Real.sqrt_le_sqrt hP
    rw [Real.sqrt_sq hp.le] at hS
    have hDen : (M*‖z‖)^(2*q+1) ≤
        (‖w‖*‖Radial.kappa M (m:ℝ) w‖)^q*Real.sqrt (‖w‖*‖Radial.kappa M (m:ℝ) w‖) := by
      rw [pow_succ,pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hP _) hS hp.le (by positivity)
    change ‖V w‖ ≤ _
    rw [hE]
    calc
      _ ≤ _ := hW
      _ ≤ A/(M*‖z‖)^(2*q+1) :=
        div_le_div_of_nonneg_left hA (pow_pos hp _) hDen
      _ = A'/‖z‖^(2*q+1) := by simp only [A',mul_pow,div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by dsimp only [A']; positivity) (pow_pos hz₀ _)
        (pow_le_pow_of_le_one hz₀.le (hz.1.2.trans hR₁) (by dsimp only [q']; omega))
  obtain ⟨C,hC,hReal⟩ := h.realSpatialPairing_decay hM hF 0 hψ hψc
  let D := C*(1+(Real.log (R+M⁻¹)-Real.log R))^2
  have hD : 0 ≤ D := mul_nonneg hC (sq_nonneg _)
  have hLog (z : ℂ) (hz : z ∈ cap R \ {0}) (hi : z.im = 0) :
      ‖f z‖ ≤ D*(criticalLog R ‖z‖)^2 := by
    let w := (c:ℂ)+z
    let ω := w.re
    obtain ⟨hw,hω,hκ⟩ := hOrd z hz.1.2 hz.2 hi
    have hw' : (ω:ℂ) = w := hw
    have hAdω : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n := by
      rw [hw']
      exact hAd w (hBall z hz.1.2)
    have hEq : V (ω:ℂ) = kerrRealSpatialPairing hM m n L ψ hω hκ hAdω :=
      h.extendedSpatialPairing_eq_real hM m n hω hκ hAdω hψ hψc
    have hP := hProd z hz.1.2
    change (M*‖z‖)^2 ≤ ‖w‖*‖Radial.kappa M (m:ℝ) w‖ at hP
    rw [← hw',kappa_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hP
    have hLog := criticalLog_of_endpoint_lower hM (norm_pos_iff.mpr (show z ≠ 0 from hz.2)) hz.1.2 hP
    have hLog₀ : 0 ≤ realFrequencyLog M m ω := by
      unfold realFrequencyLog
      exact add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    change ‖V w‖ ≤ _
    rw [← hw',hEq]
    calc
      _ ≤ C*(realFrequencyLog M m ω)^2 := by
        simpa only [pow_zero,mul_one,div_one] using hReal m n hω hκ hAdω
      _ ≤ C*((1+(Real.log (R+M⁻¹)-Real.log R))*criticalLog R ‖z‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog₀ hLog 2) hC
      _ = _ := by unfold D; rw [mul_pow,← mul_assoc]
  let A₀ := max A' (D*R^2)
  have hA₀ : 0 ≤ A₀ := (mul_nonneg hD (sq_nonneg _)).trans (le_max_right _ _)
  have hPoly (z : ℂ) (hz : z ∈ cap R \ {0}) : ‖f z‖ ≤ A₀/‖z‖^q' := by
    have hp := norm_pos_iff.mpr (show z ≠ 0 from hz.2)
    rcases hz.1.1.eq_or_lt with hi|hi
    · have hL : 0 ≤ criticalLog R ‖z‖ := zero_le_one.trans (criticalLog_one hp hz.1.2)
      calc
        _ ≤ D*(criticalLog R ‖z‖)^2 := hLog z hz hi.symm
        _ ≤ D*(R/‖z‖)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (criticalLog_le_ratio hR hp) 2) hD
        _ = (D*R^2)/‖z‖^2 := by rw [div_pow,mul_div_assoc]
        _ ≤ A₀/‖z‖^2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hA₀ (pow_pos hp _)
          (pow_le_pow_of_le_one hp.le (hz.1.2.trans hR₁) (by dsimp only [q']; omega))
    · exact (hPolyU z hz hi).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨hInt,hLim⟩ := criticalHalfDisk_L1 hR hR₁ hA₀ hD hfh hfc hPoly hLog
  have hLine (η ω : ℝ) : f (ExtremalKerr.line η ω) = V (ExtremalKerr.line η (c+ω)) := by
    unfold f ExtremalKerr.line
    push_cast
    rw [add_assoc]
  have hRealShift (ω : ℝ) : f (ω:ℂ) = V ((c+ω:ℝ):ℂ) := by simp [f]
  exact ⟨R,hR,hR₁,hAd,fun η hη => by simpa only [hLine] using hInt η hη,
    by simpa only [hLine,hRealShift] using hLim⟩

end
end ExtremalKerr
