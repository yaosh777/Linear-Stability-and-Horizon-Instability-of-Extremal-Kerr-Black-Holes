import ExtremalKerr.KerrSpatialBoundary
import ExtremalKerr.KerrRealSourceDecay
import ExtremalKerr.HalfDisk

/-! Cutoff-independent control of the vertical contour sides down to the
real axis at large real frequencies. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace
attribute [local instance] positivePeriod

set_option maxHeartbeats 850000 in
/-- The real finite Green profile in angular coefficient norm, with
uniform decay in the real frequency and azimuthal index. -/
theorem CauchyEstimates.realFrequencyResponse_norm_decay
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (p : ℕ) :
    let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (n : ℕ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0)
      (hAd : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ),
      ‖kerrRealCumulativeResponse hM m n ω hω hκ hAd (L m (ω:ℂ)) y‖ ≤
        C*(realFrequencyLog M m ω)^2/((1+|ω|)^p*(1+|(m:ℝ)|)^p) := by
  let R := max (M+1) (R₀+v*2)
  have hR : M < R := (lt_add_of_pos_right M zero_lt_one).trans_le (le_max_left _ _)
  obtain ⟨Cs,hCs,hSource⟩ := hF.logarithmicFrequencySource_real_angular_graph_decay hM hR
    h.components h.sourceCylinderSupport p
  obtain ⟨Cg,hCg,hShift⟩ := h.cumulativeFrequencyResponse_real_shifted_bound hM
  refine ⟨Cg*Cs,by positivity,?_⟩
  intro m n ω hω hκ hAd y
  let d := (1+|ω|)^p*(1+|(m:ℝ)|)^p
  obtain ⟨J₁,J₂,hInt,h₁,h₂,hSrc⟩ := hSource m ω
  obtain ⟨W,_,hUW,hW⟩ := hShift m n hω hκ hAd hInt h₁ h₂ y
  calc
    _ ≤ ‖W‖ := hUW
    _ ≤ _ := le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    _ ≤ Cg*(realFrequencyLog M m ω)^2*(Cs/d) :=
      hW.trans (mul_le_mul_of_nonneg_left hSrc (by positivity))
    _ = _ := by dsimp only [d]; simp only [div_eq_mul_inv]; ring

set_option maxHeartbeats 850000 in
/-- The real tested response inherits the joint Fourier decay of the
switched source, with the radial logarithmic threshold factor. -/
theorem CauchyEstimates.realSpatialPairing_decay
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (p : ℕ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (n : ℕ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0)
      (hAd : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n),
      ‖kerrRealSpatialPairing hM m n (L m) ψ hω hκ hAd‖ ≤
        C*(realFrequencyLog M m ω)^2/((1+|ω|)^p*(1+|(m:ℝ)|)^p) := by
  obtain ⟨C,hC,hBound⟩ := h.realFrequencyResponse_norm_decay hM hF p
  let Q := fun y : ℝ => Real.exp (-y/2)*‖ψ y‖
  have hQi : Integrable Q :=
    (by
      have he : Continuous (fun y : ℝ => Real.exp (-y/2)) := by fun_prop
      exact (he.mul hψ.norm).integrable_of_hasCompactSupport
        ((hasCompactSupport_norm_iff.mpr hψc).mul_left))
  have hQ₀ : 0 ≤ ∫ y, Q y := integral_nonneg fun y => by dsimp only [Q]; positivity
  refine ⟨C*(∫ y, Q y),by positivity,?_⟩
  intro m n ω hω hκ hAd
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m (ω:ℂ)
  let U := kerrRealCumulativeResponse hM m n ω hω hκ hAd L
  let d := (1+|ω|)^p*(1+|(m:ℝ)|)^p
  let D := C*(realFrequencyLog M m ω)^2/d
  have hU (y : ℝ) : ‖U y‖ ≤ D := hBound m n hω hκ hAd y
  have hNorm (y : ℝ) : ‖(Real.exp (-y/2):ℂ)*⟪ψ y,U y⟫_ℂ‖ ≤ D*Q y := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-y/2)*(‖ψ y‖*D) := mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hU y) (norm_nonneg _)))
        (Real.exp_pos _).le
      _ = _ := by dsimp only [Q]; ring
  calc
    _ ≤ ∫ y, D*Q y := norm_integral_le_of_norm_le (hQi.const_mul D) (Eventually.of_forall hNorm)
    _ = _ := by rw [integral_const_mul]; dsimp only [D,d]; simp only [div_eq_mul_inv]; ring

private theorem far_real_frequency {M x u : ℝ} (hM : 0 < M) (m : ℤ)
    (hx : 2+2*|(m:ℝ)| / M ≤ |x|) (hu : |u-x| ≤ 1) :
    1 ≤ |u| ∧ 2*|(m:ℝ)| ≤ M*|u| ∧ |x| ≤ 1+|u| := by
  have ht : |x| ≤ |u|+1 := calc
    |x| = |u+ -(u-x)| := congrArg abs (by ring)
    _ ≤ |u|+|-(u-x)| := abs_add_le _ _
    _ ≤ |u|+1 := by rw [abs_neg]; exact add_le_add le_rfl hu
  have ha : 0 ≤ 2*|(m:ℝ)| / M := by positivity
  refine ⟨by linarith,?_,by linarith⟩
  rw [mul_comm M]
  exact (div_le_iff₀ hM).mp (by linarith)

private theorem realKappa_mass_bound {M u : ℝ} (hM : 0 < M) (m : ℤ)
    (hHigh : 2*|(m:ℝ)| ≤ M*|u|) :
    M^2*|u| ≤ |realKappa M (m:ℝ) u| := by
  have hp := mul_le_mul_of_nonneg_left hHigh hM.le
  have ht : 2*M^2*|u| ≤ |realKappa M (m:ℝ) u|+M*|(m:ℝ)| := calc
    _ = |(2*M^2)*u| := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*M^2)]
    _ = |realKappa M (m:ℝ) u+M*(m:ℝ)| := by rw [realKappa,sub_add_cancel]
    _ ≤ _ := by simpa [abs_mul,abs_of_pos hM] using abs_add_le (realKappa M (m:ℝ) u) (M*(m:ℝ))
  nlinarith [mul_nonneg hM.le (abs_nonneg (m:ℝ))]

private theorem far_realFrequencyLog_bound {M u : ℝ} (hM : 0 < M) (m : ℤ)
    (hu : 1 ≤ |u|) (hHigh : 2*|(m:ℝ)| ≤ M*|u|) :
    (realFrequencyLog M m u)^2 ≤ (1+Real.log (1+M⁻¹))^2 := by
  have hκ := (le_mul_of_one_le_right (sq_nonneg M) hu).trans (realKappa_mass_bound hM m hHigh)
  have hκ' : M^2 ≤ |u| * |realKappa M (m:ℝ) u| := hκ.trans
    (le_mul_of_one_le_left (abs_nonneg _) hu)
  have hs := Real.sqrt_le_sqrt hκ'
  rw [Real.sqrt_sq hM.le] at hs
  have hi : (Real.sqrt (|u| * |realKappa M (m:ℝ) u|))⁻¹ ≤ M⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hM hs
  unfold realFrequencyLog
  exact pow_le_pow_left₀
    (add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
    (add_le_add le_rfl (Real.log_le_log (by positivity) (add_le_add le_rfl hi))) 2

set_option maxHeartbeats 1000000 in
/-- At large real frequencies the spatial pairing has a uniform integrable
tail throughout a bounded nonnegative-height strip. The cutoff must be
admissible on the unit upper half-disk centered on the real axis and at
the observation frequency. -/
theorem CauchyEstimates.extendedSpatialPairing_high_real_strip_bound
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (H₀ : ℝ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℤ) (n : ℕ) (u : ℝ), 2+2*|(m:ℝ)| / M ≤ |u| →
      (∀ z ∈ Projection.cap 1,
        8*‖kerrModePotential M m ((u:ℂ)+z)‖ < midpointMargin m n) →
      ∀ η ∈ Icc 0 H₀,
        8*‖kerrModePotential M m (ExtremalKerr.line η u)‖ < midpointMargin m n →
        ‖kerrExtendedSpatialPairing hM m n (L m) ψ (ExtremalKerr.line η u)‖ ≤
          D/(|u|^2*(1+|(m:ℝ)|)^2) := by
  let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
  obtain ⟨C,hC,hReal⟩ := h.realSpatialPairing_decay hM hF 2 hψ hψc
  obtain ⟨B,hB,hUpper⟩ := h.cumulativeSpatialPairing_strip_bound hM hF (max 1 H₀) 2 2 hψ hψc
  let A := C*(1+Real.log (1+M⁻¹))^2+B
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨4*A,by positivity,?_⟩
  intro m n x hx hCap η hη hηAd
  let E := kerrExtendedSpatialPairing hM m n (L m) ψ
  let d := |x|^2*(1+|(m:ℝ)|)^2
  have hx₀ : 0 < |x| := (by positivity : 0 < 2+2*|(m:ℝ)| / M).trans_le hx
  have hd : 0 < d := by dsimp only [d]; positivity
  have hDeno (u : ℝ) (hu : |u-x| ≤ 1) : d ≤ (1+|u|)^2*(1+|(m:ℝ)|)^2 :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (far_real_frequency hM m hx hu).2.2 2) (sq_nonneg _)
  have hArc (ζ : ℂ) (hζ : 0 < ζ.im) (hζH : ζ.im ≤ max 1 H₀) (hX : |ζ.re-x| ≤ 1)
      (hAd : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n) : ζ.im*‖E ζ‖ ≤ A/d := by
    obtain ⟨h1,hHigh,_⟩ := far_real_frequency hM m hx hX
    have hne : ζ.re ≠ 0 := abs_pos.mp (zero_lt_one.trans_le h1)
    obtain ⟨_,hBound⟩ := hUpper m n hζ hζH hne hHigh hAd
    let f := fun y => (Real.exp (-y/2):ℂ)*⟪ψ y,kerrCumulativeResponse hM m n ζ (L m ζ) y⟫_ℂ
    have hn : ‖E ζ‖ ≤ ∫ y, ‖f y‖ := by
      rw [show E ζ = kerrCumulativeSpatialPairing hM m n (L m) ψ ζ from
        h.extendedSpatialPairing_eq_upper hM m n hζ hAd hψ hψc]
      exact norm_integral_le_integral_norm f
    calc
      _ ≤ (ζ.im*|ζ.re|)*‖E ζ‖ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hζ.le h1) (norm_nonneg _)
      _ ≤ B/((1+|ζ.re|)^2*(1+|(m:ℝ)|)^2) :=
        (mul_le_mul_of_nonneg_left hn (by positivity)).trans hBound
      _ ≤ B/d := div_le_div_of_nonneg_left hB hd (hDeno ζ.re hX)
      _ ≤ _ := div_le_div_of_nonneg_right (by dsimp only [A]; exact le_add_of_nonneg_left (by positivity)) hd.le
  by_cases hNear : η ≤ 1/2
  · let v := fun z : ℂ => (x:ℂ)+z
    have hv : Differentiable ℂ v := (differentiable_const _).add differentiable_id
    have him (z : ℂ) : (v z).im = z.im := by simp [v]
    have hX (z : ℂ) (hz : ‖z‖ ≤ 1) : |(v z).re-x| ≤ 1 := by
      have hEq : (v z).re-x = z.re := by simp [v]
      rw [hEq]
      exact (Complex.abs_re_le_norm z).trans hz
    let f := E ∘ v
    let Ω := {ζ : ℂ | 0 < ζ.im} ∩
      {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m n}
    have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
    have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const)
    have hMaps : MapsTo v (Projection.disk 1) Ω := by
      intro z hz
      exact ⟨by change 0 < (v z).im; rw [him]; exact hz.1,hCap z ⟨hz.1.le,hz.2.le⟩⟩
    have hfd : DifferentiableOn ℂ f (Projection.disk 1) := by
      apply ((h.cumulativeSpatialPairing_hol hM m n hΩ (fun _ hz => hz) hψ hψc).comp
        hv.differentiableOn hMaps).congr
      intro z hz
      exact h.extendedSpatialPairing_eq_upper hM m n (hMaps hz).1 (hMaps hz).2 hψ hψc
    have hfc : ContinuousOn f (Projection.cap 1) := by
      apply (h.extendedSpatialPairing_continuousOn hM m n (K := v '' Projection.cap 1) ?_
        hψ hψc).comp hv.continuous.continuousOn (fun z hz => mem_image_of_mem _ hz)
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨by rw [him]; exact hz.1,hCap z hz,fun _ => ?_⟩
      obtain ⟨hu1,hHigh,_⟩ := far_real_frequency hM m hx (hX z hz.2)
      exact ⟨abs_pos.mp (zero_lt_one.trans_le hu1),abs_pos.mp
        ((mul_pos (by positivity : 0 < M^2) (zero_lt_one.trans_le hu1)).trans_le
          (realKappa_mass_bound hM m hHigh))⟩
    have hBC : Projection.BoundaryControl 1 (A/d) f := by
      refine ⟨hfd,hfc,?_,?_⟩
      · intro z hz hnorm
        let u := (v z).re
        have he : (u:ℂ) = v z := Complex.ext (by simp [u]) (by simp [him,hz])
        have hu := hX z hnorm
        obtain ⟨hu1,hHigh,_⟩ := far_real_frequency hM m hx hu
        have hω : u ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hu1)
        have hκ : realKappa M (m:ℝ) u ≠ 0 := abs_pos.mp
          ((mul_pos (by positivity : 0 < M^2) (zero_lt_one.trans_le hu1)).trans_le
            (realKappa_mass_bound hM m hHigh))
        have hAd : 8*‖kerrModePotential M m (u:ℂ)‖ < midpointMargin m n := by
          rw [he]
          exact hCap z ⟨hz.ge,hnorm⟩
        calc
          ‖f z‖ = ‖E (u:ℂ)‖ := congrArg (fun ζ => ‖E ζ‖) he.symm
          _ = ‖kerrRealSpatialPairing hM m n (L m) ψ hω hκ hAd‖ :=
            congrArg norm (h.extendedSpatialPairing_eq_real hM m n hω hκ hAd hψ hψc)
          _ ≤ C*(realFrequencyLog M m u)^2/((1+|u|)^2*(1+|(m:ℝ)|)^2) :=
            hReal m n hω hκ hAd
          _ ≤ (C*(1+Real.log (1+M⁻¹))^2)/d :=
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (far_realFrequencyLog_bound hM m hu1 hHigh) hC)
              (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) hd (hDeno u hu))
          _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) hd.le
      · intro z hz hnorm
        have hi : 0 < (v z).im := by rwa [him]
        have hη' : (v z).im ≤ max 1 H₀ := by
          rw [him]
          exact ((le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hnorm.le)).trans
            (le_max_left _ _)
        simpa only [one_mul,f,Function.comp_apply,him] using
          hArc (v z) hi hη' (hX z hnorm.le) (hCap z ⟨hz.le,hnorm.le⟩)
    let z := (η:ℂ)*I
    have hzIm : z.im = η := by simp [z,mul_im]
    have hzNorm : ‖z‖ = η := by simp [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hη.1]
    have hz₂ : 2*‖z‖ ≤ 1 := by rw [hzNorm]; linarith
    have hh := hBC.estimate zero_lt_one (div_nonneg hA hd.le) (z := z)
      (show 0 ≤ z.im by rw [hzIm]; exact hη.1) hz₂
    exact hh.trans_eq (mul_div_assoc _ _ _).symm
  · have hη₀ : 0 < η := (by norm_num : (0:ℝ) < 1/2).trans (not_le.mp hNear)
    let ζ := ExtremalKerr.line η x
    have hb := hArc ζ (by simpa only [ζ,line_im] using hη₀)
      (by simpa only [ζ,line_im] using hη.2.trans (le_max_right _ _))
      (by simp [ζ]) hηAd
    have hn : (1/2:ℝ)*‖E ζ‖ ≤ A/d := by
      have he : (1/2:ℝ) ≤ ζ.im := by simpa only [ζ,line_im] using (not_le.mp hNear).le
      exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans hb
    have hN : 0 ≤ A/d := div_nonneg hA hd.le
    change ‖E ζ‖ ≤ (4*A)/d
    rw [mul_div_assoc]
    linarith

set_option maxHeartbeats 800000 in
/-- The phase-weighted vertical integrals tend to zero uniformly for endpoints
varying within a bounded nonnegative height interval. -/
theorem CauchyEstimates.extendedSpatialPairing_vertical_zero_varying
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) {H₀ : ℝ} (_hH : 0 ≤ H₀) (t : ℝ) (m : ℤ) (N : ℝ → ℕ)
    {x a b : ℝ → ℝ} (hx : Tendsto (fun R => |x R|) atTop atTop)
    (hHeight : ∀ᶠ R in atTop, a R ∈ Icc 0 H₀ ∧ b R ∈ Icc 0 H₀)
    (hN : ∀ᶠ R : ℝ in atTop,
      ∀ ζ ∈ Complex.reProdIm (Icc (x R-1) (x R+1)) (Icc 0 (max 1 H₀)),
        8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R))
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    Tendsto (fun R => ∫ η in a R..b R, oscillate t (ExtremalKerr.line η (x R))*
      kerrExtendedSpatialPairing hM m (N R) L ψ (ExtremalKerr.line η (x R))) atTop (𝓝 0) := by
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  obtain ⟨D,hD,hStrip⟩ := h.extendedSpatialPairing_high_real_strip_bound hM hF H₀ hψ hψc
  let A := Real.exp (|t| * H₀)*(D/(1+|(m:ℝ)|)^2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hInv : Tendsto (fun R => |x R|⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero.comp hx
  have hDecay : Tendsto (fun R => (A*(|x R|⁻¹)^2)*H₀) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] using
      ((hInv.pow 2).const_mul A).mul_const H₀
  apply squeeze_zero_norm' _ hDecay
  filter_upwards [hx.eventually (eventually_ge_atTop (2+2*|(m:ℝ)| / M)),hHeight,hN] with R hR hAR hNR
  let V := fun η => oscillate t (ExtremalKerr.line η (x R))*
    kerrExtendedSpatialPairing hM m (N R) L ψ (ExtremalKerr.line η (x R))
  have hLen : |b R-a R| ≤ H₀ := abs_le.mpr
    ⟨by linarith [hAR.1.2,hAR.2.1],by linarith [hAR.2.2,hAR.1.1]⟩
  have hCap (z : ℂ) (hz : z ∈ Projection.cap 1) :
      8*‖kerrModePotential M m ((x R:ℂ)+z)‖ < midpointMargin m (N R) := by
    apply hNR
    have hRe := abs_le.mp ((Complex.abs_re_le_norm z).trans hz.2)
    have hIm := (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hz.2)
    apply Complex.mem_reProdIm.mpr
    simp only [add_re,add_im,ofReal_re,ofReal_im,zero_add,mem_Icc]
    exact ⟨⟨by linarith [hRe.1],by linarith [hRe.2]⟩,hz.1,hIm.trans (le_max_left _ _)⟩
  have hV (η : ℝ) (hη : η ∈ uIoc (a R) (b R)) : ‖V η‖ ≤ A*(|x R|⁻¹)^2 := by
    have hη₀ : 0 ≤ η := (le_min hAR.1.1 hAR.2.1).trans hη.1.le
    have hηH : η ≤ H₀ := hη.2.trans (max_le hAR.1.2 hAR.2.2)
    let ζ := ExtremalKerr.line η (x R)
    have hζ : ζ ∈ Complex.reProdIm (Icc (x R-1) (x R+1)) (Icc 0 (max 1 H₀)) := by
      apply Complex.mem_reProdIm.mpr
      simpa only [ζ,line_re,line_im] using (show x R ∈ Icc (x R-1) (x R+1) ∧
        η ∈ Icc 0 (max 1 H₀) from ⟨⟨by linarith,by linarith⟩,⟨hη₀,hηH.trans (le_max_right _ _)⟩⟩)
    have hPair := hStrip m (N R) (x R) hR hCap η ⟨hη₀,hηH⟩ (hNR ζ hζ)
    have hPhase : ‖oscillate t ζ‖ ≤ Real.exp (|t| * H₀) := by
      change ‖oscillate t (ExtremalKerr.line η (x R))‖ ≤ _
      rw [oscillate_norm]
      exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self t) hηH hη₀ (abs_nonneg _))
    change ‖oscillate t ζ*kerrExtendedSpatialPairing hM m (N R) L ψ ζ‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul hPhase hPair (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    dsimp only [A]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hV).trans
    (mul_le_mul_of_nonneg_left hLen (by positivity))

/-- The phase-weighted vertical integrals vanish even when the lower
endpoint is on the real axis, for any sequence of common admissible
cutoffs on the indicated neighborhoods of the vertical segments. -/
theorem CauchyEstimates.extendedSpatialPairing_vertical_zero
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ)
    (m : ℤ) (N : ℝ → ℕ) {x : ℝ → ℝ} (hx : Tendsto (fun R => |x R|) atTop atTop)
    (hN : ∀ᶠ R : ℝ in atTop,
      ∀ ζ ∈ Complex.reProdIm (Icc (x R-1) (x R+1)) (Icc 0 (max 1 (max a b))),
        8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R))
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    Tendsto (fun R => ∫ η in a..b, oscillate t (ExtremalKerr.line η (x R))*
      kerrExtendedSpatialPairing hM m (N R) L ψ (ExtremalKerr.line η (x R))) atTop (𝓝 0) :=
  h.extendedSpatialPairing_vertical_zero_varying hM hF (ha.trans (le_max_left a b)) t m N hx
    (a := fun _ => a) (b := fun _ => b)
    (Eventually.of_forall fun _ => ⟨⟨ha,le_max_left a b⟩,⟨hb,le_max_right a b⟩⟩) hN hψ hψc

end
end ExtremalKerr

