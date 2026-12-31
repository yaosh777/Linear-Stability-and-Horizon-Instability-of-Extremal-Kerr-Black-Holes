import ExtremalKerr.KerrRealProfileInversion
import ExtremalKerr.KerrPolarPairing
import ExtremalKerr.KerrExteriorThresholds

/-! Time-uniform bounds in the closed exterior of extremal Kerr. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Metric Set AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace Real
attribute [local instance] positivePeriod kerrPolarAreaFinite

set_option maxHeartbeats 1700000 in
/-- An integrable majorant of the normalized real profiles bounds the actual
switched azimuthal modes through the tested inverse Fourier transform. -/
theorem CauchyEstimates.switchedAzimuthPolar_bound_of_real_profile
        {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    {U : ℤ → ℝ → ℝ → AngularCoefficients}
    (hDom : ∀ m ω y, SphericalDomain m (U m ω y)) (hInv : h.RealProfileInversion U)
    {w : ℤ → ℝ → ℝ} (hWeightI : ∀ m, Integrable (w m))
    (hFreq : ∀ (m : ℤ) (ω y : ℝ),
      (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤ w m ω) :
    ∀ (m : ℤ) (t r : ℝ), M < r →
      r*‖timeCutoff t • azimuthPolar h.cont m (t,r)‖ ≤ (2*π:ℝ)⁻¹*(∫ ω, w m ω) := by
  let k := (2*π:ℝ)⁻¹
  let W := fun m => k*(∫ ω, w m ω)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let radius := fun y => M+Real.exp y
  have hR : Continuous radius := continuous_const.add Real.continuous_exp
  have hR₀ (y : ℝ) : 0 < radius y := add_pos hM (Real.exp_pos y)
  have hTest (m : ℤ) (d : ℝ) (b : C(PolarInterval,ℂ)) (ρ : ℝ → ℝ)
      (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hρ₀ : ∀ y, 0 ≤ ρ y) :
      ‖∫ y, (ρ y:ℂ)*((radius y:ℂ)*kerrSpatialCauchyKernel M h.cont timeCutoff m
        (fun _ => polarCoefficients m b) d y)‖ ≤
        ((∫ θ, ‖b (clampPolar θ)‖ ∂polarArea)*W m)*(∫ y, ρ y) := by
    let q := polarCoefficients m b
    let L := ∫ θ, ‖b (clampPolar θ)‖ ∂polarArea
    have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
    let f := fun y => ρ y*radius y
    let ψ := fun y => (f y:ℂ) • q
    have hψ : Continuous ψ :=
      (Complex.continuous_ofReal.comp (hρ.mul hR)).smul continuous_const
    have hψc : HasCompactSupport ψ := by
      have hSub : Function.support ψ ⊆ Function.support ρ := by
        intro y hy hz
        apply hy
        simp [ψ,f,show ρ y = 0 from hz]
      exact IsCompact.of_isClosed_subset hρc isClosed_closure (closure_mono hSub)
    obtain ⟨_,_,_,hFormula⟩ := hInv hψ hψc
    let g := fun ω y => (Real.exp (-y/2):ℂ)*⟪ψ y,U m ω y⟫_ℂ
    let Z := fun ω => ∫ y, g ω y
    have hρI := hρ.integrable_of_hasCompactSupport hρc (μ := volume)
    have hG (ω y : ℝ) : ‖g ω y‖ ≤ ρ y*(L*(w m ω)) := by
      have hf₀ : 0 ≤ f y := mul_nonneg (hρ₀ y) (hR₀ y).le
      calc
        ‖g ω y‖ = ρ y*(radius y*‖(Real.exp (-y/2):ℂ)*⟪q,U m ω y⟫_ℂ‖) := by
          simp only [g,ψ,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,
            Real.norm_of_nonneg hf₀,f]
          ring
        _ ≤ ρ y*(radius y*(L*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (norm_real_response_polar_pairing hM m ω y (hDom m ω y) b) (hR₀ y).le) (hρ₀ y)
        _ = ρ y*(L*(radius y*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFreq m ω y) hL) (hρ₀ y)
    let I := ∫ y, ρ y
    have hZF (ω : ℝ) : ‖Z ω‖ ≤ (I*L)*w m ω := by
      have hZF := norm_integral_le_of_norm_le (hρI.mul_const (L*(w m ω)))
        (Eventually.of_forall (hG ω))
      rw [integral_mul_const] at hZF
      exact hZF.trans_eq (by dsimp only [I]; ring)
    have hF : kerrSpatialCauchySignal M h.cont timeCutoff m ψ d =
        ((2*π:ℝ):ℂ)⁻¹ * ∫ ω, oscillate d (ExtremalKerr.line 0 ω)*Z ω := hFormula m d
    have hTime : (∫ y, (ρ y:ℂ)*((radius y:ℂ)*kerrSpatialCauchyKernel M h.cont timeCutoff m
        (fun _ => q) d y)) = kerrSpatialCauchySignal M h.cont timeCutoff m ψ d := by
      rw [kerrSpatialCauchySignal_radial_test M h.cont timeCutoff m f q d]
      apply integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [f,Complex.ofReal_mul,mul_assoc]
    rw [hTime,hF,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ 2*π by positivity)]
    change k*‖∫ ω, oscillate d (ExtremalKerr.line 0 ω)*Z ω‖ ≤ (L*W m)*I
    have hO (ω : ℝ) : ‖oscillate d (ExtremalKerr.line 0 ω)*Z ω‖ ≤ (I*L)*w m ω := by
      rw [norm_mul,oscillate_norm,mul_zero,Real.exp_zero,one_mul]
      exact hZF ω
    have hi := norm_integral_le_of_norm_le ((hWeightI m).const_mul (I*L))
      (Eventually.of_forall hO)
    rw [integral_const_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi hk).trans_eq (by dsimp only [W]; ring)
  have hPoint (m : ℤ) (d y : ℝ) :
      let t := d+kerrFutureTimeShift M (Real.exp y)
      radius y*‖timeCutoff t • azimuthPolar h.cont m (t,radius y)‖ ≤ W m := by
    let t := d+kerrFutureTimeShift M (Real.exp y)
    let V := timeCutoff t • azimuthPolar h.cont m (t,radius y)
    have hP : ‖(radius y:ℂ) • V‖ ≤ W m := by
      apply polar_profile_norm_le_of_pairings m
      intro b
      let q := polarCoefficients m b
      let L := ∫ θ, ‖b (clampPolar θ)‖ ∂polarArea
      let Q := fun y' => (radius y':ℂ)*kerrSpatialCauchyKernel M h.cont timeCutoff m (fun _ => q) d y'
      have hQc : Continuous Q := (Complex.continuous_ofReal.comp hR).mul
        ((continuous_kerrSpatialCauchyKernel M h.cont cutoff_switch.cont m continuous_const).comp
          (continuous_const.prodMk continuous_id))
      have hQ := norm_le_of_local_test_integrals (μ := volume) isOpen_univ (mem_univ y)
        (fun {_} hε => isOpen_ball.measure_pos volume ⟨y,mem_ball_self hε⟩) hQc (B := L*W m)
        (fun ρ hρ hρc hρ₀ _ => hTest m d b ρ hρ hρc hρ₀)
      change ‖⟪q,polarCoefficients m ((radius y:ℂ) • V)⟫_ℂ‖ ≤ L*W m
      have hPhase : ‖Complex.exp (I*(m:ℂ)*((-M/Real.exp y:ℝ):ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.intCast_im,
          Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]
      rw [map_smul,inner_smul_right,norm_mul]
      change ‖(radius y:ℂ)‖*‖⟪q,polarCoefficients m V⟫_ℂ‖ ≤ L*W m
      have hQe : ‖Q y‖ = ‖(radius y:ℂ)‖*‖⟪q,polarCoefficients m V⟫_ℂ‖ := by
        unfold Q kerrSpatialCauchyKernel
        rw [norm_mul,norm_mul,hPhase,one_mul]
      exact hQe ▸ hQ
    simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (hR₀ y).le,V] using hP
  intro m t r hr
  let y := Real.log (r-M)
  have hrM : 0 < r-M := sub_pos.mpr hr
  have hY : Real.exp y = r-M := Real.exp_log hrM
  have hRy : radius y = r := by dsimp only [radius]; rw [hY]; ring
  let d := t-kerrFutureTimeShift M (Real.exp y)
  have ht : d+kerrFutureTimeShift M (Real.exp y) = t := sub_add_cancel _ _
  simpa only [ht,hRy] using hPoint m d y

/-- The actual switched solution has a time-uniform bound in each azimuthal
mode, with constants summable and uniform over the open exterior. -/
theorem CauchyEstimates.switchedAzimuthPolar_uniform_summable
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) :
    ∃ W : ℤ → ℝ, Summable W ∧ (∀ m, 0 ≤ W m) ∧
      ∀ (m : ℤ) (t r : ℝ), M < r →
        r*‖timeCutoff t • azimuthPolar h.cont m (t,r)‖ ≤ W m := by
  obtain ⟨_,C,U,_,hC,hDom,_,hFreq,hInv⟩ := h.spatialCauchySignal_real_profile_inversion_both_ends hM hF
  obtain ⟨hWeightI,hWeightS⟩ := realClosedFrequencyWeight_integrable_summable hM
  let w := realClosedFrequencyWeight M
  let k := (2*π:ℝ)⁻¹
  let W := fun m => k*(C*∫ ω, w m ω)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨W,(hWeightS.mul_left C).mul_left k,?_,?_⟩
  · intro m
    exact mul_nonneg hk (mul_nonneg hC (integral_nonneg (realClosedFrequencyWeight_nonneg hM m)))
  · intro m t r hr
    have hP := h.switchedAzimuthPolar_bound_of_real_profile hM hDom hInv
      (fun m => (hWeightI m).const_mul C) hFreq m t r hr
    rw [integral_const_mul] at hP
    exact hP

/-- The uniform switched estimate restricted to a fixed exterior collar. -/
theorem CauchyEstimates.switchedAzimuthPolar_exterior_summable
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ℤ → ℝ, Summable W ∧ (∀ m, 0 ≤ W m) ∧
      ∀ (m : ℤ) (t r : ℝ), M+δ ≤ r →
        r*‖timeCutoff t • azimuthPolar h.cont m (t,r)‖ ≤ W m := by
  obtain ⟨W,hW,hW₀,hLate⟩ := h.switchedAzimuthPolar_uniform_summable hM hF
  exact ⟨W,hW,hW₀,fun m t r hr => hLate m t r (by linarith)⟩

set_option maxHeartbeats 950000 in
/-- Sum the switched and short-time mode estimates using the regular radial
trace on the horizon. -/
theorem CauchyEstimates.closed_weighted_bound_of_mode_estimates
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    {W S : ℤ → ℝ} (hW : Summable W) (hS : Summable S) {B : ℝ}
    (hTotal : (∑' m, (W m+S m)) ≤ B)
    (hLate : ∀ (m : ℤ) (t r : ℝ), M < r →
      r*‖timeCutoff t • azimuthPolar h.cont m (t,r)‖ ≤ W m)
    (hEarly : ∀ m (x : Point M), x.r*‖shortPart F timeCutoff m x‖ ≤ S m) :
    AbsoluteBound M F B ∧ ∀ m, modeSup M F m ≤ W m+S m := by
  let b := fun m => W m+S m
  have hb : Summable b := hW.add hS
  have hMbd (m : ℤ) (x : Point M) (hr : M < x.r) : sizeAt F m x ≤ b m := by
    have hr₀ := hM.le.trans x.outside
    let c := coeff (ringAt F x) m
    have hc : c = timeCutoff x.τ*c+shortPart F timeCutoff m x := by
      unfold shortPart c
      ring
    have hP := (timeCutoff x.τ • azimuthPolar h.cont m (x.τ,x.r)).norm_coe_le_norm ⟨x.θ,x.polar⟩
    have hL : x.r*‖timeCutoff x.τ*c‖ ≤ W m := by
      apply (mul_le_mul_of_nonneg_left _ hr₀).trans (hLate m x.τ x.r hr)
      simpa only [ContinuousMap.smul_apply,azimuthPolar_apply,smul_eq_mul,c,ringAt] using hP
    change x.r*‖c‖ ≤ _
    calc
      _ ≤ x.r*(‖timeCutoff x.τ*c‖+‖shortPart F timeCutoff m x‖) :=
        mul_le_mul_of_nonneg_left ((congrArg norm hc).trans_le (norm_add_le _ _)) hr₀
      _ = x.r*‖timeCutoff x.τ*c‖+x.r*‖shortPart F timeCutoff m x‖ := mul_add _ _ _
      _ ≤ b m := add_le_add hL (hEarly m x)
  refine ⟨synthesize hM (h.cont.trace M) hb hTotal hMbd,?_⟩
  exact fun m => ciSup_le (extend_by_trace (h.cont.trace M) (hMbd m))

set_option maxHeartbeats 950000 in
/-- Recombine the azimuthal coefficients and use the regular radial
trace to bound the field on the full closed exterior. -/
theorem CauchyEstimates.closed_weighted_uniform_bound
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) :
    ∃ B : ℝ, 0 ≤ B ∧ AbsoluteBound M F B := by
  obtain ⟨W,hW,hW₀,hLate⟩ := h.switchedAzimuthPolar_uniform_summable hM hF
  obtain ⟨K,hK,hEarly⟩ := h.early.short hM h.switch
  have hS : Summable (shortWeight K) := by
    refine Summable.of_nonneg_of_le (fun m => div_nonneg hK (by positivity)) ?_
      (early_sq_summable.mul_left (2*K))
    intro m
    rw [shortWeight,ExtremalKerr.early,div_pow,one_pow,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (pow_pos (scale_pos m) 2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (scale_sq_le m) hK]
  let b := fun m => W m+shortWeight K m
  have hb₀ (m : ℤ) : 0 ≤ b m := add_nonneg (hW₀ m) (div_nonneg hK (by positivity))
  exact ⟨∑' m, b m,tsum_nonneg hb₀,
    (h.closed_weighted_bound_of_mode_estimates hM hW hS le_rfl hLate hEarly).1⟩

/-- The bound restricted to a region separated from the horizon. -/
theorem CauchyEstimates.exterior_weighted_uniform_bound
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) {δ : ℝ} (_hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : Point M), M+δ ≤ x.r → ∀ φ : Azimuth,
      x.r*‖ringAt F x φ‖ ≤ B := by
  obtain ⟨B,hB,hBound⟩ := h.closed_weighted_uniform_bound hM hF
  exact ⟨B,hB,fun x _ φ => hBound.field_le x φ⟩

/-- Closed-exterior control of a given regular evolution from localized
field and normal-derivative data. -/
theorem scalar_frame_closed_bound
    {M R₀ : ℝ} {F : Field} {f g : Datum} (hM : 0 < M) (hR : M ≤ R₀)
    (hs : Localized M R₀ f g) (hc : Chart.CauchySolution M f g F)
    (hf : Joint F) (hF : FrameSmooth M F) :
    ∃ B : ℝ, 0 ≤ B ∧ AbsoluteBound M F B := by
  obtain ⟨G,H,he⟩ := (hF.growth hM hR hs hc).estimates hM hs hc hf hF.source_spec
  obtain ⟨k,hk⟩ := he.cauchy hM hs hc
  exact hk.closed_weighted_uniform_bound hM hF

/-- For a smooth spacetime extension of the localized Cauchy evolution,
the field is uniformly bounded on the horizon and the exterior. The
azimuthal mode suprema on the closed exterior are summable. -/
theorem Solves.closed_uniform_bound
    {M R₀ : ℝ} {f g : Datum} {u v : Chart.Energy.Frame.Smooth Chart.Energy.Frame.Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hR : M ≤ R₀) (hs : Localized M R₀ f g) :
    ∃ B : ℝ, 0 ≤ B ∧ AbsoluteBound M (Chart.Energy.Frame.Smooth.field u v) B :=
  scalar_frame_closed_bound hM hR hs h.classical (Chart.Energy.Frame.Smooth.joint u v)
    (Chart.Energy.Frame.Smooth.regular u v M)

/-- The fixed-distance exterior supremum is finite for a regular Cauchy
solution with localized field and normal-derivative data. -/
theorem scalar_frame_exterior_bound
    {M R₀ : ℝ} {F : Field} {f g : Datum} (hM : 0 < M) (hR : M ≤ R₀)
    (hs : Localized M R₀ f g) (hc : Chart.CauchySolution M f g F)
    (hf : Joint F) (hF : FrameSmooth M F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ BddAbove (exteriorValues M δ F) ∧
      sSup (exteriorValues M δ F) ≤ B/(M+δ) := by
  obtain ⟨B,hB,hBound⟩ := scalar_frame_closed_bound hM hR hs hc hf hF
  exact ⟨B,hB,hBound.supremum hM hδ⟩

/-- Exterior boundedness for an ordinary smooth spacetime extension of the
solution with localized geometric Cauchy data. No separate spectral
assumption on the initial datum is needed. -/
theorem Solves.exterior_uniform_bound
    {M R₀ : ℝ} {f g : Datum} {u v : Chart.Energy.Frame.Smooth Chart.Energy.Frame.Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hR : M ≤ R₀) (hs : Localized M R₀ f g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ BddAbove (exteriorValues M δ (Chart.Energy.Frame.Smooth.field u v)) ∧
      sSup (exteriorValues M δ (Chart.Energy.Frame.Smooth.field u v)) ≤ B/(M+δ) :=
  scalar_frame_exterior_bound hM hR hs h.classical (Chart.Energy.Frame.Smooth.joint u v)
    (Chart.Energy.Frame.Smooth.regular u v M) hδ

end
end ExtremalKerr

