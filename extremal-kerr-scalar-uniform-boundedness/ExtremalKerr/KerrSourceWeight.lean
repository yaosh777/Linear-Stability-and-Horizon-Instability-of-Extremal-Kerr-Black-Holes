import ExtremalKerr.KerrModeForcing
import ExtremalKerr.Reduction

/-! The transformed cutoff source is square integrable up to the horizon in the radial weight. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Set MeasureTheory Chart AngularSpectral Radial.Entire
open scoped Topology
attribute [local instance] positivePeriod

/-- The switched source vanishes beyond the outer edge of the switching
cylinder at each positive time in the switching interval. -/
theorem CauchyEstimates.source_exterior_zero
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) {t r θ : ℝ}
    (ht' : 0 < t) (htb : t ≤ b) (hr : M < r) (hθ : θ ∈ Ioo 0 Real.pi)
    (hout : R₀+v*b < r) (a : ℝ) : lift (J 0) t r θ a = 0 := by
  have hr₁ : R₀+v*t < r := by
    linarith [mul_le_mul_of_nonneg_left htb h.slices.speed]
  have htOpen : ∀ᶠ τ in 𝓝 t, R₀+v*τ < r :=
    (isOpen_lt (continuous_const.add (continuous_const.mul continuous_id)) continuous_const).mem_nhds hr₁
  have hT : (fun τ => Chart.lift F τ r θ a) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht',htOpen] with τ hτ hτr
    rw [Chart.lift,h.slices.front τ hτ.le r hr hτr θ (Ioo_subset_Icc_self hθ)]
    rfl
  have hR : (fun u => Chart.lift F t u θ a) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hr,Ioi_mem_nhds hr₁] with u hu hur
    rw [Chart.lift,h.slices.front t ht'.le u hu hur θ (Ioo_subset_Icc_self hθ)]
    rfl
  rw [h.components.values 0 t r θ a ht' hr hθ]
  exact source_field_zero hT hR

private theorem CauchyEstimates.compactRhs_exterior_zero
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (s : ℝ) {r θ : ℝ}
    (hr : M < r) (hθ : θ ∈ Ioo 0 Real.pi) (hout : R₀+v*b < r) (a : ℝ) :
    compactRhs b s J r θ a = 0 := by
  unfold compactRhs
  apply integral_eq_zero_of_ae
  have hne : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 b)), t ≠ 0 :=
    ae_restrict_of_ae (volume.ae_ne (0:ℝ))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,hne] with t ht ht₀
  have ht' : 0 < t := lt_of_le_of_ne ht.1 ht₀.symm
  have h0 := h.source_exterior_zero ht' ht.2 hr hθ hout a
  simp only [damp,atSpace,h0,mul_zero,Pi.zero_apply]

/-- The transformed source vanishes past the outer front of the switching cylinder. -/
theorem CauchyEstimates.logarithmicSource_exterior_zero
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (s : ℝ) (m : ℤ) (y : ℝ)
    (hout : R₀+v*b < M+Real.exp y) :
    logarithmicSourceCoefficients M b s (h.components.continuous 0) m y = 0 := by
  let f := logarithmicModeSource M b s J m
  let hf := logarithmicModeSource_continuous M b s (h.components.continuous 0) m
  apply (polarFourier m).symm.injective
  apply Lp.ext
  filter_upwards [polarCoefficients_polarCurve_ae m hf y,polarArea_ae_polarInterval,
    Lp.coeFn_zero ℂ (2:ENNReal) polarArea] with θ hRep hθ h0
  change (polarFourier m).symm (polarCoefficients m (polarCurve hf y)) θ =
    ((polarFourier m).symm 0 : ℝ → ℂ) θ
  rw [map_zero,h0,hRep]
  change logarithmicModeSource M b s J m y θ = 0
  have hz : compactRhs b s J (M+Real.exp y) θ = 0 :=
    funext (h.compactRhs_exterior_zero s (lt_add_of_pos_right M (Real.exp_pos y)) hθ hout)
  rw [logarithmicModeSource,stationaryModeSource,hz,chartMode,fourierCoeffOn_eq_integral]
  simp

/-- The cutoff source has a finite radial weighted square integral even
when its support meets the event horizon. The radial phase is canceled by
the future-slice weight in this estimate. -/
theorem CauchyEstimates.logarithmicSource_weighted
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (s : ℝ) (m : ℤ) :
    Integrable (fun y => ‖(kerrAxisWeight M s y:ℂ) •
      logarithmicSourceCoefficients M b s (h.components.continuous 0) m y‖^2) := by
  let ζ : ℂ := (s:ℂ)*I
  let T := kerrRadialFactor M (m:ℝ) ζ
  let H₀ := stationaryModeSource b s J m
  let hH := stationaryModeSource_continuous (h.components.continuous 0) b s m
  let Q := fun r => polarCoefficients m (polarCurve hH r)
  let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
  have hQ : Continuous Q := (polarCoefficients m).continuous.comp (polarCurve hH).continuous
  have hL (y : ℝ) : L y = T y • Q (M+Real.exp y) := by
    change polarCoefficients m
        (polarCurve (logarithmicModeSource_continuous M b s (h.components.continuous 0) m) y) = _
    rw [show polarCurve (logarithmicModeSource_continuous M b s (h.components.continuous 0) m) y =
        T y • polarCurve hH (M+Real.exp y) by ext θ; rfl,map_smul]
  have hIm : ζ.im = s := by simp [ζ,mul_im]
  let X := max 1 (R₀+v*b-M+1)
  let g := fun x => (M+x)^2*‖Q (M+x)‖^2
  have hg : Continuous g := ((continuous_const.add continuous_id).pow 2).mul
    ((hQ.comp (continuous_const.add continuous_id)).norm.pow 2)
  have hzero (x : ℝ) (hx : X < x) : g x = 0 := by
    have hx₀ : 0 < x := (zero_lt_one.trans_le (le_max_left _ _)).trans hx
    have htail : R₀+v*b < M+Real.exp (Real.log x) := by
      rw [Real.exp_log hx₀]
      linarith [le_max_right 1 (R₀+v*b-M+1)]
    have hz := h.logarithmicSource_exterior_zero s m (Real.log x) htail
    have hq := (smul_eq_zero.mp ((hL _).symm.trans hz)).resolve_left (Complex.exp_ne_zero _)
    have hq' : Q (M+x) = 0 := by simpa only [Real.exp_log hx₀] using hq
    simp only [g,hq',norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  have hInt : IntegrableOn g (Ioi 0) := by
    have hi := (integrable_indicator_iff measurableSet_Icc).mpr
      (hg.continuousOn.integrableOn_compact (μ := volume) (K := Icc 0 X) isCompact_Icc)
    apply hi.integrableOn.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))]
      with x hx
    change (Icc 0 X).indicator g x = g x
    by_cases hxX : x ≤ X
    · exact indicator_of_mem (show x ∈ Icc (0:ℝ) X from ⟨le_of_lt hx,hxX⟩) _
    · rw [indicator_of_notMem (fun hx' : x ∈ Icc 0 X => hxX hx'.2),hzero x (lt_of_not_ge hxX)]
  have heq (y : ℝ) : ‖(kerrAxisWeight M s y:ℂ) • L y‖^2 = Real.exp y*g (Real.exp y) := by
    rw [hL,smul_smul,norm_smul,← hIm,kerrRadialFactor_weighted_norm hM,
      mul_pow,mul_pow,pow_two (Real.exp (y/2)),← Real.exp_add,show y/2+y/2=y by ring]
    unfold g
    ring
  change Integrable (fun y => ‖(kerrAxisWeight M s y:ℂ) • L y‖^2)
  simp_rw [heq]
  exact (integrable_comp_exp g).mpr hInt

end
end ExtremalKerr
