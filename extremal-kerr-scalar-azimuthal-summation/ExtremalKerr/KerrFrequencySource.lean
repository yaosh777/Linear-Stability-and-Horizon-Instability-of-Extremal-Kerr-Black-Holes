import ExtremalKerr.KerrSourceWeight
import ExtremalKerr.CompactRadialIntegral

/-! The switched Kerr source as a holomorphic angular-valued frequency moment. -/

namespace ExtremalKerr.Chart
noncomputable section
open Complex Filter MeasureTheory Metric Set AngularSpectral Radial Radial.Entire
open scoped Topology
attribute [local instance] positivePeriod

private theorem differentiable_compactMoment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → ℝ → E} (hC : Continuous (fun p : ℂ × ℝ => f p.1 p.2))
    (hD : ∀ t, Differentiable ℂ (f · t)) (a b : ℝ) :
    Differentiable ℂ (fun ζ => ∫ t in Icc a b, f ζ t) := by
  intro ζ
  have h := compactRadialIntegral_hol (isCompact_closedBall ζ 1) isOpen_ball ball_subset_closedBall
    (a := a) (b := b) (F := f) hC.continuousOn (fun t _ => (hD t).differentiableOn)
  exact (h ζ (mem_ball_self zero_lt_one)).differentiableAt (ball_mem_nhds ζ zero_lt_one)

private def frequencyPolarIntegrand {J : Fin 7 → Field} (hJ : Joint (J 0))
    (m : ℤ) (ζ : ℂ) (r t : ℝ) : C(PolarInterval, ℂ) :=
  Complex.exp (I*ζ*(t:ℂ)) • azimuthPolar hJ m (t,r)

private def frequencyPolarMoment {J : Fin 7 → Field} (b : ℝ) (hJ : Joint (J 0))
    (m : ℤ) (ζ : ℂ) (r : ℝ) : C(PolarInterval, ℂ) :=
  ∫ t in Icc 0 b, frequencyPolarIntegrand hJ m ζ r t

private theorem frequencyPolarIntegrand_continuous {J : Fin 7 → Field}
    (hJ : Joint (J 0)) (m : ℤ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ => frequencyPolarIntegrand hJ m p.1.1 p.1.2 p.2) := by
  have hP : Continuous (fun p : (ℂ × ℝ) × ℝ => azimuthPolar hJ m (p.2,p.1.2)) :=
    (azimuthPolar hJ m).continuous.comp (continuous_snd.prodMk continuous_fst.snd)
  unfold frequencyPolarIntegrand
  fun_prop

private theorem frequencyPolarMoment_continuous {J : Fin 7 → Field} (b : ℝ)
    (hJ : Joint (J 0)) (m : ℤ) :
    Continuous (fun p : ℂ × ℝ => frequencyPolarMoment b hJ m p.1 p.2) :=
  continuous_parametric_integral_of_continuous (frequencyPolarIntegrand_continuous hJ m) isCompact_Icc

private theorem frequencyPolarMoment_hol {J : Fin 7 → Field} (b : ℝ)
    (hJ : Joint (J 0)) (m : ℤ) (r : ℝ) :
    Differentiable ℂ (fun ζ => frequencyPolarMoment b hJ m ζ r) := by
  apply differentiable_compactMoment
  · let e := fun p : ℂ × ℝ => ((p.1,r),p.2)
    have he : Continuous e := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    exact (frequencyPolarIntegrand_continuous hJ m).comp he
  · intro t
    unfold frequencyPolarIntegrand
    exact (by fun_prop : Differentiable ℂ (fun ζ => Complex.exp (I*ζ*(t:ℂ)))).smul_const _

set_option maxHeartbeats 650000 in
private theorem frequencyPolarMoment_apply {J : Fin 7 → Field} (b : ℝ)
    (hJ : Joint (J 0)) (m : ℤ) (ζ : ℂ) (r : ℝ) (θ : PolarInterval) :
    frequencyPolarMoment b hJ m ζ r θ =
      chartMode m (fun a => ∫ t in Icc 0 b, Complex.exp (I*ζ*(t:ℂ)) * lift (J 0) t r θ a) := by
  let f : ℝ → RingField := fun t => Complex.exp (I*ζ*(t:ℂ)) • J 0 t r θ
  let g := ∫ t in Icc 0 b, f t
  have hf : Continuous f := by
    let p := fun t : ℝ => (t,r,(θ:ℝ))
    have hp : Continuous p := continuous_id.prodMk (continuous_const.prodMk continuous_const)
    have hJ' : Continuous (fun t => J 0 t r θ) := hJ.comp hp
    exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (I*ζ*(t:ℂ)))).smul hJ'
  have hF : IntegrableOn f (Icc 0 b) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hEq : periodicLift g =
      (fun a => ∫ t in Icc 0 b, Complex.exp (I*ζ*(t:ℂ)) * lift (J 0) t r θ a) := by
    funext a
    change g (a : Azimuth) = _
    exact ContinuousMap.integral_apply hF (a : Azimuth)
  let e := fun t : ℝ => ((ζ,r),t)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hC : Continuous ((fun p : (ℂ × ℝ) × ℝ => frequencyPolarIntegrand hJ m p.1.1 p.1.2 p.2) ∘ e) :=
    (frequencyPolarIntegrand_continuous hJ m).comp he
  have hInt : IntegrableOn (frequencyPolarIntegrand hJ m ζ r) (Icc 0 b) :=
    hC.continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ = ∫ t in Icc 0 b, frequencyPolarIntegrand hJ m ζ r t θ := ContinuousMap.integral_apply hInt θ
    _ = ∫ t in Icc 0 b, coeffCLM m (f t) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      change frequencyPolarIntegrand hJ m ζ r t θ = coeffCLM m (f t)
      rw [frequencyPolarIntegrand,ContinuousMap.smul_apply,azimuthPolar_apply]
      exact (map_smul (coeffCLM m) (Complex.exp (I*ζ*(t:ℂ))) (J 0 t r θ)).symm
    _ = coeffCLM m g := (coeffCLM m).integral_comp_comm hF
    _ = _ := (chartMode_periodicLift m g).symm.trans (congrArg (chartMode m) hEq)

/-- The source in the logarithmic radial equation at a complex frequency. -/
def logarithmicFrequencySource (M b : ℝ) {J : Fin 7 → Field}
    (hJ : Joint (J 0)) (m : ℤ) (ζ : ℂ) (x : ℝ) : AngularCoefficients :=
  kerrRadialFactor M (m:ℝ) ζ x • polarCoefficients m
    (frequencyPolarMoment b hJ m ζ (M+Real.exp x))

theorem logarithmicFrequencySource_continuous (M b : ℝ) {J : Fin 7 → Field}
    (hJ : Joint (J 0)) (m : ℤ) :
    Continuous (fun p : ℂ × ℝ => logarithmicFrequencySource M b hJ m p.1 p.2) := by
  unfold logarithmicFrequencySource
  have hf : Continuous (fun p : ℂ × ℝ => kerrRadialFactor M (m:ℝ) p.1 p.2) := by
    unfold kerrRadialFactor kappa
    fun_prop
  let e := fun p : ℂ × ℝ => (p.1,M+Real.exp p.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_const.add (Real.continuous_exp.comp continuous_snd))
  have hQ : Continuous (fun p : ℂ × ℝ =>
      polarCoefficients m (frequencyPolarMoment b hJ m (e p).1 (e p).2)) :=
    (polarCoefficients m).continuous.comp ((frequencyPolarMoment_continuous b hJ m).comp he)
  exact hf.smul hQ

theorem logarithmicFrequencySource_hol (M b : ℝ) {J : Fin 7 → Field}
    (hJ : Joint (J 0)) (m : ℤ) (y : ℝ) :
    Differentiable ℂ (fun ζ => logarithmicFrequencySource M b hJ m ζ y) := by
  unfold logarithmicFrequencySource
  have hf : Differentiable ℂ (fun ζ => kerrRadialFactor M (m:ℝ) ζ y) := by
    unfold kerrRadialFactor kappa
    fun_prop
  exact hf.smul ((polarCoefficients m).differentiable.comp (frequencyPolarMoment_hol b hJ m _))

theorem logarithmicFrequencySource_imaginaryAxis (M b s : ℝ) {J : Fin 7 → Field}
    (hJ : Joint (J 0)) (m : ℤ) :
    logarithmicFrequencySource M b hJ m ((s:ℂ)*I) = logarithmicSourceCoefficients M b s hJ m := by
  funext y
  unfold logarithmicFrequencySource logarithmicSourceCoefficients
  rw [← (polarCoefficients m).map_smul]
  congr 1
  ext θ
  rw [ContinuousMap.smul_apply,frequencyPolarMoment_apply,polarCurve_apply]
  unfold logarithmicModeSource stationaryModeSource
  rw [smul_eq_mul]
  congr 1
  apply congrArg (chartMode m)
  funext a
  unfold compactRhs damp atSpace
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  have h : I*((s:ℂ)*I)*(t:ℂ) = ((-s*t:ℝ):ℂ) := by
    calc
      _ = (s:ℂ)*I^2*(t:ℂ) := by ring
      _ = _ := by rw [I_sq]; push_cast; ring
  change Complex.exp (I*((s:ℂ)*I)*(t:ℂ)) * _ = (Real.exp (-s*t):ℂ) * _
  rw [h,← Complex.ofReal_exp]


end
end ExtremalKerr.Chart

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Metric Set AngularSpectral Radial.Entire Chart
open scoped Topology
attribute [local instance] positivePeriod

theorem CauchyEstimates.logarithmicFrequencySource_exterior_zero
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (ζ : ℂ) (m : ℤ) (x : ℝ)
    (hx : R₀+v*b < M+Real.exp x) :
    logarithmicFrequencySource M b (h.components.continuous 0) m ζ x = 0 := by
  unfold logarithmicFrequencySource
  suffices h0 : polarCoefficients m
      (frequencyPolarMoment b (h.components.continuous 0) m ζ (M+Real.exp x)) = 0 by rw [h0,smul_zero]
  apply (polarFourier m).symm.injective
  apply Lp.ext
  filter_upwards [polarCoefficients_ae m
      (frequencyPolarMoment b (h.components.continuous 0) m ζ (M+Real.exp x)),
    polarArea_ae_polarInterval,Lp.coeFn_zero ℂ (2:ENNReal) polarArea] with θ hRep hθ h0
  obtain ⟨p,hp⟩ := hRep
  rw [map_zero,h0,hp,frequencyPolarMoment_apply]
  have hF : (fun a => ∫ t in Icc 0 b, Complex.exp (I*ζ*(t:ℂ)) * lift (J 0) t (M+Real.exp x) θ a)
      = fun _ => 0 := by
    funext a
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := b)),
      ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with t ht ht₀
    rw [h.source_exterior_zero (lt_of_le_of_ne ht.1 ht₀.symm) ht.2
      (lt_add_of_pos_right _ (Real.exp_pos x)) hθ hx a,mul_zero]
    rfl
  rw [hF]
  simp [chartMode,fourierCoeffOn_eq_integral]

set_option maxHeartbeats 750000 in
theorem CauchyEstimates.logarithmicFrequencySource_weighted_majorant
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ)
    {K : Set ℂ} (hK : IsCompact K) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ Y C : ℝ, 0 ≤ C ∧
      (∀ ζ ∈ K, ∀ x > Y, L ζ x = 0) ∧
      ∀ ζ ∈ K, ∀ x ≤ Y, ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖ ≤ C*Real.exp (x/2) := by
  let X := max 1 (R₀+v*b-M+1)
  let Y := Real.log X
  have hX : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let Q := fun p : ℂ × ℝ => polarCoefficients m (frequencyPolarMoment b (h.components.continuous 0) m p.1 p.2)
  have hQ : Continuous Q := (polarCoefficients m).continuous.comp (frequencyPolarMoment_continuous b _ m)
  have hS (ζ : ℂ) (x : ℝ) (hx : Y < x) : L ζ x = 0 := by
    have hE := Real.exp_lt_exp.mpr hx
    change Real.exp (Real.log X) < Real.exp x at hE
    rw [Real.exp_log hX] at hE
    exact h.logarithmicFrequencySource_exterior_zero ζ m x (by linarith [le_max_right 1 (R₀+v*b-M+1)])
  obtain ⟨D,hD⟩ := (hK.prod (isCompact_Icc (a := M) (b := M+Real.exp Y))).exists_bound_of_continuousOn
    hQ.continuousOn
  let C := (M+Real.exp Y)*max 0 D
  have hC : 0 ≤ C := by positivity
  have hWt (ζ : ℂ) (hζ : ζ ∈ K) (x : ℝ) (hx : x ≤ Y) :
      ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖ ≤ C*Real.exp (x/2) := by
    have hx₁ : M+Real.exp x ≤ M+Real.exp Y := add_le_add_right (Real.exp_le_exp.mpr hx) M
    have hq : ‖Q (ζ,M+Real.exp x)‖ ≤ max 0 D :=
      (hD (ζ,M+Real.exp x) ⟨hζ,(le_add_of_nonneg_right (Real.exp_pos _).le),hx₁⟩).trans (le_max_right _ _)
    change ‖(kerrAxisWeight M ζ.im x:ℂ) • (kerrRadialFactor M (m:ℝ) ζ x • Q (ζ,M+Real.exp x))‖ ≤ _
    rw [smul_smul,norm_smul,kerrRadialFactor_weighted_norm hM]
    calc
      _ ≤ ((M+Real.exp Y)*Real.exp (x/2))*max 0 D :=
        mul_le_mul (mul_le_mul_of_nonneg_right hx₁ (Real.exp_pos _).le) hq (norm_nonneg _) (by positivity)
      _ = _ := by unfold C; ring
  exact ⟨Y,C,hC,fun ζ _ x hx => hS ζ x hx,hWt⟩

set_option maxHeartbeats 500000 in
/-- On compact frequency sets the actual source has a common outer support
radius, a uniform weighted bound, and a weighted square integral. -/
theorem CauchyEstimates.logarithmicFrequencySource_bounds
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ)
    {K : Set ℂ} (hK : IsCompact K) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ Y B : ℝ, 0 ≤ B ∧
      (∀ ζ ∈ K, ∀ x > Y, L ζ x = 0) ∧
      (∀ ζ ∈ K, ∀ x, ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖ ≤ B) ∧
      ∀ ζ ∈ K, Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖^2) := by
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  obtain ⟨Y,C,hC,hS,hWt⟩ := h.logarithmicFrequencySource_weighted_majorant hM m hK
  change (∀ ζ ∈ K, ∀ x > Y, L ζ x = 0) at hS
  change (∀ ζ ∈ K, ∀ x ≤ Y, ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖ ≤ C*Real.exp (x/2)) at hWt
  refine ⟨Y,C*Real.exp (Y/2),by positivity,hS,?_,?_⟩
  · intro ζ hζ x
    change ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖ ≤ C*Real.exp (Y/2)
    by_cases hx : x ≤ Y
    · exact (hWt ζ hζ x hx).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC)
    · rw [hS ζ hζ x (lt_of_not_ge hx),smul_zero,norm_zero]
      positivity
  · intro ζ hζ
    change Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖^2)
    have hi : IntegrableOn Real.exp (Iic Y) := by
      simpa only [one_mul] using integrableOn_exp_mul_Iic (a := 1) zero_lt_one Y
    have hMaj : Integrable ((Iic Y).indicator (fun x => C^2 * Real.exp x)) :=
      (integrable_indicator_iff measurableSet_Iic).mpr (hi.const_mul _)
    have hw : Continuous (fun x => (kerrAxisWeight M ζ.im x:ℂ)) := by
      unfold kerrAxisWeight
      fun_prop
    let e := fun x : ℝ => (ζ,x)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hLC : Continuous (fun p : ℂ × ℝ => L p.1 p.2) :=
      logarithmicFrequencySource_continuous M b (h.components.continuous 0) m
    have hLc : Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e) := hLC.comp he
    have hMc : Continuous (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖^2) :=
      ((hw.smul hLc).norm.pow 2)
    refine hMaj.mono' hMc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ≤ Y
    · rw [indicator_of_mem (show x ∈ Iic Y from hx)]
      have hExp : Real.exp (x/2)^2 = Real.exp x := by
        rw [pow_two,← Real.exp_add,show x/2+x/2 = x by ring]
      have he := pow_le_pow_left₀ (norm_nonneg _) (hWt ζ hζ x hx) 2
      simpa only [mul_pow,hExp] using he
    · rw [indicator_of_notMem (show x ∉ Iic Y from hx),hS ζ hζ x (lt_of_not_ge hx),
        smul_zero,norm_zero]
      norm_num

set_option maxHeartbeats 550000 in
/-- The switched logarithmic source at a real frequency is integrable in
logarithmic radius, including sources reaching the horizon. -/
theorem CauchyEstimates.logarithmicFrequencySource_real_integrable
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (ω : ℝ) :
    Integrable (logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)) := by
  let z : ℂ := (ω:ℂ)
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m z
  let Q := fun r => polarCoefficients m (frequencyPolarMoment b (h.components.continuous 0) m z r)
  let e := fun r : ℝ => (z,r)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hMoment := (frequencyPolarMoment_continuous b (h.components.continuous 0) m).comp he
  have hQ : Continuous Q := (polarCoefficients m).continuous.comp hMoment
  have hL : Continuous ((fun p : ℂ × ℝ =>
      logarithmicFrequencySource M b (h.components.continuous 0) m p.1 p.2) ∘ e) :=
    (logarithmicFrequencySource_continuous M b (h.components.continuous 0) m).comp he
  obtain ⟨Y,_,_,hY,_,_⟩ := h.logarithmicFrequencySource_bounds hM m
    (isCompact_singleton (x := z))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := M) (b := M+Real.exp Y)).exists_bound_of_continuousOn hQ.continuousOn
  have hExp : IntegrableOn (fun x => Real.exp (x/2)) (Iic Y) := by
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm ((2:ℝ)⁻¹)] using
      integrableOn_exp_mul_Iic (a := (1:ℝ)/2) (by norm_num) Y
  let g := (Iic Y).indicator (fun x => max 0 D*Real.exp (x/2))
  have hInt : Integrable g :=
    (integrable_indicator_iff measurableSet_Iic).mpr (hExp.const_mul _)
  change Integrable L
  apply hInt.mono' hL.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖L x‖ ≤ g x
  by_cases hx : x ≤ Y
  · have hx₁ : M+Real.exp x ≤ M+Real.exp Y := add_le_add le_rfl (Real.exp_le_exp.mpr hx)
    have hA : 0 < M+Real.exp x := add_pos hM (Real.exp_pos _)
    have hw : kerrAxisWeight M z.im x = M+Real.exp x := by simp [kerrAxisWeight,z]
    have hNorm := kerrRadialFactor_weighted_norm hM (m:ℝ) z x
    rw [hw,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA.le] at hNorm
    have hRad : ‖kerrRadialFactor M (m:ℝ) z x‖ = Real.exp (x/2) :=
      mul_left_cancel₀ hA.ne' hNorm
    rw [show g x = max 0 D*Real.exp (x/2) from indicator_of_mem (show x ∈ Iic Y from hx) _]
    change ‖kerrRadialFactor M (m:ℝ) z x • Q (M+Real.exp x)‖ ≤ _
    rw [norm_smul,hRad,mul_comm (Real.exp (x/2))]
    exact mul_le_mul_of_nonneg_right ((hD (M+Real.exp x) ⟨le_add_of_nonneg_right (Real.exp_pos _).le,hx₁⟩).trans
      (le_max_right _ _)) (Real.exp_pos _).le
  · rw [show L x = 0 from hY z (mem_singleton _) x (lt_of_not_ge hx),norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _

end
end ExtremalKerr
