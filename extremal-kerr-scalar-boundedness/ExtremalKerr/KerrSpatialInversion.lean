import ExtremalKerr.KerrHorizontalLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! Fourier inversion for compactly supported spatial tests of the
switched Cauchy solution, with the change to Boyer–Lindquist time. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Set MeasureTheory AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace Real
attribute [local instance] positivePeriod

def kerrSpatialCauchyKernel {F : Field} (M : ℝ) (hF : Joint F) (χ : ℝ → ℂ)
    (m : ℤ) (ψ : ℝ → AngularCoefficients) (t y : ℝ) : ℂ :=
  let s := t+kerrFutureTimeShift M (Real.exp y)
  Complex.exp (I*(m:ℂ)*((-M/Real.exp y:ℝ):ℂ)) *
    ⟪ψ y,polarCoefficients m (χ s • azimuthPolar hF m (s,M+Real.exp y))⟫_ℂ

/-- The switched Cauchy solution, evaluated in Boyer–Lindquist time and
paired against the radial-angular test in a single azimuthal subspace. -/
def kerrSpatialCauchySignal {F : Field} (M : ℝ) (hF : Joint F) (χ : ℝ → ℂ)
    (m : ℤ) (ψ : ℝ → AngularCoefficients) (t : ℝ) : ℂ :=
  ∫ y, kerrSpatialCauchyKernel M hF χ m ψ t y

/-- A real radial multiplier passes through the first slot of the spatial pairing. -/
theorem kerrSpatialCauchySignal_radial_test {F : Field} (M : ℝ) (hF : Joint F)
    (χ : ℝ → ℂ) (m : ℤ) (ρ : ℝ → ℝ) (q : AngularCoefficients) (d : ℝ) :
    kerrSpatialCauchySignal M hF χ m (fun y => (ρ y:ℂ) • q) d =
      ∫ y, (ρ y:ℂ)*kerrSpatialCauchyKernel M hF χ m (fun _ => q) d y := by
  unfold kerrSpatialCauchySignal
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [kerrSpatialCauchyKernel,inner_smul_left,Complex.conj_ofReal]
  ring

private theorem continuous_kerrTimeShift (M : ℝ) :
    Continuous (fun y : ℝ => kerrFutureTimeShift M (Real.exp y)) := by
  simp only [kerrFutureTimeShift,Real.log_exp]
  exact (continuous_id.const_mul (2*M)).sub
    (continuous_const.div Real.continuous_exp Real.exp_ne_zero)

theorem continuous_kerrSpatialCauchyKernel {F : Field} (M : ℝ) (hF : Joint F)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (m : ℤ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) :
    Continuous (Function.uncurry (kerrSpatialCauchyKernel M hF χ m ψ)) := by
  let s := fun p : ℝ × ℝ => p.1+kerrFutureTimeShift M (Real.exp p.2)
  have hs : Continuous s := continuous_fst.add ((continuous_kerrTimeShift M).comp continuous_snd)
  have hr : Continuous (fun p : ℝ × ℝ => M+Real.exp p.2) :=
    continuous_const.add (Real.continuous_exp.comp continuous_snd)
  have hPhase : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (I*(m:ℂ)*((-M/Real.exp p.2:ℝ):ℂ))) :=
    Complex.continuous_exp.comp ((continuous_ofReal.comp
      (continuous_const.div (Real.continuous_exp.comp continuous_snd)
        (fun _ => Real.exp_ne_zero _))).const_mul (I*(m:ℂ)))
  change Continuous (fun p : ℝ × ℝ => Complex.exp (I*(m:ℂ)*((-M/Real.exp p.2:ℝ):ℂ)) *
    ⟪ψ p.2,polarCoefficients m (χ (s p) • azimuthPolar hF m (s p,M+Real.exp p.2))⟫_ℂ)
  exact hPhase.mul ((hψ.comp continuous_snd).inner ((polarCoefficients m).continuous.comp
    ((hχ.comp hs).smul ((azimuthPolar hF m).continuous.comp (hs.prodMk hr)))))

theorem continuous_kerrSpatialCauchySignal {F : Field} (M : ℝ) (hF : Joint F)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (m : ℤ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Continuous (kerrSpatialCauchySignal M hF χ m ψ) := by
  let s := tsupport ψ
  have hsc : IsCompact s := hψc
  have hsm : MeasurableSet s := hsc.isClosed.measurableSet
  have hEq : kerrSpatialCauchySignal M hF χ m ψ =
      fun t => ∫ y in s, kerrSpatialCauchyKernel M hF χ m ψ t y := by
    funext t
    rw [← integral_indicator hsm,kerrSpatialCauchySignal]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]
    · have h0 : ψ y = 0 := by
        by_contra hn
        exact hy (subset_closure (show y ∈ Function.support ψ from hn))
      rw [indicator_of_notMem hy]
      simp [kerrSpatialCauchyKernel,h0]
  rw [hEq]
  exact continuous_parametric_integral_of_continuous
    (continuous_kerrSpatialCauchyKernel M hF hχ m hψ) hsc

set_option maxHeartbeats 950000 in
/-- The spatially tested Boyer–Lindquist signal has the tested Cauchy
transform on high lines, with absolute integrability after damping. -/
theorem CauchyEstimates.spatialCauchySignal_laplace
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E)
    (ζ : ℂ) (hζ : γ+v+1 ≤ ζ.im) (m : ℤ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let f := kerrSpatialCauchySignal M h.cont χ m ψ
    Integrable (damp ζ.im f) ∧
      (∫ t : ℝ, Complex.exp (I*ζ*(t:ℂ))* f t) = kerrLaplaceSpatialPairing M h.cont χ m ψ ζ := by
  obtain ⟨B,hB,hBound⟩ := h.slices.laplacePolar_dominated h.energy h.cont h.switch
  let r := fun y : ℝ => M+Real.exp y
  let s := fun y : ℝ => kerrFutureTimeShift M (Real.exp y)
  let vPhase := fun y : ℝ => I*(m:ℂ)*((-M/Real.exp y:ℝ):ℂ)
  let c := fun y => Complex.exp (-I*ζ*(s y:ℂ)+vPhase y)
  let T := fun y => (innerSL ℂ (ψ y)).comp (polarCoefficients m)
  let P := fun y => laplacePolarIntegrand h.cont χ ζ m (r y)
  let K := fun p : ℝ × ℝ => Complex.exp (I*ζ*(p.2:ℂ)) *
    kerrSpatialCauchyKernel M h.cont χ m ψ p.2 p.1
  have hKc : Continuous K := by
    have h0 := continuous_kerrSpatialCauchyKernel M h.cont h.switch.cont m hψ
    exact (by fun_prop : Continuous (fun p : ℝ × ℝ => Complex.exp (I*ζ*(p.2:ℂ)))).mul
      (h0.comp continuous_swap)
  have hFact (y t : ℝ) : K (y,t) = c y * T y (P y (t+s y)) := by
    let v := χ (t+s y) • azimuthPolar h.cont m (t+s y,r y)
    change Complex.exp (I*ζ*(t:ℂ))*(Complex.exp (vPhase y)*T y v) =
      c y*T y (Complex.exp (I*ζ*((t+s y:ℝ):ℂ)) • v)
    have he : T y (Complex.exp (I*ζ*((t+s y:ℝ):ℂ)) • v) =
        Complex.exp (I*ζ*((t+s y:ℝ):ℂ))*T y v := by rw [map_smul,smul_eq_mul]
    rw [he]
    have hp : Complex.exp (I*ζ*(t:ℂ))*Complex.exp (vPhase y) =
        c y*Complex.exp (I*ζ*((t+s y:ℝ):ℂ)) := by
      dsimp only [c]
      rw [← Complex.exp_add,← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← mul_assoc,hp,mul_assoc]
  have hP (y : ℝ) : Integrable (P y) := by
    have hr : M < r y := lt_add_of_pos_right _ (Real.exp_pos _)
    have he : Continuous (fun t : ℝ => (r y,t)) := continuous_const.prodMk continuous_id
    have hp : Continuous (P y) :=
      (laplacePolarIntegrand_continuous h.cont h.switch.cont ζ m).comp he
    exact (radialWeight_int B (r y)).mono' hp.aestronglyMeasurable
      (Eventually.of_forall (hBound ζ hζ m (r y) hr))
  have hKy (y : ℝ) : Integrable (fun t => K (y,t)) := by
    simpa only [hFact] using ((T y).integrable_comp ((hP y).comp_add_right (s y))).const_mul (c y)
  have hc : Continuous c := by
    have hs := continuous_kerrTimeShift M
    have hv : Continuous vPhase := (continuous_ofReal.comp (continuous_const.div Real.continuous_exp
      Real.exp_ne_zero)).const_mul _
    exact Complex.continuous_exp.comp (((continuous_ofReal.comp hs).const_mul _).add hv)
  let A := fun y => ‖c y‖*(‖ψ y‖*‖polarCoefficients m‖)*(B*Real.exp (-r y))
  have hAi : Integrable A := by
    have hr : Continuous r := continuous_const.add Real.continuous_exp
    have hAc : Continuous A := (hc.norm.mul (hψ.norm.mul_const _)).mul
      ((Real.continuous_exp.comp hr.neg).const_mul B)
    apply hAc.integrable_of_hasCompactSupport
    apply hψc.mono
    intro y hy h0
    exact hy (by simp [A,h0])
  have hY (y : ℝ) : (∫ t, ‖K (y,t)‖) ≤ A y := by
    let a := ‖c y‖*(‖ψ y‖*‖polarCoefficients m‖)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hQ (t : ℝ) : ‖K (y,t)‖ ≤ a * radialWeight B (r y) (t+s y) := calc
      _ = ‖c y‖ * ‖T y (P y (t+s y))‖ := by rw [hFact,norm_mul]
      _ ≤ ‖c y‖*(‖ψ y‖*(‖polarCoefficients m‖*‖P y (t+s y)‖)) := by
        have ht : ‖T y (P y (t+s y))‖ ≤ ‖ψ y‖*‖polarCoefficients m (P y (t+s y))‖ := by
          change ‖⟪ψ y,polarCoefficients m (P y (t+s y))⟫_ℂ‖ ≤ _
          exact norm_inner_le_norm _ _
        exact mul_le_mul_of_nonneg_left (ht.trans
          (mul_le_mul_of_nonneg_left ((polarCoefficients m).le_opNorm _) (norm_nonneg _))) (norm_nonneg _)
      _ = a*‖P y (t+s y)‖ := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hBound ζ hζ m (r y) (lt_add_of_pos_right _ (Real.exp_pos y)) (t+s y)) ha
    calc
      _ ≤ ∫ t, a*radialWeight B (r y) (t+s y) :=
        integral_mono (hKy y).norm (((radialWeight_int B (r y)).comp_add_right (s y)).const_mul a) hQ
      _ = A y := by
        rw [integral_const_mul,integral_add_right_eq_self (radialWeight B (r y)) (s y),
          radialWeight_total]
  have hKm : AEStronglyMeasurable K (volume.prod volume) := hKc.aestronglyMeasurable
  have hKi : Integrable K (volume.prod volume) := (integrable_prod_iff hKm).mpr
    ⟨Eventually.of_forall hKy,hAi.mono' hKm.norm.integral_prod_right'
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg _)]; exact hY y)⟩
  let f := kerrSpatialCauchySignal M h.cont χ m ψ
  have hf : Continuous f := continuous_kerrSpatialCauchySignal M h.cont h.switch.cont m hψ hψc
  have hFt (t : ℝ) : (∫ y, K (y,t)) = Complex.exp (I*ζ*(t:ℂ))*f t := by
    change (∫ y, Complex.exp (I*ζ*(t:ℂ))*kerrSpatialCauchyKernel M h.cont χ m ψ t y) =
      Complex.exp (I*ζ*(t:ℂ))*(∫ y, kerrSpatialCauchyKernel M h.cont χ m ψ t y)
    exact integral_const_mul _ _
  have hFi : Integrable (fun t : ℝ => Complex.exp (I*ζ*(t:ℂ))*f t) :=
    hKi.integral_prod_right.congr (Eventually.of_forall hFt)
  have hdamp : Integrable (damp ζ.im f) := by
    have hdc : Continuous (damp ζ.im f) := by
      unfold damp
      exact (by fun_prop : Continuous (fun t : ℝ => (Real.exp (-ζ.im*t):ℂ))).mul hf
    apply hFi.norm.mono' hdc.aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    rw [damp,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_exp]
    have hp : (I*ζ*(t:ℂ)).re = -ζ.im*t := by simp [mul_re,mul_im]
    rw [hp]
  refine ⟨hdamp,?_⟩
  change (∫ t : ℝ, Complex.exp (I*ζ*(t:ℂ))*f t) = kerrLaplaceSpatialPairing M h.cont χ m ψ ζ
  unfold kerrLaplaceSpatialPairing
  calc
    _ = ∫ t, ∫ y, K (y,t) := integral_congr_ae (Eventually.of_forall fun t => (hFt t).symm)
    _ = ∫ y, ∫ t, K (y,t) := (integral_integral_swap (f := fun y t => K (y,t)) hKi).symm
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp_rw [hFact]
      rw [integral_const_mul,integral_add_right_eq_self (fun t => T y (P y t)) (s y),
        (T y).integral_comp_comm (hP y)]
      rw [kerrLaplaceState,inner_smul_right,kerrRadialFactor_chart]
      simp only [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
        show ∀ y : ℝ, -y/2+y/2 = 0 by intro; ring,Real.exp_zero,ofReal_one,one_mul]
      rfl

set_option maxHeartbeats 900000 in
/-- The finite Green integrals along every positive-height line, with
growing compatible angular cutoffs, reconstruct the actual spatially
tested switched field. The inverse measure is dω/(2π). -/
theorem CauchyEstimates.positiveLine_spatialCauchySignal_inversion
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M) (hF : FrameSmooth M F)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ {a b : ℝ}, 0 < a → σ < b → ∀ (d : ℝ) (m : ℤ) (N : ℝ → ℕ),
      Tendsto N atTop atTop →
      (∀ᶠ R : ℝ in atTop, ∀ ζ ∈ Complex.reProdIm (uIcc (-R) R) (uIcc a b),
        8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)) →
      let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
      Tendsto (fun R => ((2*π:ℝ):ℂ)⁻¹ * ∫ x in -R..R, oscillate d (ExtremalKerr.line a x) *
        kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line a x))
        atTop (𝓝 (kerrSpatialCauchySignal M h.cont timeCutoff m ψ d)) := by
  obtain ⟨σ,hσ,hg,hLim⟩ := h.positiveLine_spatialPairing_horizontal_limit hM hF hψ hψc
  refine ⟨σ,hσ,?_⟩
  intro a b ha hb d m N hN hGap
  let l := ExtremalKerr.line b
  let f := kerrSpatialCauchySignal M h.cont timeCutoff m ψ
  let P := fun x => kerrLaplaceSpatialPairing M h.cont timeCutoff m ψ (l x)
  let k : ℂ := ((2*π:ℝ):ℂ)⁻¹
  have hB (x : ℝ) : γ+v+1 ≤ (l x).im := by simpa only [l,line_im] using hg.trans hb.le
  have hi : Integrable P := by simpa [oscillate,P,l] using (hLim ha hb 0 m N hN hGap).1
  have hfi : Integrable (damp b f) := by
    simpa only [l,line_im] using (h.spatialCauchySignal_laplace (l 0) (hB 0) m hψ hψc).1
  have hfc : Continuous (damp b f) := by
    unfold damp
    exact (by fun_prop : Continuous (fun t : ℝ => (Real.exp (-b*t):ℂ))).mul
      (continuous_kerrSpatialCauchySignal M h.cont h.switch.cont m hψ hψc)
  have hP (x : ℝ) : laplace b f x = k*P x := by
    rw [laplace_formula]
    congr 1
    calc
      _ = ∫ t : ℝ, Complex.exp (I*(l x)*(t:ℂ))*f t := by
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        change Complex.exp (I*(t:ℂ)*((x:ℂ)+(b:ℂ)*I))*f t =
          Complex.exp (I*(l x)*(t:ℂ))*f t
        have he : I*(t:ℂ)*((x:ℂ)+(b:ℂ)*I) = I*(l x)*(t:ℂ) := by
          dsimp only [l,ExtremalKerr.line]
          ring
        rw [he]
      _ = P x := (h.spatialCauchySignal_laplace (l x) (hB x) m hψ hψc).2
  have hFi : Integrable (forward (damp b f)) := by
    simpa only [← hP,laplace] using hi.const_mul k
  have hInv := angular_inversion hfi hFi (hfc.continuousAt (x := d))
  have hOsc (x : ℝ) : oscillate d (l x) =
      (Real.exp (b*d):ℂ)*Complex.exp (-I*(d:ℂ)*(x:ℂ)) := by
    change Complex.exp (-I*(d:ℂ)*((x:ℂ)+(b:ℂ)*I)) = _
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    calc
      _ = -((b:ℂ)*(d:ℂ))*I^2+(-I*(d:ℂ)*(x:ℂ)) := by ring
      _ = _ := by rw [I_sq]; ring
  have hValue : k*(∫ x, oscillate d (l x)*P x) = f d := calc
    _ = (Real.exp (b*d):ℂ) * (∫ x : ℝ, Complex.exp (-I*(d:ℂ)*(x:ℂ))*laplace b f x) := by
      rw [← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change k*(oscillate d (l x)*P x) =
        (Real.exp (b*d):ℂ)*(Complex.exp (-I*(d:ℂ)*(x:ℂ))*laplace b f x)
      rw [hP x,hOsc x]
      ring
    _ = f d := by
      change (Real.exp (b*d):ℂ)*(∫ x : ℝ, Complex.exp (-I*(d:ℂ)*(x:ℂ))*
        forward (damp b f) x) = f d
      rw [hInv,damp,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
        show b*d+(-b)*d = 0 by ring,Real.exp_zero,Complex.ofReal_one,one_mul]
  have hT := (hLim ha hb d m N hN hGap).2.const_mul k
  rwa [hValue] at hT

end
end ExtremalKerr

