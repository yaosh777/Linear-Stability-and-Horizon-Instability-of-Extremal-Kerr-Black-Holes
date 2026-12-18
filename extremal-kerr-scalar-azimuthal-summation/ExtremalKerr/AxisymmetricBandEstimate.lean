import ExtremalKerr.PolarBandEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Scaled pointwise control for the zero azimuthal component of an angular band. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Set MeasureTheory Filter
open scoped ComplexConjugate Real

private theorem sine_integral_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    2*((b-a)/π)^2 ≤ ∫ t in a..b, Real.sin t := by
  let x := (a+b)/2
  let h := (b-a)/2
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have hx₀ : h ≤ x := by dsimp [x,h]; linarith
  have hx₁ : x ≤ π-h := by dsimp [x,h]; linarith
  have hhπ : h ≤ π/2 := by dsimp [h]; linarith
  have hSin : Real.sin h ≤ Real.sin x := by
    rcases le_or_gt x (π/2) with hL|hR
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hL hx₀
    · rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hLin : (b-a)/π ≤ Real.sin h := by
    have hLower := Real.mul_le_sin hh hhπ
    have hEq : (b-a)/π = 2/π*h := by dsimp only [h]; ring
    rw [hEq]
    exact hLower
  have hxA : x-h = a := by dsimp [x,h]; ring
  have hxB : x+h = b := by dsimp [x,h]; ring
  have hInt : (∫ t in a..b, Real.sin t) = 2*Real.sin h*Real.sin x := by
    rw [integral_sin]
    calc
      _ = Real.cos (x-h)-Real.cos (x+h) := by rw [hxA,hxB]
      _ = _ := by rw [Real.cos_sub,Real.cos_add]; ring
  rw [hInt]
  have hPos : 0 ≤ (b-a)/π := div_nonneg (sub_nonneg.mpr hab) Real.pi_pos.le
  have hs := mul_le_mul hLin (hLin.trans hSin) hPos (hPos.trans hLin)
  nlinarith only [hs]

/-- The flux form of the zero azimuthal equation controls the derivative
uniformly up to both poles by the polar (L^2) norm of its angular image. -/
theorem axisymmetric_polar_slope_le {df g : ℝ → ℂ}
    (hdf : ContinuousOn df (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π))
    (hEq : ∀ t ∈ Ioo 0 π, HasDerivAt (angularMomentum df)
      (-((Real.sin t:ℂ)*g t)) t) {x : ℝ}
    (hx : x ∈ Ioo 0 π) : ‖df x‖ ≤ polarL2 g := by
  have hC : ContinuousOn (angularMomentum df) (Icc 0 π) :=
    (continuous_ofReal.comp Real.continuous_sin).continuousOn.mul hdf
  have hG : ContinuousOn (fun t => -((Real.sin t:ℂ)*g t)) (Icc 0 π) :=
    ((continuous_ofReal.comp Real.continuous_sin).continuousOn.mul hg).neg
  have hSub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
      ‖angularMomentum df b-angularMomentum df a‖ ≤
        Real.sqrt (∫ t in a..b, Real.sin t)*polarL2 g := by
    have hs : Icc a b ⊆ Icc 0 π := Icc_subset_Icc ha hb
    have hs' : Ioo a b ⊆ Ioo 0 π := Ioo_subset_Ioo ha hb
    have hi := (hG.mono hs).intervalIntegrable_of_Icc (μ := volume) hab
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hC.mono hs)
      (fun t ht => hEq t (hs' ht)) hi]
    have hWeight : (∫ t in a..b, mass g t) ≤ ∫ t, mass g t ∂polarMeasure := by
      have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2
        (polarMass_integrable hg)
      rw [show (∫ t, mass g t ∂polarMeasure) = ∫ t in (0:ℝ)..π, mass g t by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,polarMeasure]]
      apply intervalIntegral.integral_mono_interval ha hab hb _ hI
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))]
        with t ht
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) (normSq_nonneg _)
    have hCS := polar_interval_cauchy_schwarz
      (f := fun _ => (1:ℂ)) continuousOn_const hg ha hab hb
    simp only [mass, norm_one, Complex.normSq_one, mul_one] at hCS
    calc
      _ ≤ ∫ t in a..b, ‖-((Real.sin t:ℂ)*g t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ t in a..b, Real.sin t*‖g t‖ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        change ‖-((Real.sin t:ℂ)*g t)‖ = Real.sin t*‖g t‖
        rw [norm_neg,norm_mul,Complex.norm_real,
          Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hs ht).1 (hs ht).2)]
      _ ≤ _ := hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWeight) (Real.sqrt_nonneg _))
  have hs := (sin_range hx).1
  have hGoal : ‖angularMomentum df x‖ ≤ Real.sin x*polarL2 g := by
    rcases le_or_gt x (π/2) with hL|hR
    · have h := hSub (le_refl (0:ℝ)) hx.1.le hx.2.le
      simp only [angularMomentum,Real.sin_zero,ofReal_zero,zero_mul,sub_zero] at h
      rw [integral_sin,Real.cos_zero] at h
      have hCos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1,Real.pi_pos]) hL
      have hSqrt : Real.sqrt (1-Real.cos x) ≤ Real.sin x := by
        rw [← Real.sqrt_sq hs.le]
        apply Real.sqrt_le_sqrt
        nlinarith only [Real.sin_sq_add_cos_sq x,
          mul_nonneg hCos (sub_nonneg.mpr (Real.cos_le_one x))]
      exact h.trans (mul_le_mul_of_nonneg_right hSqrt (polarL2_nonneg g))
    · have h := hSub hx.1.le hx.2.le (le_refl π)
      simp only [angularMomentum,Real.sin_pi,ofReal_zero,zero_mul,zero_sub,norm_neg] at h
      rw [integral_sin,Real.cos_pi] at h
      have hCos := Real.cos_nonpos_of_pi_div_two_le_of_le hR.le (by linarith [hx.2,Real.pi_pos])
      have hSqrt : Real.sqrt (Real.cos x-(-1)) ≤ Real.sin x := by
        rw [← Real.sqrt_sq hs.le]
        apply Real.sqrt_le_sqrt
        have hPos : 0 ≤ 1+Real.cos x := by linarith [Real.neg_one_le_cos x]
        nlinarith only [Real.sin_sq_add_cos_sq x,mul_nonneg (neg_nonneg.mpr hCos) hPos]
      exact h.trans (mul_le_mul_of_nonneg_right hSqrt (polarL2_nonneg g))
  rw [angularMomentum,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le] at hGoal
  exact le_of_mul_le_mul_left hGoal hs

set_option maxHeartbeats 850000 in
/-- The pointwise estimate that supplies the zero azimuthal member of
the angular band bound. The length of the comparison interval is free. -/
theorem axisymmetric_polar_pointwise_sq {f df g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 π)) (hdf : ContinuousOn df (Icc 0 π))
    (hg : ContinuousOn g (Icc 0 π))
    (hD : ∀ t ∈ Ioo 0 π, HasDerivAt f (df t) t)
    (hEq : ∀ t ∈ Ioo 0 π, HasDerivAt (angularMomentum df)
      (-((Real.sin t:ℂ)*g t)) t) {h : ℝ} (hh : 0 < h) (hhπ : h ≤ π)
    {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    ‖f θ‖^2 ≤ (π/h)^2*(polarL2 f)^2+2*(h*polarL2 g)^2 := by
  let a := min θ (π-h)
  let b := a+h
  let A := polarL2 f
  let B := polarL2 g
  have hA : 0 ≤ A := polarL2_nonneg f
  have hB : 0 ≤ B := polarL2_nonneg g
  have ha : 0 ≤ a := le_min hθ.1 (sub_nonneg.mpr hhπ)
  have hab : a ≤ b := le_add_of_nonneg_right hh.le
  have hb : b ≤ π := by dsimp only [b]; linarith [min_le_right θ (π-h)]
  have hθab : θ ∈ Icc a b := by
    refine ⟨min_le_left _ _,?_⟩
    rcases le_total θ (π-h) with hL|hR
    · dsimp only [b,a]; rw [min_eq_left hL]; linarith
    · dsimp only [b,a]; rw [min_eq_right hR]; linarith [hθ.2]
  have hSub : Icc a b ⊆ Icc 0 π := Icc_subset_Icc ha hb
  have hDiff {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      ‖f y-f x‖ ≤ B*h := by
    have hs : Icc x y ⊆ Icc 0 π := Icc_subset_Icc (ha.trans hx.1) (hy.2.trans hb)
    have hs' : Ioo x y ⊆ Ioo 0 π := Ioo_subset_Ioo (ha.trans hx.1) (hy.2.trans hb)
    have hi := (hdf.mono hs).intervalIntegrable_of_Icc (μ := volume) hxy
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hf.mono hs)
      (fun t ht => hD t (hs' ht)) hi]
    have hInt : ‖∫ t in x..y, df t‖ ≤ B*(y-x) := by
      rw [intervalIntegral.integral_of_le hxy]
      calc
        _ ≤ ∫ t in Ioc x y, ‖df t‖ := norm_integral_le_integral_norm _
        _ = ∫ t in Ioo x y, ‖df t‖ := integral_Ioc_eq_integral_Ioo
        _ ≤ ∫ t in Ioo x y, B := setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).mp hi.norm)
          (integrableOn_const (by simp [Real.volume_Ioo]))
          measurableSet_Ioo (fun t ht => axisymmetric_polar_slope_le hdf hg hEq (hs' ht))
        _ = B*(y-x) := by rw [setIntegral_const,Real.volume_real_Ioo_of_le hxy,smul_eq_mul,mul_comm]
    exact hInt.trans (mul_le_mul_of_nonneg_left (by dsimp only [b] at hy; linarith [hy.2,hx.1]) hB)
  have hPt (t : ℝ) (ht : t ∈ Icc a b) :
      ‖f θ‖^2 ≤ 2*‖f t‖^2+2*(h*B)^2 := by
    have hdif : ‖f θ-f t‖ ≤ B*h := by
      rcases le_total t θ with htθ|hθt
      · exact hDiff ht hθab htθ
      · rw [norm_sub_rev]
        exact hDiff hθab ht hθt
    have hhyp : ‖f θ‖ ≤ ‖f t‖+h*B := by
      have htri := norm_add_le (f t) (f θ-f t)
      rw [show f t+(f θ-f t) = f θ by ring] at htri
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hhyp 2).trans
      (by nlinarith only [sq_nonneg (‖f t‖-h*B)])
  let I := ∫ t in a..b, Real.sin t
  have hIlower : 2*(h/π)^2 ≤ I := by
    simpa only [I,b,add_sub_cancel_left] using sine_integral_lower ha hab hb
  have hIpos : 0 < I := (by positivity : 0 < 2*(h/π)^2).trans_le hIlower
  have hMI : ContinuousOn (mass f) (Icc a b) :=
    (Real.continuous_sin.continuousOn.mul (continuous_normSq.comp_continuousOn hf)).mono hSub
  have hMa := hMI.intervalIntegrable_of_Icc (μ := volume) hab
  have hSi := Real.continuous_sin.intervalIntegrable (μ := volume) a b
  have hL2 : (∫ t in a..b, mass f t) ≤ A^2 := by
    rw [polarL2_sq,show (∫ t, mass f t ∂polarMeasure) = ∫ t in (0:ℝ)..π, mass f t by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,polarMeasure]]
    apply intervalIntegral.integral_mono_interval ha hab hb _
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 (polarMass_integrable hf))
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with t ht
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) (normSq_nonneg _)
  have hInt : I*‖f θ‖^2 ≤ 2*(∫ t in a..b, mass f t)+I*(2*(h*B)^2) := by
    rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (hMa.const_mul 2) (hSi.mul_const _)]
    apply intervalIntegral.integral_mono_on hab (hSi.mul_const _)
      ((hMa.const_mul _).add (hSi.mul_const _))
    intro t ht
    have htπ := hSub ht
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi htπ.1 htπ.2
    have H := mul_le_mul_of_nonneg_left (hPt t ht) hs
    unfold mass
    rw [normSq_eq_norm_sq]
    linarith only [H]
  have hCoeff : 2 ≤ I*(π/h)^2 := by
    have he := mul_le_mul_of_nonneg_right hIlower (sq_nonneg (π/h))
    convert he using 1
    field_simp [hh.ne',Real.pi_ne_zero]
  have hMass : 2*(∫ t in a..b, mass f t) ≤ I*(π/h)^2*A^2 :=
    (mul_le_mul_of_nonneg_left hL2 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg A))
  apply le_of_mul_le_mul_left _ hIpos
  nlinarith only [hInt,hMass]

end
end ExtremalKerr.Radial

