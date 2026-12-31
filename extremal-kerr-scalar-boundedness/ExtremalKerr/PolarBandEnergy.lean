import ExtremalKerr.Pairing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weighted polar estimates used in the pointwise bounds for angular spectral bands. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Set MeasureTheory Filter
open scoped ComplexConjugate Real

/-- The spherical polar norm, with the azimuthal factor normalized separately. -/
def polarL2 (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ t, mass f t ∂polarMeasure)

theorem polarL2_nonneg (f : ℝ → ℂ) : 0 ≤ polarL2 f := Real.sqrt_nonneg _

theorem polarL2_sq (f : ℝ → ℂ) : (polarL2 f)^2 = ∫ t, mass f t ∂polarMeasure := by
  apply Real.sq_sqrt
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))]
    with t ht
  exact mul_nonneg (sin_range ht).1.le (normSq_nonneg _)

theorem polarMass_integrable {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 π)) :
    Integrable (mass f) polarMeasure :=
  (Real.continuous_sin.continuousOn.mul
    (continuous_normSq.comp_continuousOn hf)).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Weighted Cauchy–Schwarz on a polar subinterval, for continuous profiles. -/
theorem polar_interval_cauchy_schwarz {f g : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    (∫ t in a..b, (Real.sin t*‖f t‖)*‖g t‖) ≤
      Real.sqrt (∫ t in a..b, mass f t)*Real.sqrt (∫ t in a..b, mass g t) := by
  let μ := volume.restrict (Ioc a b)
  let p := fun t => Real.sqrt (Real.sin t)*‖f t‖
  let q := fun t => Real.sqrt (Real.sin t)*‖g t‖
  have hSub : Icc a b ⊆ Icc 0 π := Icc_subset_Icc ha hb
  have hA {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) : MemLp u 2 μ := by
    obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hu
    apply MemLp.of_bound
      ((hu.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) B
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with t ht
    exact hB t (Ioc_subset_Icc_self ht)
  have hC : Continuous (fun t : ℝ => Real.sqrt (Real.sin t)) :=
    Real.continuous_sqrt.comp Real.continuous_sin
  have hpC : ContinuousOn p (Icc a b) := hC.continuousOn.mul (hf.mono hSub).norm
  have hqC : ContinuousOn q (Icc a b) := hC.continuousOn.mul (hg.mono hSub).norm
  have hp : MemLp p (ENNReal.ofReal 2) μ := by simpa using hA hpC
  have hq : MemLp q (ENNReal.ofReal 2) μ := by simpa using hA hqC
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (Eventually.of_forall fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hp hq
  have hMul : (∫ t, p t*q t ∂μ) = ∫ t, (Real.sin t*‖f t‖)*‖g t‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with t ht
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans ht.1.le) (ht.2.trans hb)
    change (Real.sqrt (Real.sin t)*‖f t‖)*(Real.sqrt (Real.sin t)*‖g t‖) = _
    rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt hs]
    ring
  have hF : (∫ t, p t ^ (2:ℝ) ∂μ) = ∫ t, mass f t ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with t ht
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans ht.1.le) (ht.2.trans hb)
    rw [Real.rpow_two,mass,normSq_eq_norm_sq]
    dsimp only [p]
    rw [mul_pow,Real.sq_sqrt hs]
  have hG : (∫ t, q t ^ (2:ℝ) ∂μ) = ∫ t, mass g t ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with t ht
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans ht.1.le) (ht.2.trans hb)
    rw [Real.rpow_two,mass,normSq_eq_norm_sq]
    dsimp only [q]
    rw [mul_pow,Real.sq_sqrt hs]
  rw [hMul,hF,hG,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at h
  simpa only [intervalIntegral.integral_of_le hab,μ] using h

/-- The polar energy pairing for a regular inhomogeneous angular equation. -/
theorem polar_energy_pairing {m : ℝ} {f df g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 π)) (hdf : ContinuousOn df (Icc 0 π))
    (hg : ContinuousOn g (Icc 0 π))
    (hD : ∀ t ∈ Ioo 0 π, HasDerivAt f (df t) t)
    (hEq : ∀ t ∈ Ioo 0 π, HasDerivAt (angularMomentum df)
      (((m^2/Real.sin t:ℝ):ℂ)*f t-(Real.sin t:ℂ)*g t) t)
    (hI : Integrable (density m f df) polarMeasure) :
    (energy m f df:ℂ) = ∫ t, (Real.sin t:ℂ)*conj (f t)*g t ∂polarMeasure := by
  let p := fun t => (Real.sin t:ℂ)*conj (f t)*g t
  have hp : ContinuousOn p (Icc 0 π) :=
    (((continuous_ofReal.comp Real.continuous_sin).continuousOn).mul
      (continuous_conj.comp_continuousOn hf)).mul hg
  have hpi : Integrable p polarMeasure := hp.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hc : ContinuousOn (boundary f df) (Icc 0 π) :=
    (continuous_conj.comp_continuousOn hf).mul
      ((continuous_ofReal.comp Real.continuous_sin).continuousOn.mul hdf)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 π) :
      HasDerivAt (boundary f df) ((density m f df t:ℂ)-p t) t := by
    have hc' : HasDerivAt (fun y => conj (f y)) (conj (df t)) t := (hD t ht).star
    convert hc'.mul (hEq t ht) using 1
    · rfl
    · unfold p density angularMomentum
      push_cast
      rw [normSq_eq_conj_mul_self,normSq_eq_conj_mul_self]
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hc hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 (hI.ofReal.sub hpi))
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo] at h
  simp only [boundary,angularMomentum,Real.sin_pi,Real.sin_zero,ofReal_zero,
    zero_mul,mul_zero,sub_zero] at h
  change (∫ t, (density m f df t:ℂ)-p t ∂polarMeasure) = 0 at h
  have hci : Integrable (fun t => (density m f df t:ℂ)) polarMeasure := hI.ofReal
  rw [integral_sub hci hpi,integral_complex_ofReal] at h
  exact sub_eq_zero.mp h

theorem polar_energy_le_polarL2_mul {m : ℝ} {f df g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π))
    (hEq : (energy m f df:ℂ) = ∫ t, (Real.sin t:ℂ)*conj (f t)*g t ∂polarMeasure) :
    energy m f df ≤ polarL2 f*polarL2 g := by
  have ha : 0 ≤ energy m f df := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))]
      with t ht
    have hs := (sin_range ht).1
    exact add_nonneg (mul_nonneg hs.le (normSq_nonneg _))
      (mul_nonneg (div_nonneg (sq_nonneg m) hs.le) (normSq_nonneg _))
  have hBound : ‖∫ t, (Real.sin t:ℂ)*conj (f t)*g t ∂polarMeasure‖ ≤
      ∫ t, (Real.sin t*‖f t‖)*‖g t‖ ∂polarMeasure := by
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))]
      with t ht
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (sin_range ht).1.le]
  rw [← hEq,Complex.norm_real,Real.norm_of_nonneg ha] at hBound
  have h := polar_interval_cauchy_schwarz hf hg (le_refl (0:ℝ)) Real.pi_pos.le le_rfl
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo] at h
  exact hBound.trans h

set_option maxHeartbeats 550000 in
/-- A nonzero azimuthal mode has a pointwise polar estimate with one
inverse power of the azimuthal number in the squared bound. -/
theorem polar_pointwise_sq_le_energy_div_abs {m : ℝ} (hm : m ≠ 0) {f df : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 π)) (hdf : ContinuousOn df (Icc 0 π))
    (hd : ∀ t ∈ Ioo 0 π, HasDerivAt f (df t) t)
    (hI : Integrable (density m f df) polarMeasure) (h₀ : f 0 = 0) {x : ℝ}
    (hx : x ∈ Icc 0 π) : ‖f x‖^2 ≤ energy m f df/|m| := by
  let D := fun t => 2*(conj (f t)*df t).re
  have hDc : ContinuousOn D (Icc 0 π) := continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn ((continuous_conj.comp_continuousOn hf).mul hdf))
  have hMass (t : ℝ) (ht : t ∈ Ioo 0 π) :
      HasDerivAt (fun y => normSq (f y)) (D t) t := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hd t ht).star.mul (hd t ht))
    convert h using 1
    · funext y
      change normSq (f y) = (conj (f y)*f y).re
      rw [← normSq_eq_conj_mul_self,Complex.ofReal_re]
    · change 2*(conj (f t)*df t).re = (conj (df t)*f t+conj (f t)*df t).re
      simp [Complex.mul_re]
      ring
  have hPt (t : ℝ) (ht : t ∈ Ioo 0 π) : |m| * D t ≤ density m f df t := by
    have hs := (sin_range ht).1
    have hRe := Complex.re_le_norm (conj (f t)*df t)
    rw [norm_mul,Complex.norm_conj] at hRe
    have h₂ : |m| * D t ≤ 2*(|m| * ‖f t‖)*‖df t‖ := by
      dsimp only [D]
      nlinarith only [mul_le_mul_of_nonneg_left hRe (abs_nonneg m)]
    apply h₂.trans
    apply (le_of_mul_le_mul_right · hs)
    have hEq : density m f df t*Real.sin t =
        (Real.sin t*‖df t‖)^2+(|m| * ‖f t‖)^2 := by
      unfold density
      simp only [normSq_eq_norm_sq,mul_pow,sq_abs]
      field_simp [hs.ne']
    rw [hEq]
    nlinarith only [sq_nonneg (Real.sin t*‖df t‖-|m| * ‖f t‖)]
  have hSub : Icc 0 x ⊆ Icc 0 π := Icc_subset_Icc le_rfl hx.2
  have hSub' : Ioo 0 x ⊆ Ioo 0 π := Ioo_subset_Ioo le_rfl hx.2
  have hDInt := (hDc.mono hSub).intervalIntegrable_of_Icc (μ := volume) hx.1
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    ((continuous_normSq.comp_continuousOn hf).mono hSub)
    (fun t ht => hMass t (hSub' ht)) hDInt
  have hSmall : (∫ t in (0:ℝ)..x, |m| * D t) ≤ ∫ t in (0:ℝ)..x, density m f df t := by
    simp only [intervalIntegral.integral_of_le hx.1,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on
      (((hDc.const_mul |m|).integrableOn_Icc).mono_set (hSub'.trans Ioo_subset_Icc_self))
      ((show IntegrableOn (density m f df) (Ioo (0:ℝ) π) volume from hI).mono_set hSub')
      measurableSet_Ioo (fun t ht => hPt t (hSub' ht))
  have hFull : (∫ t in (0:ℝ)..x, density m f df t) ≤ energy m f df := by
    have hIπ := (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 hI
    have hi : (∫ t in (0:ℝ)..π, density m f df t) = energy m f df := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,energy,
        polarMeasure]
    rw [← hi]
    apply intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 _ hIπ
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))]
      with t ht
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2
    exact add_nonneg (mul_nonneg hs (normSq_nonneg _))
      (mul_nonneg (div_nonneg (sq_nonneg m) hs) (normSq_nonneg _))
  change (∫ t in (0:ℝ)..x, D t) = normSq (f x)-normSq (f 0) at heq
  rw [intervalIntegral.integral_const_mul,heq,h₀,normSq_zero,sub_zero,normSq_eq_norm_sq] at hSmall
  exact (le_div_iff₀ (abs_pos.mpr hm)).mpr (by simpa only [mul_comm] using hSmall.trans hFull)

end
end ExtremalKerr.Radial

