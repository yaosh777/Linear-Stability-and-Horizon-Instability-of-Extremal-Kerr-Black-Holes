import ExtremalKerr.Angular

/-! Integration by parts for a normalized angular eigenfunction. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Set MeasureTheory
open scoped ComplexConjugate Real Topology

def boundary (f df : ℝ → ℂ) (t : ℝ) := conj (f t) * angularMomentum df t

def paired (M m : ℝ) (ζ Λ : ℂ) (f df : ℝ → ℂ) (t : ℝ) : ℂ :=
  (density m f df t : ℂ) + (M:ℂ)^2 * ζ^2 * (moment f t : ℂ) -
    (2*M*m*ζ+Λ) * (mass f t : ℂ)

variable {M m : ℝ} {ζ Λ : ℂ} {f df : ℝ → ℂ}

theorem boundary_deriv (h : Eigenfunction M m ζ Λ f df)
    (t : ℝ) (ht : t ∈ Ioo 0 π) :
    HasDerivAt (boundary f df) (paired M m ζ Λ f df t) t := by
  have hc : HasDerivAt (fun y => conj (f y)) (conj (df t)) t := (h.first t ht).star
  convert hc.mul (h.equation t ht) using 1
  · rfl
  · unfold paired angularRhs angularMomentum density moment mass
    push_cast
    rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
    ring

theorem pairing_integral (h : Eigenfunction M m ζ Λ f df) :
    (∫ t, paired M m ζ Λ f df t ∂polarMeasure) = 0 := by
  have hc : ContinuousOn (boundary f df) (Icc 0 π) :=
    (continuous_conj.comp_continuousOn h.cont).mul
      ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn.mul h.dcont)
  have hi : Integrable (paired M m ζ Λ f df) polarMeasure :=
    (h.finite.ofReal.add (h.moment_int.ofReal.const_mul ((M:ℂ)^2*ζ^2))).sub
      (h.mass_int.ofReal.const_mul (2*M*m*ζ+Λ))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hc
    (boundary_deriv h) ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 hi)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at he
  simp only [boundary,angularMomentum,Real.sin_pi,Real.sin_zero,ofReal_zero,zero_mul,
    mul_zero, sub_zero] at he
  exact he

theorem Eigenfunction.eigenvalue (h : Eigenfunction M m ζ Λ f df) :
    Λ = angularValue M m (energy m f df) (sineMoment f) ζ := by
  have he := pairing_integral h
  have hi : Integrable (fun t => (density m f df t : ℂ)) polarMeasure := h.finite.ofReal
  have hs : Integrable (fun t => (M:ℂ)^2 * ζ^2 * (moment f t : ℂ)) polarMeasure :=
    h.moment_int.ofReal.const_mul _
  have hm : Integrable (fun t => (2*M*m*ζ+Λ) * (mass f t : ℂ)) polarMeasure :=
    h.mass_int.ofReal.const_mul _
  have his : Integrable (fun t => (density m f df t : ℂ) + (M:ℂ)^2*ζ^2*(moment f t : ℂ))
      polarMeasure := hi.add hs
  unfold paired at he
  rw [integral_sub his hm, integral_add hi hs, integral_const_mul,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, h.normalized, ofReal_one, mul_one] at he
  apply sub_eq_zero.mp
  unfold angularValue energy sineMoment
  convert congrArg Neg.neg he using 1 <;> ring

theorem superradiant_lower {ω : ℝ} (h : Eigenfunction M m (ω : ℂ) Λ f df)
    (hM : 0 < M) (hω : 0 < ω) (hb : 2*M*ω ≤ m) :
    m^2 / 4 ≤ Λ.re := by
  have hh : Λ = ((energy m f df + M^2*ω^2*sineMoment f - 2*M*m*ω : ℝ) : ℂ) := by
    rw [h.eigenvalue, angularValue]
    push_cast
    ring
  rw [hh, ofReal_re]
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hb
  have hp : M*ω ≤ m := by nlinarith
  have hq : 0 ≤ m^2-M^2*ω^2 := by
    rw [← mul_pow]
    nlinarith [mul_pos hM hω]
  have hl := mul_nonneg hq (sub_nonneg.mpr h.moment_bounds.2)
  have hc : m^2/4 ≤ (m-M*ω)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) hm.le, sq_nonneg (m-2*M*ω)]
  nlinarith only [hc,hl,energy_rel h]

/-- The angular parameters in the current test are obtained from the
actual differential equation. Endpoint limits are still required. -/
theorem zero_on_ray {w v : ℝ → ℂ} (hM : 0 < M) (hz : 0 < ζ.im)
    (h : Eigenfunction M m ζ Λ f df)
    (heq : Solves (fun y =>
      let x := rayX ζ (kappa M m ζ) y
      (ζ*x + 2*M*ζ + kappa M m ζ / x)^2 - Λ - 1/4) w v)
    (hl : Filter.Tendsto (fun y => current (conj (phase ζ.arg)) (w y) (v y))
      Filter.atBot (𝓝 0))
    (hr : Filter.Tendsto (fun y => current (conj (phase ζ.arg)) (w y) (v y))
      Filter.atTop (𝓝 0)) :
    w = 0 ∧ v = 0 := by
  rw [h.eigenvalue] at heq
  exact no_mode_on_ray hM h.energy_nonneg h.moment_bounds.2 hz heq hl hr

end
end ExtremalKerr.Radial

