import ExtremalKerr.KerrRay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The angular pairing at complex frequency

All integrals use the open polar interval. The mass, angular energy and
sin² moment include their spherical density. The azimuthal factor is
normalized separately. No spectral expansion at complex frequency is used.
-/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Set MeasureTheory
open scoped ComplexConjugate Real

def polarMeasure : Measure ℝ := volume.restrict (Ioo 0 π)

def mass (f : ℝ → ℂ) (t : ℝ) := Real.sin t * normSq (f t)
def moment (f : ℝ → ℂ) (t : ℝ) := Real.sin t ^ 2 * mass f t
def density (m : ℝ) (f df : ℝ → ℂ) (t : ℝ) :=
  Real.sin t * normSq (df t) + (m^2 / Real.sin t) * normSq (f t)

def energy (m : ℝ) (f df : ℝ → ℂ) := ∫ t, density m f df t ∂polarMeasure
def sineMoment (f : ℝ → ℂ) := ∫ t, moment f t ∂polarMeasure

def angularMomentum (df : ℝ → ℂ) (t : ℝ) : ℂ := Real.sin t * df t

def angularRhs (M m : ℝ) (ζ Λ : ℂ) (t : ℝ) : ℂ :=
  ((m^2 / Real.sin t : ℝ) : ℂ) + (M:ℂ)^2*ζ^2*(Real.sin t:ℂ)^3 -
    (2*M*m*ζ+Λ)*Real.sin t

structure Eigenfunction (M m : ℝ) (ζ Λ : ℂ) (f df : ℝ → ℂ) : Prop where
  cont : ContinuousOn f (Icc 0 π)
  dcont : ContinuousOn df (Icc 0 π)
  first : ∀ t ∈ Ioo 0 π, HasDerivAt f (df t) t
  equation : ∀ t ∈ Ioo 0 π,
    HasDerivAt (angularMomentum df) (angularRhs M m ζ Λ t * f t) t
  normalized : (∫ t, mass f t ∂polarMeasure) = 1
  finite : Integrable (density m f df) polarMeasure

variable {M m : ℝ} {ζ Λ : ℂ} {f df : ℝ → ℂ}

theorem Eigenfunction.mass_cont (h : Eigenfunction M m ζ Λ f df) :
    ContinuousOn (mass f) (Icc 0 π) :=
  Real.continuous_sin.continuousOn.mul (continuous_normSq.comp_continuousOn h.cont)

theorem Eigenfunction.mass_int (h : Eigenfunction M m ζ Λ f df) :
    Integrable (mass f) polarMeasure :=
  h.mass_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem Eigenfunction.moment_int (h : Eigenfunction M m ζ Λ f df) :
    Integrable (moment f) polarMeasure :=
  (((Real.continuous_sin.pow 2).continuousOn.mul h.mass_cont).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

theorem sin_range {t : ℝ} (ht : t ∈ Ioo 0 π) :
    0 < Real.sin t ∧ Real.sin t ≤ 1 :=
  ⟨Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2, Real.sin_le_one _⟩

theorem Eigenfunction.moment_bounds (h : Eigenfunction M m ζ Λ f df) :
    0 ≤ sineMoment f ∧ sineMoment f ≤ 1 := by
  have ha : ∀ᵐ t ∂polarMeasure, t ∈ Ioo 0 π := ae_restrict_mem measurableSet_Ioo
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ha] with t ht
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sin_range ht).1.le (normSq_nonneg _))
  · rw [← h.normalized]
    apply integral_mono_ae h.moment_int h.mass_int
    filter_upwards [ha] with t ht
    obtain ⟨hp,hq⟩ := sin_range ht
    exact mul_le_of_le_one_left (mul_nonneg hp.le (normSq_nonneg _))
      (show Real.sin t ^ 2 ≤ 1 by nlinarith)

theorem energy_rel (h : Eigenfunction M m ζ Λ f df) :
    m^2 * (2 - sineMoment f) ≤ energy m f df := by
  have hi := ((h.mass_int.const_mul 2).sub h.moment_int).const_mul (m^2)
  have hh : (∫ t, m^2 * (2 * mass f t - moment f t) ∂polarMeasure) ≤ energy m f df := by
    apply integral_mono_ae hi h.finite
    filter_upwards [show ∀ᵐ t ∂polarMeasure, t ∈ Ioo 0 π from
      ae_restrict_mem measurableSet_Ioo] with t ht
    have hs := (sin_range ht).1
    have h1 : 2 * Real.sin t - Real.sin t ^ 3 ≤ 1 / Real.sin t := by
      rw [le_div_iff₀ hs]
      nlinarith [sq_nonneg (1 - Real.sin t ^ 2)]
    simp only [Pi.sub_apply]
    unfold moment mass density
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hs.le (normSq_nonneg _)))
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg m))
      (normSq_nonneg (f t)) using 1 <;> ring
  rwa [integral_const_mul, integral_sub (h.mass_int.const_mul 2) h.moment_int,
    integral_const_mul, h.normalized, mul_one] at hh

theorem Eigenfunction.energy_nonneg (h : Eigenfunction M m ζ Λ f df) :
    0 ≤ energy m f df :=
  le_trans (mul_nonneg (sq_nonneg _) (by linarith [h.moment_bounds.2])) (energy_rel h)

end
end ExtremalKerr.Radial

