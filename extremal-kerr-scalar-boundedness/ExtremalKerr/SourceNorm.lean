import ExtremalKerr.AxialEnergy
import ExtremalKerr.ShortTime
import ExtremalKerr.Localization
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# A compact cylinder and the switched source

The entries are the source, its first time and radial derivatives, the
three second derivatives in those variables, and the spherical Laplacian.
The square root of sin θ is included in the integrand. The azimuthal
measure is the probability measure used in the Fourier coefficients.
-/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Real Set
attribute [local instance] positivePeriod

theorem meanSquare_continuous : Continuous meanSquare := by
  let u := fun f : RingField => fun t : ℝ => ‖periodicLift f t‖ ^ 2
  have he : Continuous u.uncurry := by
    have ha : Continuous (fun p : RingField × ℝ => (p.2 : Azimuth)) :=
      (AddCircle.continuous_mk' _).comp continuous_snd
    exact (continuous_fst.eval ha).norm.pow 2
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) he 0 (2*π))

abbrev SourceIndex := Fin 7 × ℝ × ℝ × ℝ

def cylinder (M b L : ℝ) : Set SourceIndex :=
  univ ×ˢ Icc 0 b ×ˢ Icc M L ×ˢ Icc 0 π

def cylinderMeasure (M b L : ℝ) : Measure SourceIndex :=
  (Measure.count.prod volume).restrict (cylinder M b L)

def weightedComponents (J : Fin 7 → Field) (p : SourceIndex) : RingField :=
  (√(sin p.2.2.2) : ℂ) • J p.1 p.2.1 p.2.2.1 p.2.2.2

theorem component_energy (M b L : ℝ) {J : Fin 7 → Field} (hj : ∀ i, Joint (J i)) :
    FiniteEnergy (cylinderMeasure M b L) (weightedComponents J) := by
  have hs : IsCompact (cylinder M b L) :=
    isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hu : Continuous (weightedComponents J) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    have hsin : Continuous (fun x : ℝ × ℝ × ℝ => (√(sin x.2.2) : ℂ)) := by fun_prop
    exact hsin.smul (hj i)
  exact ⟨hu.aestronglyMeasurable,
    (meanSquare_continuous.comp hu).continuousOn.integrableOn_compact hs⟩

theorem weighted_coeff (J : Fin 7 → Field) (m : ℤ) (p : SourceIndex) :
    coeff (weightedComponents J p) m = (√(sin p.2.2.2) : ℂ) *
      coeff (J p.1 p.2.1 p.2.2.1 p.2.2.2) m :=
  fourierCoeff.const_smul (J p.1 p.2.1 p.2.2.1 p.2.2.2) _ m

theorem weighted_density {M b L : ℝ} (J : Fin 7 → Field) (m : ℤ) (p : SourceIndex)
    (hp : p ∈ cylinder M b L) :
    axialDensity (weightedComponents J) m p = sin p.2.2.2 *
      ‖coeff (J p.1 p.2.1 p.2.2.1 p.2.2.2) m‖^2 := by
  have hs := sin_nonneg_of_mem_Icc (show p.2.2.2 ∈ Icc 0 π from hp.2.2.2)
  rw [axialDensity,weighted_coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Real.sq_sqrt hs]

namespace Chart

def spherical (f : Function4) : Function4 := fun t r θ a =>
  D (D f) t r θ a + ((cos θ / sin θ : ℝ) : ℂ) * D f t r θ a +
    P (P f) t r θ a / (sin θ : ℂ)^2

def components (g : Function4) : Fin 7 → Function4 :=
  ![g, T g, R g, T (T g), T (R g), R (R g), spherical g]

/-- On the open polar chart the entries J are actual derivatives of
the commutator, with continuous extensions in the azimuthal norm.
Only the values of these extensions on the cylinder enter the norm. -/
structure SourceComponents (M : ℝ) (χ : ℝ → ℂ) (F : Field)
    (J : Fin 7 → Field) : Prop where
  continuous : ∀ i, Joint (J i)
  values : ∀ i t r θ a, 0 < t → M < r → θ ∈ Ioo 0 π →
    lift (J i) t r θ a = components (source M χ (lift F)) i t r θ a

/-- A classical chart solution suffices for the cutoff identity. -/
structure Homogeneous (M : ℝ) (F : Field) : Prop where
  first : timeDiff (lift F)
  second : timeDiff (T (lift F))
  mixed : timeDiff (R (lift F))
  wave_zero : ∀ t r θ a, 0 < t → M < r → θ ∈ Ioo 0 π → wave M (lift F) t r θ a = 0

theorem SourceComponents.forcing {M : ℝ} {χ : ℝ → ℂ} {F : Field} {J : Fin 7 → Field}
    (h : SourceComponents M χ F J) (hf : Homogeneous M F)
    (hc : Differentiable ℝ χ) (hc' : Differentiable ℝ (deriv χ))
    {t r θ : ℝ} (a : ℝ) (ht : 0 < t) (hr : M < r) (hθ : θ ∈ Ioo 0 π) :
    wave M (cut χ (lift F)) t r θ a = lift (J 0) t r θ a := by
  rw [wave_cut M hc hc' hf.first hf.second hf.mixed,
    hf.wave_zero t r θ a ht hr hθ,mul_zero,zero_add,h.values 0 t r θ a ht hr hθ]
  rfl

end Chart
end
end ExtremalKerr

