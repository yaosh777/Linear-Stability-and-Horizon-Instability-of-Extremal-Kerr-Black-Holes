import ExtremalKerr.AngularPolynomials
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The weighted angular Hilbert space and density of its polynomial subspace. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Polynomial Complex Set MeasureTheory
open scoped NNReal ENNReal ComplexConjugate
attribute [local instance] Measure.Subtype.measureSpace

abbrev ClosedCosineInterval := ↥(Icc (-1:ℝ) 1)

instance : CompactSpace ClosedCosineInterval :=
  isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))

instance : IsFiniteMeasure (volume : Measure ClosedCosineInterval) :=
  ⟨by rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

def weightReal (m : ℤ) (x : ℝ) : ℝ := (1-x^2)^m.natAbs

theorem weightReal_nonneg (m : ℤ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    0 ≤ weightReal m x := by
  rw [weightReal]
  exact pow_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr hx))) _

theorem weightReal_le_one (m : ℤ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    weightReal m x ≤ 1 := by
  have h : 0 ≤ 1-x^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr hx))
  exact pow_le_one₀ h (sub_le_self _ (sq_nonneg _))

def weightDensity (m : ℤ) (x : ClosedCosineInterval) : ℝ≥0 :=
  ⟨weightReal m x,weightReal_nonneg m x.property⟩

theorem weightDensity_continuous (m : ℤ) : Continuous (weightDensity m) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : ClosedCosineInterval => weightReal m x)
  unfold weightReal
  fun_prop

def jacobiMeasure (m : ℤ) : Measure ClosedCosineInterval :=
  volume.withDensity (fun x => (weightDensity m x : ℝ≥0∞))

instance (m : ℤ) : IsFiniteMeasure (jacobiMeasure m) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ : ClosedCosineInterval, (1 : ℝ≥0∞) :=
      lintegral_mono fun x => ENNReal.coe_le_coe.mpr (weightReal_le_one m x.property)
    _ < ∞ := by simp

abbrev JacobiHilbert (m : ℤ) := Lp ℂ 2 (jacobiMeasure m)

theorem integral_jacobiMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : ℤ) (f : ℝ → E) :
    (∫ x : ClosedCosineInterval, f x ∂jacobiMeasure m) =
      ∫ x in (-1:ℝ)..1, weightReal m x • f x := by
  unfold jacobiMeasure
  rw [integral_withDensity_eq_integral_smul (weightDensity_continuous m).measurable]
  change (∫ x : ClosedCosineInterval, weightReal m x • f x) = _
  rw [intervalIntegral.integral_of_le (by norm_num)]
  exact (integral_subtype measurableSet_Icc (fun x : ℝ => weightReal m x • f x)).trans
    (setIntegral_congr_set Ioc_ae_eq_Icc.symm)

def cosineCoordinate : C(ClosedCosineInterval, ℂ) :=
  ⟨fun x => ((x:ℝ):ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩

def intervalPolynomial : ℂ[X] →ₐ[ℂ] C(ClosedCosineInterval, ℂ) := aeval cosineCoordinate

@[simp] theorem intervalPolynomial_apply (p : ℂ[X]) (x : ClosedCosineInterval) :
    intervalPolynomial p x = p.eval ((x : ℝ) : ℂ) := by
  change (aeval cosineCoordinate p) x = _
  rw [aeval_continuousMap_apply]
  simp [cosineCoordinate]

def intervalPolynomialStarAlgebra : StarSubalgebra ℂ C(ClosedCosineInterval, ℂ) where
  toSubalgebra := intervalPolynomial.range
  star_mem' := by
    rintro f ⟨p,rfl⟩
    refine ⟨p.map Complex.conjAe.toRingHom,?_⟩
    ext x
    change intervalPolynomial (p.map Complex.conjAe.toRingHom) x = conj (intervalPolynomial p x)
    simp only [intervalPolynomial_apply]
    have hx : Complex.conjAe.toRingHom ((x:ℝ):ℂ) = ((x:ℝ):ℂ) := by
      change conj ((x:ℝ):ℂ) = ((x:ℝ):ℂ)
      exact Complex.conj_ofReal _
    have he := eval_map_apply (f := Complex.conjAe.toRingHom) (p := p) ((x:ℝ):ℂ)
    rw [hx] at he
    exact he

theorem intervalPolynomial_dense : DenseRange intervalPolynomial := by
  have hs : intervalPolynomialStarAlgebra.SeparatesPoints := by
    intro x y hxy
    refine ⟨⇑(intervalPolynomial X),⟨intervalPolynomial X,⟨X,rfl⟩,rfl⟩,?_⟩
    simpa only [intervalPolynomial_apply,eval_X] using
      (fun h => hxy (Subtype.ext (Complex.ofReal_injective h)))
  have he := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    intervalPolynomialStarAlgebra hs
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun A : StarSubalgebra ℂ C(ClosedCosineInterval, ℂ) =>
    (A : Set C(ClosedCosineInterval, ℂ))) he

def polynomialToHilbert (m : ℤ) : ℂ[X] →ₗ[ℂ] JacobiHilbert m :=
  (ContinuousMap.toLp 2 (jacobiMeasure m) ℂ).toLinearMap.comp intervalPolynomial.toLinearMap

theorem polynomialToHilbert_dense (m : ℤ) : DenseRange (polynomialToHilbert m) :=
  (ContinuousMap.toLp_denseRange ℂ (jacobiMeasure m) (p := 2) ℂ (by norm_num)).comp
    intervalPolynomial_dense (ContinuousMap.toLp 2 (jacobiMeasure m) ℂ).continuous

end
end ExtremalKerr.AngularSpectral
