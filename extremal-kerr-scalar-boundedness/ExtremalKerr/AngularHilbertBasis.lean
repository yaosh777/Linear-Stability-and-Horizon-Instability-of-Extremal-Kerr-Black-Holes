import ExtremalKerr.AngularOrthogonality
import ExtremalKerr.AngularHilbertSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Order.Interval.Set.Infinite

/-! The all-mode spherical basis in the weighted cosine coordinate. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Polynomial Complex Set MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

def jacobiVector (m : ℤ) (n : ℕ) : JacobiHilbert m :=
  polynomialToHilbert m (jacobiComplexSequence m n)

theorem intervalPolynomial_jacobi (m : ℤ) (n : ℕ) (x : ClosedCosineInterval) :
    intervalPolynomial (jacobiComplexSequence m n) x = (((jacobiPolynomial m n).eval (x:ℝ) : ℝ) : ℂ) := by
  rw [intervalPolynomial_apply]
  change ((jacobiPolynomial m n).map Complex.ofRealHom).eval (Complex.ofRealHom x) = _
  exact eval_map_apply (f := Complex.ofRealHom) (p := jacobiPolynomial m n) x

theorem jacobiVector_inner (m : ℤ) (i j : ℕ) :
    ⟪jacobiVector m i, jacobiVector m j⟫_ℂ =
      (((∫ x in (-1:ℝ)..1, weightReal m x*(jacobiPolynomial m i).eval x*(jacobiPolynomial m j).eval x) : ℝ) : ℂ) := by
  change ⟪ContinuousMap.toLp 2 (jacobiMeasure m) ℂ (intervalPolynomial (jacobiComplexSequence m i)),
    ContinuousMap.toLp 2 (jacobiMeasure m) ℂ (intervalPolynomial (jacobiComplexSequence m j))⟫_ℂ = _
  rw [ContinuousMap.inner_toLp]
  simp_rw [intervalPolynomial_jacobi,conj_ofReal,← ofReal_mul]
  rw [integral_jacobiMeasure m (fun x => (((jacobiPolynomial m j).eval x*(jacobiPolynomial m i).eval x : ℝ):ℂ))]
  let f := fun x : ℝ => weightReal m x*(jacobiPolynomial m i).eval x*(jacobiPolynomial m j).eval x
  have hC : Continuous f := by unfold f weightReal; fun_prop
  have hEq (x : ℝ) :
      weightReal m x * ((jacobiPolynomial m j).eval x*(jacobiPolynomial m i).eval x : ℝ) =
      f x := by unfold f; ring
  simp_rw [Complex.real_smul,← ofReal_mul,hEq]
  exact Complex.ofRealCLM.intervalIntegral_comp_comm (hC.intervalIntegrable _ _)

theorem jacobiPolynomial_square_integral_pos (m : ℤ) (n : ℕ) :
    0 < ∫ x in (-1:ℝ)..1, weightReal m x*(jacobiPolynomial m n).eval x*(jacobiPolynomial m n).eval x := by
  let p := jacobiPolynomial m n
  have hp : p ≠ 0 := (jacobiPolynomial_monic m n).ne_zero
  have hx : ∃ x ∈ Ioo (-1:ℝ) 1, p.eval x ≠ 0 := by
    by_contra! h
    exact hp (eq_zero_of_infinite_isRoot p ((Set.Ioo_infinite (by norm_num : (-1:ℝ) < 1)).mono h))
  let f := fun x : ℝ => weightReal m x*p.eval x*p.eval x
  have hC : Continuous f := by unfold f weightReal; fun_prop
  have hN (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ f x := by
    have h := weightReal_nonneg m hx
    unfold f
    rw [mul_assoc]
    exact mul_nonneg h (mul_self_nonneg _)
  obtain ⟨x,hx,hpx⟩ := hx
  have hP : 0 < f x := by
    have hAbs : |x| < 1 := abs_lt.mpr hx
    have hSq : x^2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr hAbs
    unfold f weightReal
    rw [mul_assoc]
    exact mul_pos (pow_pos (sub_pos.mpr hSq) _) (mul_self_pos.mpr hpx)
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1:ℝ) < 1) (f := fun _ => 0) (g := f) continuousOn_const hC.continuousOn
    (fun t ht => hN t (Ioc_subset_Icc_self ht)) ⟨x,Ioo_subset_Icc_self hx,hP⟩
  simpa using hi

theorem jacobiVector_ne_zero (m : ℤ) (n : ℕ) : jacobiVector m n ≠ 0 := by
  intro h
  have he := jacobiVector_inner m n n
  rw [h,inner_zero_left] at he
  exact (jacobiPolynomial_square_integral_pos m n).ne'
    (Complex.ofReal_eq_zero.mp he.symm)

def normalizedJacobiVector (m : ℤ) (n : ℕ) : JacobiHilbert m :=
  (‖jacobiVector m n‖:ℂ)⁻¹ • jacobiVector m n

theorem normalizedJacobiVector_orthonormal (m : ℤ) :
    Orthonormal ℂ (normalizedJacobiVector m) := by
  constructor
  · intro n
    simp only [normalizedJacobiVector,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (jacobiVector_ne_zero m n))
  · intro i j hn
    have he := jacobiVector_inner m i j
    rw [show (∫ x in (-1:ℝ)..1, weightReal m x*(jacobiPolynomial m i).eval x*(jacobiPolynomial m j).eval x) = 0
      from jacobiPolynomial_orthogonal m i j hn,ofReal_zero] at he
    simp only [normalizedJacobiVector,inner_smul_left,inner_smul_right,he,mul_zero]

theorem normalizedJacobiVector_dense (m : ℤ) :
    ⊤ ≤ (Submodule.span ℂ (range (normalizedJacobiVector m))).topologicalClosure := by
  let S := Submodule.span ℂ (range (normalizedJacobiVector m))
  have hv (n : ℕ) : polynomialToHilbert m (jacobiComplexSequence m n) ∈ S := by
    have h := Submodule.smul_mem S (‖jacobiVector m n‖:ℂ)
      (Submodule.subset_span (mem_range_self n))
    change jacobiVector m n ∈ S
    simpa only [normalizedJacobiVector,smul_smul,mul_inv_cancel₀
      (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (jacobiVector_ne_zero m n))),one_smul]
      using h
  have hpoly : range (polynomialToHilbert m) ⊆ S := by
    rintro _ ⟨p,rfl⟩
    have hh : Submodule.span ℂ (range (jacobiComplexSequence m)) ≤
        S.comap (polynomialToHilbert m) := Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact hv n)
    rw [jacobiComplexSequence_spans] at hh
    exact hh Submodule.mem_top
  intro u _
  exact closure_mono hpoly (polynomialToHilbert_dense m u)

def jacobiHilbertBasis (m : ℤ) : HilbertBasis ℕ ℂ (JacobiHilbert m) :=
  HilbertBasis.mk (normalizedJacobiVector_orthonormal m) (normalizedJacobiVector_dense m)

theorem jacobiHilbertBasis_apply (m : ℤ) (n : ℕ) :
    jacobiHilbertBasis m n = normalizedJacobiVector m n :=
  congrFun (HilbertBasis.coe_mk _ _) n

def jacobiFourier (m : ℤ) : JacobiHilbert m ≃ₗᵢ[ℂ] AngularCoefficients :=
  (jacobiHilbertBasis m).repr

end
end ExtremalKerr.AngularSpectral
