import ExtremalKerr.AngularHilbertBasis
import ExtremalKerr.AngularPolarNorm

/-! The normalized spherical modes solve the original polar equation at zero frequency. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Polynomial MeasureTheory Set
open scoped Real InnerProductSpace

def normalizedJacobiProfile (m : ℤ) (n j : ℕ) (x : ℝ) : ℂ :=
  (‖jacobiVector m n‖:ℂ)⁻¹ * (((derivative^[j]) (jacobiPolynomial m n)).eval x : ℝ)

theorem normalizedJacobiProfile_deriv (m : ℤ) (n j : ℕ) (x : ℝ) :
    HasDerivAt (normalizedJacobiProfile m n j) (normalizedJacobiProfile m n (j+1) x) x := by
  have hd := (((derivative^[j]) (jacobiPolynomial m n)).hasDerivAt x).ofReal_comp.const_mul
    ((‖jacobiVector m n‖:ℂ)⁻¹)
  unfold normalizedJacobiProfile
  rw [Function.iterate_succ_apply']
  exact hd

theorem normalizedJacobiProfile_continuous (m : ℤ) (n j : ℕ) :
    Continuous (normalizedJacobiProfile m n j) :=
  continuous_iff_continuousAt.mpr fun x => (normalizedJacobiProfile_deriv m n j x).continuousAt

theorem normalizedJacobiProfile_equation (m : ℤ) (n : ℕ) (x : ℝ) :
    jacobiExpression m.natAbs (normalizedJacobiProfile m n 0) (normalizedJacobiProfile m n 1)
      (normalizedJacobiProfile m n 2) x = (sphericalValue m n : ℂ)*normalizedJacobiProfile m n 0 x := by
  have he := congrArg (fun u : ℝ[X] => ((u.eval x : ℝ) : ℂ)) (jacobiPolynomial_eigen m n)
  simp only [jacobiOperator_apply,smul_eq_C_mul,eval_add,eval_mul,eval_C,eval_neg,eval_sub,
    eval_one,eval_pow,eval_X,ofReal_add,ofReal_mul,ofReal_neg,ofReal_sub,ofReal_one,ofReal_pow,
    ofReal_natCast,ofReal_ofNat] at he
  simp only [jacobiExpression,normalizedJacobiProfile,Function.iterate_zero_apply,
    Function.iterate_one,Function.iterate_succ_apply' derivative 1]
  linear_combination (‖jacobiVector m n‖:ℂ)⁻¹ * he

def sphericalPolarMode (m : ℤ) (n : ℕ) : ℝ → ℂ :=
  polarLift m.natAbs (normalizedJacobiProfile m n 0)

def sphericalPolarSlope (m : ℤ) (n : ℕ) : ℝ → ℂ :=
  polarSlope m.natAbs (normalizedJacobiProfile m n 0) (normalizedJacobiProfile m n 1)

theorem sphericalPolarMode_mass (m : ℤ) (n : ℕ) :
    (∫ t, Radial.mass (sphericalPolarMode m n) t ∂Radial.polarMeasure) = 1 := by
  rw [sphericalPolarMode,polarLift_mass]
  have hInner := congrArg Complex.re (jacobiVector_inner m n n)
  change RCLike.re ⟪jacobiVector m n,jacobiVector m n⟫_ℂ = _ at hInner
  rw [← norm_sq_eq_re_inner] at hInner
  simp only [ofReal_re] at hInner
  have he (x : ℝ) : weightReal m x*normSq (normalizedJacobiProfile m n 0 x) =
      (‖jacobiVector m n‖^2)⁻¹ * (weightReal m x*(jacobiPolynomial m n).eval x*(jacobiPolynomial m n).eval x) := by
    simp only [normalizedJacobiProfile,Function.iterate_zero_apply,normSq_mul,normSq_inv,
      normSq_ofReal]
    ring
  simp_rw [he,intervalIntegral.integral_const_mul,← hInner]
  exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (jacobiVector_ne_zero m n)))

theorem sphericalPolarMode_eigenfunction (M : ℝ) (m : ℤ) (n : ℕ) :
    Radial.Eigenfunction M (m:ℝ) 0 (sphericalValue m n : ℂ)
      (sphericalPolarMode m n) (sphericalPolarSlope m n) := by
  have hP := normalizedJacobiProfile_continuous m n 0
  have hQ := normalizedJacobiProfile_continuous m n 1
  have hC : Continuous (sphericalPolarMode m n) := by
    unfold sphericalPolarMode polarLift
    fun_prop
  have hC' : Continuous (sphericalPolarSlope m n) := by
    unfold sphericalPolarSlope polarSlope
    fun_prop
  refine ⟨hC.continuousOn,hC'.continuousOn,?_,?_,sphericalPolarMode_mass m n,?_⟩
  · intro θ _
    exact polarLift_deriv (normalizedJacobiProfile_deriv m n 0 (Real.cos θ))
  · intro θ hθ
    have he := normalizedJacobiProfile_equation m n (Real.cos θ)
    have h := polarLift_kerr_equation (M := M) (ζ := 0) (m := m) hθ
      (normalizedJacobiProfile_deriv m n 0 (Real.cos θ)) (normalizedJacobiProfile_deriv m n 1 (Real.cos θ))
      (by simpa using he)
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero,sub_zero,
      sphericalPolarMode,sphericalPolarSlope] using h
  · exact polarLift_finite_energy m hP hQ

end
end ExtremalKerr.AngularSpectral
