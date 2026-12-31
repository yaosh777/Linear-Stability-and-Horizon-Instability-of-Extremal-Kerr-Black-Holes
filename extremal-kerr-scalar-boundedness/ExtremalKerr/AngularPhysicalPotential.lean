import ExtremalKerr.AngularOperatorRepresentation
import ExtremalKerr.AngularCoordinates
import ExtremalKerr.AngularResolvent

/-! Multiplication by the physical angular potential in the spherical coefficient space. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Polynomial Set

def cosineSquared (x : ClosedCosineInterval) : ℂ := ((x:ℝ):ℂ)^2

theorem cosineSquared_bound (x : ClosedCosineInterval) : ‖cosineSquared x‖ ≤ 1 := by
  rw [cosineSquared,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (sq_le_one_iff_abs_le_one (x:ℝ)).mpr (abs_le.mpr x.property)

private theorem cosineSquared_memLp {m : ℤ} (u : JacobiHilbert m) :
    MemLp (fun x => cosineSquared x*u x) 2 (jacobiMeasure m) := by
  have hc : Continuous cosineSquared := by unfold cosineSquared; fun_prop
  apply (Lp.memLp u).of_le_mul (c := 1) (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall fun x => by
    change ‖cosineSquared x*u x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (cosineSquared_bound x) (norm_nonneg _)

private def cosineSquaredVector {m : ℤ} (u : JacobiHilbert m) : JacobiHilbert m :=
  (cosineSquared_memLp u).toLp (fun x => cosineSquared x*u x)

private theorem cosineSquaredVector_ae {m : ℤ} (u : JacobiHilbert m) :
    cosineSquaredVector u =ᵐ[jacobiMeasure m] fun x => cosineSquared x*u x :=
  MemLp.coeFn_toLp _

def jacobiCosineSquared (m : ℤ) : JacobiHilbert m →L[ℂ] JacobiHilbert m :=
  LinearMap.mkContinuous
    { toFun := cosineSquaredVector
      map_add' u v := by
        apply Lp.ext
        filter_upwards [cosineSquaredVector_ae (u+v),cosineSquaredVector_ae u,cosineSquaredVector_ae v,
          Lp.coeFn_add u v,Lp.coeFn_add (cosineSquaredVector u) (cosineSquaredVector v)] with x ha hu hv hm hn
        rw [ha,hm,hn]
        simp only [Pi.add_apply]
        rw [hu,hv,mul_add]
      map_smul' a u := by
        apply Lp.ext
        filter_upwards [cosineSquaredVector_ae (a • u),cosineSquaredVector_ae u,Lp.coeFn_smul a u,
          Lp.coeFn_smul a (cosineSquaredVector u)] with x ha hu hs ht
        simp only [RingHom.id_apply]
        rw [ha,ht,hs,Pi.smul_apply,Pi.smul_apply,hu,smul_eq_mul,smul_eq_mul]
        ring } 1 (fun u => Lp.norm_le_mul_norm_of_ae_le_mul
      ((cosineSquaredVector_ae u).mono fun x hx => by
        change ‖cosineSquaredVector u x‖ ≤ _
        rw [hx,norm_mul]
        exact mul_le_mul_of_nonneg_right (cosineSquared_bound x) (norm_nonneg _)))

theorem jacobiCosineSquared_ae (m : ℤ) (u : JacobiHilbert m) :
    jacobiCosineSquared m u =ᵐ[jacobiMeasure m] fun x => cosineSquared x*u x :=
  cosineSquaredVector_ae u

theorem jacobiCosineSquared_norm_le (m : ℤ) : ‖jacobiCosineSquared m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem jacobiCosineSquared_polynomial (m : ℤ) (p : ℂ[X]) :
    jacobiCosineSquared m (polynomialToHilbert m p) = polynomialToHilbert m (X^2*p) := by
  have hRep (q : ℂ[X]) : polynomialToHilbert m q =ᵐ[jacobiMeasure m] (intervalPolynomial q : ClosedCosineInterval → ℂ) :=
    (intervalPolynomial q).coeFn_toLp (p := 2) (𝕜 := ℂ) (jacobiMeasure m)
  apply Lp.ext
  filter_upwards [jacobiCosineSquared_ae m (polynomialToHilbert m p),hRep p,hRep (X^2*p)] with x h hp hq
  simp only [h,hp,hq,intervalPolynomial_apply,cosineSquared,eval_mul,eval_pow,eval_X]

def coefficientCosineSquared (m : ℤ) : CoefficientEnd :=
  (jacobiFourier m).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((jacobiCosineSquared m).comp (jacobiFourier m).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem coefficientCosineSquared_norm_le (m : ℤ) : ‖coefficientCosineSquared m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖jacobiFourier m (jacobiCosineSquared m ((jacobiFourier m).symm u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,one_mul]
  exact ((jacobiCosineSquared m).le_of_opNorm_le (jacobiCosineSquared_norm_le m) _).trans_eq
    (by rw [one_mul,LinearIsometryEquiv.norm_map])

theorem coefficientCosineSquared_intertwines (m : ℤ) (u : JacobiHilbert m) :
    coefficientCosineSquared m (jacobiFourier m u) = jacobiFourier m (jacobiCosineSquared m u) := by
  change jacobiFourier m (jacobiCosineSquared m ((jacobiFourier m).symm (jacobiFourier m u))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem kerrAngularPerturbation_physical_norm (M : ℝ) (m : ℤ) (ζ : ℂ) :
    ‖kerrAngularPerturbation M (coefficientCosineSquared m) ζ‖ ≤ M^2*‖ζ‖^2 :=
  kerrAngularPerturbation_bound M (coefficientCosineSquared_norm_le m) ζ

theorem polarLift_cosineSquared (k : ℕ) (p : ℝ → ℂ) (θ : ℝ) :
    polarLift k (fun x => (x:ℂ)^2*p x) θ = (Real.cos θ:ℂ)^2*polarLift k p θ := by
  unfold polarLift
  ring

theorem kerrAngularPerturbation_polynomial (M : ℝ) (m : ℤ) (ζ : ℂ) (p : ℂ[X]) :
    kerrAngularPerturbation M (coefficientCosineSquared m) ζ (sphericalPolynomialCoefficients m p) =
      sphericalPolynomialCoefficients m ((-(M:ℂ)^2*ζ^2) • (X^2*p)) := by
  rw [map_smul]
  change (-(M:ℂ)^2*ζ^2) • coefficientCosineSquared m (jacobiFourier m (polynomialToHilbert m p)) =
    (-(M:ℂ)^2*ζ^2) • jacobiFourier m (polynomialToHilbert m (X^2*p))
  rw [coefficientCosineSquared_intertwines,jacobiCosineSquared_polynomial]

theorem kerrAngularOperator_polynomial (M : ℝ) (m : ℤ) (ζ : ℂ) (p : ℂ[X]) :
    let u := sphericalPolynomialCoefficients m p
    ∃ h : SphericalDomain m u,
      sphericalOperator m u h+kerrAngularPerturbation M (coefficientCosineSquared m) ζ u =
        sphericalPolynomialCoefficients m
          (complexJacobiOperator m p+(-(M:ℂ)^2*ζ^2) • (X^2*p)) := by
  obtain ⟨h,he⟩ := sphericalPolynomialCoefficients_operator m p
  exact ⟨h,by rw [he,kerrAngularPerturbation_polynomial,map_add]⟩

end
end ExtremalKerr.AngularSpectral
