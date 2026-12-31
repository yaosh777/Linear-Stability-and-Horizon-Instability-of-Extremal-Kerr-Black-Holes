import ExtremalKerr.AngularEndpointRegularity
import Mathlib.Analysis.Complex.Liouville

/-! The differential action on analytic angular profiles obtained by spherical summation. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Metric MeasureTheory Polynomial Set
open scoped Topology

/-- The spherical angular expression in the cosine coordinate after factoring the polar weight. -/
def jacobiDifferential (m : ℤ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(1-z^2)*deriv (deriv g) z+2*((m.natAbs:ℂ)+1)*z*deriv g z+
    (m.natAbs:ℂ)*((m.natAbs:ℂ)+1)*g z

private theorem jacobiSeriesTerm_first (m : ℤ) (u : AngularCoefficients) (n : ℕ) :
    deriv (jacobiSeriesTerm m u n) = fun z => u n * (normalizedJacobiPolynomial m n).derivative.eval z := by
  ext z
  change deriv (fun x : ℂ => u n*(normalizedJacobiPolynomial m n).eval x) z = _
  rw [deriv_const_mul_field,Polynomial.deriv]

private theorem jacobiSeriesTerm_second (m : ℤ) (u : AngularCoefficients) (n : ℕ) :
    deriv (deriv (jacobiSeriesTerm m u n)) =
      fun z => u n * (normalizedJacobiPolynomial m n).derivative.derivative.eval z := by
  ext z
  simp only [jacobiSeriesTerm_first,deriv_const_mul_field,Polynomial.deriv]

private theorem jacobiSeriesTerm_eigen (m : ℤ) (u : AngularCoefficients) (n : ℕ) (z : ℂ) :
    jacobiDifferential m (jacobiSeriesTerm m u n) z =
      (sphericalValue m n:ℂ)*u n*(normalizedJacobiPolynomial m n).eval z := by
  let p := normalizedJacobiPolynomial m n
  have hEig : complexJacobiOperator m p = (sphericalValue m n:ℂ) • p := by
    unfold p normalizedJacobiPolynomial
    rw [map_smul,complexJacobiOperator_eigen,smul_comm]
  have hh := congrArg (Polynomial.eval z) hEig
  change (-(1-X^2)*p.derivative.derivative+C (2*((m.natAbs:ℂ)+1))*X*p.derivative+
    C ((m.natAbs:ℂ)*((m.natAbs:ℂ)+1))*p).eval z = _ at hh
  simp only [eval_add,eval_neg,eval_sub,eval_one,eval_X,eval_mul,eval_pow,eval_C,
    smul_eq_C_mul] at hh
  rw [jacobiDifferential,jacobiSeriesTerm_second,jacobiSeriesTerm_first,jacobiSeriesTerm]
  change _ = _ * u n * p.eval z
  linear_combination u n * hh

private theorem jacobiSeries_hasSum_spherical (m : ℤ) (u : AngularCoefficients)
    (hu : ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    HasSum (fun n => (sphericalValue m n:ℂ)*u n*(normalizedJacobiPolynomial m n).eval z)
      (jacobiDifferential m (jacobiSeries m u) z) := by
  obtain ⟨b,hb,h⟩ := jacobiSeries_majorant m u hu
  let F := jacobiSeriesTerm m u
  have hF (n : ℕ) : Differentiable ℂ (F n) :=
    (differentiable_const (u n)).mul (normalizedJacobiPolynomial m n).differentiable
  have hD (n : ℕ) : Differentiable ℂ (deriv (F n)) := by
    rw [show deriv (F n) = _ from jacobiSeriesTerm_first m u n]
    exact (differentiable_const (u n)).mul (normalizedJacobiPolynomial m n).derivative.differentiable
  have hB (n : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) 2) : ‖F n w‖ ≤ b n :=
    h n w (le_of_lt (by simpa only [mem_ball,dist_zero_right] using hw))
  have hSmall : z ∈ ball (0:ℂ) (3/2) := by rw [mem_ball,dist_zero_right]; linarith
  have hSub : ball (0:ℂ) (3/2) ⊆ ball (0:ℂ) 2 := ball_subset_ball (by norm_num)
  have hD₁ (w : ℂ) (hw : w ∈ ball (0:ℂ) 2) :
      HasSum (fun n => deriv (F n) w) (deriv (jacobiSeries m u) w) :=
    Complex.hasSum_deriv_of_summable_norm hb (fun n => (hF n).differentiableOn)
      isOpen_ball hB hw
  have hDB (n : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/2)) : ‖deriv (F n) w‖ ≤ 2*b n := by
    have hw' : ‖w‖ < 3/2 := by simpa only [mem_ball,dist_zero_right] using hw
    have hnorm (v : ℂ) (hv : v ∈ sphere w (1/2)) : ‖F n v‖ ≤ b n := by
      have hv' : ‖v-w‖ = 1/2 := by simpa only [mem_sphere,dist_eq_norm] using hv
      have he := norm_add_le (v-w) w
      rw [sub_add_cancel,hv'] at he
      exact h n v (by linarith)
    have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/2)
      (hF n).differentiableOn.diffContOnCl hnorm
    convert hh using 1; ring
  have hEq : EqOn (fun w : ℂ => ∑' n, deriv (F n) w) (deriv (jacobiSeries m u)) (ball (0:ℂ) (3/2)) :=
    fun w hw => (hD₁ w (hSub hw)).tsum_eq
  have hTwice := Complex.hasSum_deriv_of_summable_norm (hb.mul_left 2) (fun n => (hD n).differentiableOn)
    isOpen_ball hDB hSmall
  rw [Filter.EventuallyEq.deriv_eq (hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hSmall))] at hTwice
  have hZero : HasSum (fun n => F n z) (jacobiSeries m u z) :=
    ((hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hB n z (hSub hSmall))).of_norm).hasSum
  have hAll := ((hTwice.mul_left (-(1-z^2))).add
    ((hD₁ z (hSub hSmall)).mul_left (2*((m.natAbs:ℂ)+1)*z))).add
      (hZero.mul_left ((m.natAbs:ℂ)*((m.natAbs:ℂ)+1)))
  change HasSum (fun n => jacobiDifferential m (F n) z) (jacobiDifferential m (jacobiSeries m u) z) at hAll
  simpa only [F,jacobiSeriesTerm_eigen] using hAll

theorem jacobiSeries_sphericalOperator (m : ℤ) (u : AngularCoefficients)
    (hDom : SphericalDomain m u)
    (hu : ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    jacobiSeries m (sphericalOperator m u hDom) z = jacobiDifferential m (jacobiSeries m u) z :=
  (jacobiSeries_hasSum_spherical m u hu z hz).tsum_eq

private theorem sphericalOperator_exponential (m : ℤ) (u : AngularCoefficients) (hDom : SphericalDomain m u)
    (hu : ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C) :
    ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖sphericalOperator m u hDom n‖ ≤ C := by
  intro a ha
  have h3 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  obtain ⟨C,hC,h⟩ := hu (a*Real.exp 2) (lt_of_lt_of_le ha (le_mul_of_one_le_right (by linarith) h3))
  let d : ℝ := m.natAbs+1
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨Real.exp (2*d)*C,by positivity,?_⟩
  intro n
  have hE : sphericalValue m n ≤ Real.exp (2*d)*(Real.exp 2)^n := by
    rw [← Real.exp_nat_mul,← Real.exp_add,show 2*d+(n:ℝ)*2 = 2*(d+n) by ring,
      two_mul,Real.exp_add,← pow_two]
    have hdn : 0 ≤ d+n := by positivity
    calc
      sphericalValue m n ≤ (d+n)^2 := by
        unfold sphericalValue
        rw [show (m.natAbs:ℝ)+n+1 = d+n by dsimp [d]; ring, pow_two]
        apply mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) hdn
      _ ≤ _ := pow_le_pow_left₀ hdn ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) 2
  change a^n*‖(sphericalValue m n:ℂ)*u n‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sphericalValue_nonneg m n)]
  calc
    _ ≤ a^n*(Real.exp (2*d)*(Real.exp 2)^n*‖u n‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (norm_nonneg _)) (by positivity)
    _ = Real.exp (2*d)*((a*Real.exp 2)^n*‖u n‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h n) (Real.exp_nonneg _)

/-- The abstract angular action equals the classical differential expression on the analytic profile. -/
theorem jacobiFourier_angularOperator_ae (m : ℤ) (σ : ℂ) (u : AngularCoefficients)
    (hDom : SphericalDomain m u)
    (hu : ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C) :
    (jacobiFourier m).symm (sphericalOperator m u hDom + σ • coefficientCosineSquared m u)
      =ᵐ[jacobiMeasure m] fun x : ClosedCosineInterval =>
        jacobiDifferential m (jacobiSeries m u) (x:ℝ) + σ*(x:ℝ)^2*jacobiSeries m u (x:ℝ) := by
  let E := jacobiFourier m
  let v := sphericalOperator m u hDom
  let w := jacobiCosineSquared m (E.symm u)
  obtain ⟨_,he⟩ := jacobiFourier_analytic m u hu
  obtain ⟨_,hv⟩ := jacobiFourier_analytic m v (sphericalOperator_exponential m u hDom hu)
  have hV : (jacobiFourier m).symm (coefficientCosineSquared m u) = w := by
    change E.symm (coefficientCosineSquared m u) = _
    rw [← E.apply_symm_apply u,coefficientCosineSquared_intertwines,E.symm_apply_apply]
  rw [map_add,map_smul,hV]
  filter_upwards [he,hv,jacobiCosineSquared_ae m (E.symm u),Lp.coeFn_smul σ w,
    Lp.coeFn_add (E.symm v) (σ • w)] with x h₁ h₂ h₃ h₄ h₅
  have hx : ‖((x:ℝ):ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le]; exact x.property
  change ((E.symm v + σ • w : JacobiHilbert m) x) = _
  rw [h₅,Pi.add_apply,h₄,Pi.smul_apply,smul_eq_mul]
  change w x = _ at h₃
  change E.symm u x = _ at h₁
  rw [h₂,jacobiSeries_sphericalOperator m u hDom hu hx,h₃,h₁,cosineSquared]
  ring

end
end ExtremalKerr.AngularSpectral
