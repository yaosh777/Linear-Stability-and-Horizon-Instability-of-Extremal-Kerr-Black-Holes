import ExtremalKerr.AngularBandwidth

/-! Taylor coefficients at the pole and bounds for the normalized Jacobi polynomials. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Polynomial Set MeasureTheory
open scoped InnerProductSpace

private def shiftedJacobi (m : ℤ) (n : ℕ) : ℝ[X] := (jacobiPolynomial m n).comp (X+1)

private theorem shiftedJacobi_naturalDegree (m : ℤ) (n : ℕ) :
    (shiftedJacobi m n).natDegree = n := by
  rw [shiftedJacobi,natDegree_comp,← C_1,natDegree_X_add_C,mul_one]
  exact natDegree_eq_of_degree_eq_some (jacobiPolynomial_degree m n)

private theorem shiftedJacobi_equation (m : ℤ) (n : ℕ) :
    let q := shiftedJacobi m n
    (X^2+2*X)*q.derivative.derivative +
      C (2*((m.natAbs:ℝ)+1))*(X+1)*q.derivative +
      C ((m.natAbs:ℝ)*((m.natAbs:ℝ)+1))*q = C (sphericalValue m n)*q := by
  have h := congrArg (fun p : ℝ[X] => p.comp (X+1)) (jacobiPolynomial_eigen m n)
  simp only [jacobiOperator_apply,smul_eq_C_mul,add_comp,mul_comp,neg_comp,sub_comp,
    C_comp,one_comp,pow_comp,X_comp] at h
  simp only [shiftedJacobi,derivative_comp,derivative_add,derivative_X,derivative_one,
    add_zero,one_mul]
  rw [← h]
  ring

private theorem coeff_X_derivative (p : ℝ[X]) (i : ℕ) :
    (X*p.derivative).coeff i = i*p.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring

private theorem coeff_X_sq_derivative (p : ℝ[X]) (i : ℕ) :
    (X^2*p.derivative.derivative).coeff i = i*((i:ℝ)-1)*p.coeff i := by
  rcases i with _|_ | i
  · rw [coeff_X_pow_mul']; norm_num
  · rw [coeff_X_pow_mul']; norm_num
  · rw [coeff_X_pow_mul,coeff_derivative,coeff_derivative]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private theorem shiftedJacobi_recurrence (m : ℤ) (n i : ℕ) :
    let q := shiftedJacobi m n
    2*((i:ℝ)+1)*((i:ℝ)+m.natAbs+1)*q.coeff (i+1) =
      (sphericalValue m n-sphericalValue m i)*q.coeff i := by
  dsimp only
  let q := shiftedJacobi m n
  have h := congrArg (fun p : ℝ[X] => p.coeff i) (shiftedJacobi_equation m n)
  change ((X^2+2*X)*q.derivative.derivative +
      C (2*((m.natAbs:ℝ)+1))*(X+1)*q.derivative +
      C ((m.natAbs:ℝ)*((m.natAbs:ℝ)+1))*q).coeff i =
    (C (sphericalValue m n)*q).coeff i at h
  simp only [add_mul,one_mul,coeff_add,coeff_C_mul, show (2 : ℝ[X]) = C (2:ℝ) by rw [map_ofNat],
    mul_assoc,coeff_X_sq_derivative,coeff_X_derivative,coeff_derivative] at h
  change 2*((i:ℝ)+1)*((i:ℝ)+m.natAbs+1)*q.coeff (i+1) =
    (sphericalValue m n-sphericalValue m i)*q.coeff i
  unfold sphericalValue at *
  linear_combination h

private theorem shiftedJacobi_coefficient_bound (m : ℤ) (n i : ℕ) :
    let q := shiftedJacobi m n
    let d : ℝ := m.natAbs+n+1
    ‖q.coeff i‖ ≤ ‖q.coeff 0‖ * (d^i/(i.factorial:ℝ))^2 := by
  dsimp only
  let q := shiftedJacobi m n
  let d : ℝ := m.natAbs+n+1
  change ‖q.coeff i‖ ≤ ‖q.coeff 0‖*(d^i/(i.factorial:ℝ))^2
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases h : i < n
    · have hdi : 0 ≤ sphericalValue m n-sphericalValue m i :=
        sub_nonneg.mpr ((sphericalValue_strictMono m).monotone h.le)
      have hdn : sphericalValue m n-sphericalValue m i ≤ d^2 := by
        have h0 := sphericalValue_nonneg m i
        have h1 : sphericalValue m n ≤ d^2 := by
          unfold sphericalValue d
          nlinarith only [show (0:ℝ) ≤ m.natAbs by positivity, show (0:ℝ) ≤ n by positivity]
        linarith
      have hD' : ((i:ℝ)+1)^2 ≤ 2*((i:ℝ)+1)*((i:ℝ)+m.natAbs+1) := by
        nlinarith only [show (0:ℝ) ≤ (i:ℝ)^2 by positivity,
          show (0:ℝ) ≤ i by positivity, show (0:ℝ) ≤ m.natAbs by positivity,
          show (0:ℝ) ≤ (i:ℝ)*(m.natAbs:ℝ) by positivity]
      have hh := congrArg (fun x : ℝ => ‖x‖) (shiftedJacobi_recurrence m n i)
      change ‖2*((i:ℝ)+1)*((i:ℝ)+m.natAbs+1)*q.coeff (i+1)‖ =
        ‖(sphericalValue m n-sphericalValue m i)*q.coeff i‖ at hh
      simp only [norm_mul,Real.norm_of_nonneg hdi,show ‖(2:ℝ)‖ = 2 by norm_num,
        Real.norm_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity),
        Real.norm_of_nonneg (show 0 ≤ (i:ℝ)+m.natAbs+1 by positivity)] at hh
      have hi : 0 < (i:ℝ)+1 := by positivity
      apply (le_of_mul_le_mul_right · (pow_pos hi 2))
      calc
        ‖q.coeff (i+1)‖ * ((i:ℝ)+1)^2 ≤
            (2*((i:ℝ)+1)*((i:ℝ)+m.natAbs+1))*‖q.coeff (i+1)‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hD' (norm_nonneg _)
        _ = (sphericalValue m n-sphericalValue m i)*‖q.coeff i‖ := hh
        _ ≤ d^2 * (‖q.coeff 0‖ * (d^i/(i.factorial:ℝ))^2) := by
          exact mul_le_mul hdn ih (norm_nonneg _) (sq_nonneg _)
        _ = (‖q.coeff 0‖*(d^(i+1)/((i+1).factorial:ℝ))^2)*((i:ℝ)+1)^2 := by
          rw [Nat.factorial_succ,pow_succ d]
          push_cast
          field_simp
          rw [pow_succ d]
          ring
    · have hdq : q.natDegree < i+1 := by
        change (shiftedJacobi m n).natDegree < i+1
        rw [shiftedJacobi_naturalDegree]
        omega
      rw [coeff_eq_zero_of_natDegree_lt hdq,norm_zero]
      positivity

private def jacobiGrowth (m : ℤ) (n : ℕ) : ℝ := Real.exp (3*((m.natAbs:ℝ)+n+1))

private theorem jacobiGrowth_ge_one (m : ℤ) (n : ℕ) : 1 ≤ jacobiGrowth m n := by
  unfold jacobiGrowth
  exact Real.one_le_exp (by positivity)

private theorem shiftedJacobi_sum_bound (m : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), ‖(shiftedJacobi m n).coeff i‖ ≤
      ‖(shiftedJacobi m n).coeff 0‖ * jacobiGrowth m n := by
  let d : ℝ := m.natAbs+n+1
  let q := shiftedJacobi m n
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hn : (n:ℝ)+1 ≤ Real.exp d := by
    have he := Real.add_one_le_exp d
    dsimp [d] at he
    linarith only [he,show (0:ℝ) ≤ m.natAbs by positivity]
  have hc (i : ℕ) : ‖q.coeff i‖ ≤ ‖q.coeff 0‖ * Real.exp (2*d) := by
    apply (shiftedJacobi_coefficient_bound m n i).trans
    have h := Real.pow_div_factorial_le_exp d hd0 i
    rw [two_mul,Real.exp_add,← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (norm_nonneg _)
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), ‖q.coeff 0‖*Real.exp (2*d) := Finset.sum_le_sum (fun i _ => hc i)
    _ = ‖q.coeff 0‖*((n+1:ℝ)*Real.exp (2*d)) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ _ := by
      change ‖q.coeff 0‖*((n+1:ℝ)*Real.exp (2*d)) ≤ ‖q.coeff 0‖*Real.exp (3*d)
      rw [show 3*d = d+2*d by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)) (norm_nonneg _)

private theorem shiftedJacobi_near (m : ℤ) (n : ℕ) {w : ℝ} (hw : ‖w‖ ≤ 1) :
    let q := shiftedJacobi m n
    ‖q.eval w-q.coeff 0‖ ≤ ‖q.coeff 0‖ * jacobiGrowth m n * ‖w‖ := by
  dsimp only
  let q := shiftedJacobi m n
  change ‖q.eval w-q.coeff 0‖ ≤ _
  rw [eval_eq_sum_range,show q.natDegree = n from shiftedJacobi_naturalDegree m n,
    Finset.sum_range_succ',pow_zero,mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖q.coeff (i+1)‖*‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,norm_pow,pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg w) (pow_le_one₀ (norm_nonneg w) hw)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
      apply le_trans _ (shiftedJacobi_sum_bound m n)
      change _ ≤ ∑ i ∈ Finset.range (n+1), ‖q.coeff i‖
      rw [Finset.sum_range_succ']
      exact le_add_of_nonneg_right (norm_nonneg _)

private theorem jacobiGrowth_controls_normalization (m : ℤ) (n : ℕ) :
    ‖(shiftedJacobi m n).coeff 0‖ ≤
      2*(4*jacobiGrowth m n)^(m.natAbs+1)*‖jacobiVector m n‖ := by
  let q := shiftedJacobi m n
  let p := jacobiPolynomial m n
  let H := jacobiGrowth m n
  let e := (4*H)⁻¹
  have hH : 1 ≤ H := jacobiGrowth_ge_one m n
  have he_pos : 0 < e := inv_pos.mpr (by linarith)
  have he : e ≤ 1/4 := by
    rw [← inv_eq_one_div]
    exact inv_anti₀ (by norm_num) (by linarith : 4 ≤ 4*H)
  let f := fun x : ℝ => weightReal m x * p.eval x * p.eval x
  let a := 1-2*e
  let b := 1-e
  let L := e^(m.natAbs) * (‖q.coeff 0‖/2)^2
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hac : -1 ≤ a := by dsimp [a]; linarith
  have hbd : b ≤ 1 := by dsimp [b]; linarith
  have hb : b-a = e := by dsimp [a,b]; ring
  have hC : Continuous f := by unfold f weightReal; fun_prop
  have hNorm : (∫ x in (-1:ℝ)..1, f x) = ‖jacobiVector m n‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),jacobiVector_inner]
    exact (Complex.ofReal_re _).symm
  have hL (x : ℝ) (hx : x ∈ Icc a b) : L ≤ f x := by
    have hx0 : 0 ≤ x := by dsimp [a] at hx; linarith only [hx.1,he]
    have hx1 : x ≤ 1-e := hx.2
    have hxw : ‖x-1‖ = 1-x := by rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]; ring
    have hx2 : ‖x-1‖ ≤ 2*e := by rw [hxw]; have h : 1-2*e ≤ x := hx.1; linarith only [h]
    have hQ := shiftedJacobi_near m n (w := x-1) (hx2.trans (by linarith))
    have hp : q.eval (x-1) = p.eval x := by
      simp [q,shiftedJacobi,eval_comp,p]
    have hHalf : H*(2*e) = 1/2 := by
      dsimp [e]
      field_simp [show H ≠ 0 by linarith] <;> norm_num
    have hP : ‖q.coeff 0‖/2 ≤ ‖p.eval x‖ := by
      have hErr : ‖p.eval x-q.coeff 0‖ ≤ ‖q.coeff 0‖/2 := calc
        _ ≤ ‖q.coeff 0‖*H*‖x-1‖ := by
          change ‖q.eval (x-1)-q.coeff 0‖ ≤ _ at hQ
          rwa [hp] at hQ
        _ ≤ ‖q.coeff 0‖*H*(2*e) := mul_le_mul_of_nonneg_left hx2 (by positivity)
        _ = _ := by rw [mul_assoc,hHalf]; ring
      have he := norm_le_insert' (q.coeff 0) (p.eval x)
      rw [norm_sub_rev] at he
      linarith only [he,hErr]
    have hw : e ≤ 1-x^2 := by
      nlinarith only [hx1, mul_nonneg hx0 (show 0 ≤ 1-x by linarith only [hx1,he_pos])]
    dsimp only [L,f,weightReal]
    rw [mul_assoc,← pow_two,show p.eval x ^ 2 = ‖p.eval x‖^2 by rw [Real.norm_eq_abs,sq_abs]]
    exact mul_le_mul (pow_le_pow_left₀ he_pos.le hw _) (pow_le_pow_left₀ (by positivity) hP 2)
      (by positivity) (pow_nonneg (le_trans he_pos.le hw) _)
  have ha0 : ∀ᵐ x ∂(volume.restrict (Ioc (-1:ℝ) 1)), 0 ≤ f x :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => by
      have h := weightReal_nonneg m (Ioc_subset_Icc_self hx)
      dsimp [f]
      rw [mul_assoc]
      exact mul_nonneg h (mul_self_nonneg _)
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hab (continuous_const.intervalIntegrable a b)
    (hC.intervalIntegrable a b) hL
  have hInt' := intervalIntegral.integral_mono_interval hac hab hbd ha0 (hC.intervalIntegrable (-1) 1)
  have hSq : e^(m.natAbs+1)*(‖q.coeff 0‖/2)^2 ≤ ‖jacobiVector m n‖^2 := by
    rw [intervalIntegral.integral_const,smul_eq_mul,hb] at hInt
    rw [← hNorm,pow_succ' e,mul_assoc]
    exact hInt.trans hInt'
  have hSq' : (e^(m.natAbs+1)*(‖q.coeff 0‖/2))^2 ≤ ‖jacobiVector m n‖^2 := calc
    _ = (e^(m.natAbs+1))^2*(‖q.coeff 0‖/2)^2 := mul_pow _ _ _
    _ ≤ e^(m.natAbs+1)*(‖q.coeff 0‖/2)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ he_pos.le (by linarith))) (by positivity)
    _ ≤ _ := hSq
  have h : e^(m.natAbs+1)*(‖q.coeff 0‖/2) ≤ ‖jacobiVector m n‖ :=
    le_of_sq_le_sq hSq' (norm_nonneg _)
  change ‖q.coeff 0‖ ≤ 2*(4*H)^(m.natAbs+1)*‖jacobiVector m n‖
  have hden : 0 < (4*H)^(m.natAbs+1) := pow_pos (by linarith) _
  rw [show e^(m.natAbs+1) = ((4*H)^(m.natAbs+1))⁻¹ from inv_pow _ _,← div_eq_inv_mul] at h
  have h := (div_le_iff₀ hden).mp h
  linarith only [h]

/-- The normalized polynomial basis has at most exponential growth on a complex neighborhood of the physical interval. -/
theorem normalizedJacobiPolynomial_growth (m : ℤ) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ n z, ‖z‖ ≤ 2 →
      ‖(normalizedJacobiPolynomial m n).eval z‖ ≤ A*B^n := by
  let k := m.natAbs+1
  let D := Real.exp (3*(k:ℝ))
  let b := Real.exp 3
  have hD : 0 < D := Real.exp_pos _
  have hb : 1 ≤ b := Real.one_le_exp (by norm_num)
  refine ⟨2*4^k*D^(k+1),b^(k+1)*3,by positivity,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (by norm_num)
  intro n z hz
  let q := shiftedJacobi m n
  let H := jacobiGrowth m n
  have hH : H = D*b^n := by
    dsimp [H,jacobiGrowth,D,b,k]
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    push_cast
    ring
  have hShift : (q.map Complex.ofRealHom).eval (z-1) = (jacobiComplexSequence m n : ℂ[X]).eval z := by
    change (((jacobiPolynomial m n).comp (X+1)).map Complex.ofRealHom).eval (z-1) =
      ((jacobiPolynomial m n).map Complex.ofRealHom).eval z
    simp [map_comp,eval_comp]
  have hw : ‖z-1‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hQ : ‖(q.map Complex.ofRealHom).eval (z-1)‖ ≤ ‖q.coeff 0‖ * H * 3^n := by
    have hd : (q.map Complex.ofRealHom).natDegree = n := by
      rw [natDegree_map_eq_of_injective Complex.ofReal_injective,shiftedJacobi_naturalDegree]
    rw [eval_eq_sum_range,hd]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), ‖q.coeff i‖*3^n := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul,norm_pow,coeff_map]
        change ‖(q.coeff i : ℂ)‖ * ‖z-1‖^i ≤ _
        rw [Complex.norm_real]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (pow_le_pow_left₀ (norm_nonneg _) hw i).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (shiftedJacobi_sum_bound m n) (by positivity)
  rw [hShift] at hQ
  have hNorm : 0 < ‖jacobiVector m n‖ := norm_pos_iff.mpr (jacobiVector_ne_zero m n)
  unfold normalizedJacobiPolynomial
  rw [smul_eq_C_mul,eval_mul,eval_C,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hNorm.le,
    ← div_eq_inv_mul]
  apply (div_le_iff₀ hNorm).mpr
  calc
    _ ≤ ‖q.coeff 0‖ * H * 3^n := hQ
    _ ≤ (2*(4*H)^k*‖jacobiVector m n‖)*H*3^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (jacobiGrowth_controls_normalization m n)
          (zero_le_one.trans (jacobiGrowth_ge_one m n))) (by positivity)
    _ = 2*4^k*H^(k+1)*3^n*‖jacobiVector m n‖ := by rw [mul_pow,pow_succ H]; ring
    _ = _ := by rw [hH,mul_pow,← pow_mul b,Nat.mul_comm n (k+1),pow_mul,mul_pow]; ring

end
end ExtremalKerr.AngularSpectral
