import ExtremalKerr.AngularHilbertBasis

/-! Diagonalization of the spherical differential expression on its polynomial core. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Polynomial Set
open scoped Classical ENNReal Topology

def complexJacobiOperator (m : ℤ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := -(1-X^2)*p.derivative.derivative+
    C (2*((m.natAbs:ℂ)+1))*X*p.derivative+C ((m.natAbs:ℂ)*((m.natAbs:ℂ)+1))*p
  map_add' p q := by simp only [derivative_add,mul_add]; ring
  map_smul' c p := by simp only [Polynomial.smul_eq_C_mul,RingHom.id_apply,derivative_C_mul]; ring

theorem complexJacobiOperator_map (m : ℤ) (p : ℝ[X]) :
    complexJacobiOperator m (p.map Complex.ofRealHom) =
      (jacobiOperator m p).map Complex.ofRealHom := by
  change -(1-X^2)*(p.map Complex.ofRealHom).derivative.derivative+
    C (2*((m.natAbs:ℂ)+1))*X*(p.map Complex.ofRealHom).derivative+
    C ((m.natAbs:ℂ)*((m.natAbs:ℂ)+1))*(p.map Complex.ofRealHom) = _
  simp only [jacobiOperator_apply,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_neg,
    Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,
    derivative_map,map_mul,map_add,map_ofNat,map_one,map_natCast,Polynomial.map_natCast,Polynomial.map_ofNat]

theorem complexJacobiOperator_eigen (m : ℤ) (n : ℕ) :
    complexJacobiOperator m (jacobiComplexSequence m n) =
      (sphericalValue m n : ℂ) • jacobiComplexSequence m n := by
  change complexJacobiOperator m ((jacobiPolynomial m n).map Complex.ofRealHom) = _
  rw [complexJacobiOperator_map,jacobiPolynomial_eigen,Polynomial.smul_eq_C_mul,Polynomial.map_mul,
    Polynomial.map_C]
  rw [Polynomial.smul_eq_C_mul]
  rfl

def sphericalPolynomialCoefficients (m : ℤ) : ℂ[X] →ₗ[ℂ] AngularCoefficients :=
  (jacobiFourier m).toLinearEquiv.toLinearMap.comp (polynomialToHilbert m)

def normalizedJacobiPolynomial (m : ℤ) (n : ℕ) : ℂ[X] :=
  (‖jacobiVector m n‖:ℂ)⁻¹ • jacobiComplexSequence m n

theorem sphericalPolynomialCoefficients_normalized (m : ℤ) (n : ℕ) :
    sphericalPolynomialCoefficients m (normalizedJacobiPolynomial m n) = lp.single 2 n 1 := by
  change jacobiFourier m (polynomialToHilbert m (_ • jacobiComplexSequence m n)) = _
  rw [map_smul]
  change (jacobiHilbertBasis m).repr (normalizedJacobiVector m n) = _
  rw [← jacobiHilbertBasis_apply]
  exact (jacobiHilbertBasis m).repr_self n

theorem sphericalPolynomialCoefficients_eigen (m : ℤ) (i j : ℕ) :
    sphericalPolynomialCoefficients m (jacobiComplexSequence m i) j =
      if j = i then (‖jacobiVector m i‖:ℂ) else 0 := by
  have h := sphericalPolynomialCoefficients_normalized m i
  rw [normalizedJacobiPolynomial,map_smul] at h
  have hn : (‖jacobiVector m i‖:ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (jacobiVector_ne_zero m i))
  have he : sphericalPolynomialCoefficients m (jacobiComplexSequence m i) =
      (‖jacobiVector m i‖:ℂ) • lp.single 2 i 1 := by
    rw [← h,smul_inv_smul₀ hn]
  rw [he,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  split
  · subst j
    rw [lp.single_apply_self,mul_one]
  · rw [lp.single_apply_ne _ _ _ (by assumption),mul_zero]

theorem sphericalPolynomialCoefficients_operator_apply (m : ℤ) (p : ℂ[X]) (n : ℕ) :
    sphericalPolynomialCoefficients m (complexJacobiOperator m p) n =
      (sphericalValue m n : ℂ)*sphericalPolynomialCoefficients m p n := by
  let S := Submodule.span ℂ (range (jacobiComplexSequence m))
  have hp : p ∈ S := by rw [show S = ⊤ from jacobiComplexSequence_spans m]; exact Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    rw [complexJacobiOperator_eigen,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      sphericalPolynomialCoefficients_eigen]
    split
    · subst n; rfl
    · rw [mul_zero,mul_zero]
  | zero => simp
  | add p q hp hq hP hQ =>
    simp only [map_add,lp.coeFn_add,Pi.add_apply,hP,hQ,mul_add]
  | smul c p hp hP =>
    simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hP]
    ring

theorem sphericalPolynomialCoefficients_operator (m : ℤ) (p : ℂ[X]) :
    ∃ h : SphericalDomain m (sphericalPolynomialCoefficients m p),
      sphericalOperator m (sphericalPolynomialCoefficients m p) h =
        sphericalPolynomialCoefficients m (complexJacobiOperator m p) := by
  have he := funext (sphericalPolynomialCoefficients_operator_apply m p)
  have h : SphericalDomain m (sphericalPolynomialCoefficients m p) := by
    unfold SphericalDomain
    rw [← he]
    exact lp.memℓp _
  exact ⟨h,lp.ext he.symm⟩

/-- Finite spherical sums are dense also in the graph of the diagonal operator. -/
theorem sphericalPolynomial_graph_dense (m : ℤ) (u : AngularCoefficients) (hu : SphericalDomain m u) :
    ∃ p : ℕ → ℂ[X], Tendsto (fun n => sphericalPolynomialCoefficients m (p n)) atTop (𝓝 u) ∧
      Tendsto (fun n => sphericalPolynomialCoefficients m (complexJacobiOperator m (p n)))
        atTop (𝓝 (sphericalOperator m u hu)) := by
  let p := fun N => ∑ i ∈ Finset.range N, (u i) • normalizedJacobiPolynomial m i
  have hp (N : ℕ) :
      sphericalPolynomialCoefficients m (p N) = ∑ i ∈ Finset.range N, lp.single 2 i (u i) := by
    simp only [p,map_sum,map_smul,sphericalPolynomialCoefficients_normalized,← lp.single_smul,smul_eq_mul,mul_one]
  have hq (N : ℕ) :
      sphericalPolynomialCoefficients m (complexJacobiOperator m (p N)) =
        ∑ i ∈ Finset.range N, lp.single 2 i (sphericalOperator m u hu i) := by
    have hEig (i : ℕ) : complexJacobiOperator m (normalizedJacobiPolynomial m i) =
        (sphericalValue m i : ℂ) • normalizedJacobiPolynomial m i := by
      unfold normalizedJacobiPolynomial
      rw [map_smul,complexJacobiOperator_eigen,smul_comm]
    simp only [p,map_sum,map_smul,hEig,sphericalPolynomialCoefficients_normalized,
      sphericalOperator_apply,← lp.single_smul,smul_eq_mul,mul_one]
    exact Finset.sum_congr rfl (fun i _ => congrArg (lp.single 2 i) (mul_comm _ _))
  refine ⟨p,?_,?_⟩
  · simpa only [hp] using (lp.hasSum_single (by norm_num) u).tendsto_sum_nat
  · simpa only [hq] using (lp.hasSum_single (by norm_num) (sphericalOperator m u hu)).tendsto_sum_nat

theorem sphericalPolynomial_graph_closed (m : ℤ) {p : ℕ → ℂ[X]} {u v : AngularCoefficients}
    (hu : Tendsto (fun n => sphericalPolynomialCoefficients m (p n)) atTop (𝓝 u))
    (hv : Tendsto (fun n => sphericalPolynomialCoefficients m (complexJacobiOperator m (p n))) atTop (𝓝 v)) :
    ∃ h : SphericalDomain m u, sphericalOperator m u h = v := by
  have he (n : ℕ) : v n = (sphericalValue m n : ℂ)*u n := by
    let L := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n
    have hV := (L.continuous.tendsto v).comp hv
    have hU := ((L.continuous.tendsto u).comp hu).const_mul (sphericalValue m n : ℂ)
    exact tendsto_nhds_unique hV (hU.congr' (Eventually.of_forall fun k =>
      (sphericalPolynomialCoefficients_operator_apply m (p k) n).symm))
  have hd : SphericalDomain m u := by
    unfold SphericalDomain
    rw [← funext he]
    exact lp.memℓp _
  exact ⟨hd,lp.ext (funext fun n => (he n).symm)⟩

open scoped InnerProductSpace ComplexConjugate

theorem sphericalOperator_inner_symm (m : ℤ) (u v : AngularCoefficients)
    (hu : SphericalDomain m u) (hv : SphericalDomain m v) :
    ⟪sphericalOperator m u hu,v⟫_ℂ = ⟪u,sphericalOperator m v hv⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (sphericalOperator m u hu) v
  have h' := lp.hasSum_inner (𝕜 := ℂ) u (sphericalOperator m v hv)
  have he (j : ℕ) : ⟪sphericalOperator m u hu j,v j⟫_ℂ =
      ⟪u j,sphericalOperator m v hv j⟫_ℂ := by
    simp only [sphericalOperator_apply,RCLike.inner_apply',map_mul,conj_ofReal]
    ring
  rw [funext he] at h
  exact h.unique h'

end
end ExtremalKerr.AngularSpectral
