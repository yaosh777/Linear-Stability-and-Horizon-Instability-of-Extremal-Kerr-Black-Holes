import ExtremalKerr.AngularPhysicalPotential

/-! Local coupling of spherical modes under multiplication by the Kerr angular potential. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

theorem sphericalPolynomialCoefficients_zero_of_degree_lt (m : ℤ) (p : ℂ[X]) {n : ℕ}
    (hp : p.degree < n) : sphericalPolynomialCoefficients m p n = 0 := by
  let L := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).toLinearMap.comp (sphericalPolynomialCoefficients m)
  have hSpan : Submodule.span ℂ (jacobiComplexSequence m '' Iio n) = degreeLT ℂ n :=
    (jacobiComplexSequence m).span_degreeLT (fun j _ => by
      change IsUnit ((jacobiPolynomial m j).map Complex.ofRealHom).leadingCoeff
      rw [((jacobiPolynomial_monic m j).map Complex.ofRealHom).leadingCoeff]
      exact isUnit_one)
  have hKer : Submodule.span ℂ (jacobiComplexSequence m '' Iio n) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro q ⟨i,hi,rfl⟩
    change sphericalPolynomialCoefficients m (jacobiComplexSequence m i) n = 0
    rw [sphericalPolynomialCoefficients_eigen,ite_eq_right (ne_of_gt hi)]
  apply hKer
  rw [hSpan]
  exact mem_degreeLT.mpr hp

theorem coefficientCosineSquared_single_upper (m : ℤ) {i j : ℕ} (h : i+2 < j) :
    coefficientCosineSquared m (lp.single 2 i 1) j = 0 := by
  rw [← sphericalPolynomialCoefficients_normalized m i]
  change coefficientCosineSquared m (jacobiFourier m (polynomialToHilbert m (normalizedJacobiPolynomial m i))) j = 0
  rw [coefficientCosineSquared_intertwines,jacobiCosineSquared_polynomial]
  change sphericalPolynomialCoefficients m (X^2*normalizedJacobiPolynomial m i) j = 0
  apply sphericalPolynomialCoefficients_zero_of_degree_lt
  have hd : (normalizedJacobiPolynomial m i).degree ≤ (i:WithBot ℕ) := by
    unfold normalizedJacobiPolynomial
    exact (degree_smul_le _ _).trans_eq ((jacobiComplexSequence m).degree_eq i)
  calc
    _ ≤ (X^2 : ℂ[X]).degree+(normalizedJacobiPolynomial m i).degree := by rw [degree_mul]
    _ ≤ ((2+i : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow,Nat.cast_add]
      exact add_le_add_right hd _
    _ < _ := by exact_mod_cast (by omega : 2+i < j)

theorem jacobiCosineSquared_symmetric (m : ℤ) (u v : JacobiHilbert m) :
    ⟪jacobiCosineSquared m u,v⟫_ℂ = ⟪u,jacobiCosineSquared m v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [jacobiCosineSquared_ae m u,jacobiCosineSquared_ae m v] with x hu hv
  rw [hu,hv]
  change v x * conj (cosineSquared x*u x) = (cosineSquared x*v x)*conj (u x)
  have hReal : conj (cosineSquared x) = cosineSquared x := by simp [cosineSquared]
  rw [map_mul,hReal]
  ring

theorem coefficientCosineSquared_symmetric (m : ℤ) (u v : AngularCoefficients) :
    ⟪coefficientCosineSquared m u,v⟫_ℂ = ⟪u,coefficientCosineSquared m v⟫_ℂ := by
  let E := jacobiFourier m
  have hU : E (E.symm u) = u := E.apply_symm_apply u
  have hV : E (E.symm v) = v := E.apply_symm_apply v
  rw [← hU,← hV,coefficientCosineSquared_intertwines,coefficientCosineSquared_intertwines,
    E.inner_map_map,E.inner_map_map]
  exact jacobiCosineSquared_symmetric m _ _

theorem coefficientCosineSquared_single_eq_zero (m : ℤ) {i j : ℕ}
    (h : i+2 < j ∨ j+2 < i) : coefficientCosineSquared m (lp.single 2 i 1) j = 0 := by
  rcases h with h|h
  · exact coefficientCosineSquared_single_upper m h
  · have hh := coefficientCosineSquared_symmetric m (lp.single 2 j 1) (lp.single 2 i 1)
    rw [lp.inner_single_left,lp.inner_single_right,coefficientCosineSquared_single_upper m h,inner_zero_left] at hh
    simpa [RCLike.inner_apply] using hh.symm

/-- A coordinate of the bounded multiplier only sees five consecutive coordinates. -/
theorem coefficientCosineSquared_apply_sum (m : ℤ) (u : AngularCoefficients) (n : ℕ) :
    coefficientCosineSquared m u n =
      ∑ j ∈ Finset.Icc (n-2) (n+2), (coefficientCosineSquared m (lp.single 2 j 1) n)*u j := by
  let L := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).comp (coefficientCosineSquared m)
  have hs := L.hasSum (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) u)
  have he (j : ℕ) : L (lp.single 2 j (u j)) =
      (coefficientCosineSquared m (lp.single 2 j 1) n)*u j := by
    have hs' : (u j) • (lp.single 2 j 1 : AngularCoefficients) = lp.single 2 j (u j) := by
      simpa only [smul_eq_mul,mul_one] using
        (lp.single_smul (E := fun _ : ℕ => ℂ) 2 j (u j) 1).symm
    calc
      L (lp.single 2 j (u j)) = L ((u j) • (lp.single 2 j 1 : AngularCoefficients)) := congrArg L hs'.symm
      _ = (u j)*L (lp.single 2 j 1) := by rw [map_smul,smul_eq_mul]
      _ = _ := mul_comm _ _
  simp_rw [he] at hs
  change L u = _
  rw [← hs.tsum_eq,tsum_eq_sum]
  intro j hj
  simp only [Finset.mem_Icc,not_and_or,not_le] at hj
  have hn : j+2 < n ∨ n+2 < j := by omega
  rw [coefficientCosineSquared_single_eq_zero m hn,zero_mul]

theorem coefficientCosineSquared_coordinate_bound (m : ℤ) (u : AngularCoefficients) (n : ℕ) :
    ‖coefficientCosineSquared m u n‖ ≤ ∑ j ∈ Finset.Icc (n-2) (n+2), ‖u j‖ := by
  rw [coefficientCosineSquared_apply_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  have hc : ‖coefficientCosineSquared m (lp.single 2 j 1) n‖ ≤ 1 := by
    apply (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) _ _).trans
    have h := (coefficientCosineSquared m).le_of_opNorm_le (coefficientCosineSquared_norm_le m)
      (lp.single 2 j 1)
    simpa only [one_mul,lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞)),norm_one] using h
  exact mul_le_of_le_one_left (norm_nonneg _) hc

end
end ExtremalKerr.AngularSpectral
