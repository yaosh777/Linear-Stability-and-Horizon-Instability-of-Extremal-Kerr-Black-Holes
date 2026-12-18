import ExtremalKerr.AngularBandwidth
import ExtremalKerr.AngularContourDomain

/-! Rapid decay in the spherical basis on invariant subspaces of the Kerr angular operator. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Metric
open scoped Classical ENNReal

private def coordinateOn (S : Submodule ℂ AngularCoefficients) (n : ℕ) : S →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).comp S.subtypeL

private theorem coordinateOn_norm_le (S : Submodule ℂ AngularCoefficients) (n : ℕ) :
    ‖coordinateOn S n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u : AngularCoefficients) n

private theorem angularInvariant_coordinate (m : ℤ) (σ : ℂ)
    {S : Submodule ℂ AngularCoefficients} (A : S →L[ℂ] S)
    (hA : ∀ u n, (A u : AngularCoefficients) n =
      (sphericalValue m n : ℂ)*(u : AngularCoefficients) n +
        σ*coefficientCosineSquared m (u : AngularCoefficients) n)
    (n : ℕ) :
    sphericalValue m n * ‖coordinateOn S n‖ ≤
      ‖A‖ * ‖coordinateOn S n‖ +
        ‖σ‖ * ∑ j ∈ Finset.Icc (n-2) (n+2), ‖coordinateOn S j‖ := by
  have h := ContinuousLinearMap.opNorm_le_bound
    ((sphericalValue m n : ℂ) • coordinateOn S n)
    (M := ‖A‖ * ‖coordinateOn S n‖ + ‖σ‖ * ∑ j ∈ Finset.Icc (n-2) (n+2), ‖coordinateOn S j‖)
    (by positivity) ?_
  · simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sphericalValue_nonneg m n)] using h
  · intro u
    change ‖(sphericalValue m n : ℂ) * (u : AngularCoefficients) n‖ ≤ _
    rw [← add_sub_cancel_right ((sphericalValue m n : ℂ)*(u : AngularCoefficients) n)
      (σ*coefficientCosineSquared m (u : AngularCoefficients) n), ← hA u n]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,add_mul,mul_assoc ‖σ‖,Finset.sum_mul,mul_comm ‖A‖]
    apply add_le_add
    · exact ((coordinateOn S n).le_opNorm (A u)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg _))
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (coefficientCosineSquared_coordinate_bound m (u : AngularCoefficients) n).trans
        (Finset.sum_le_sum (fun j _ => (coordinateOn S j).le_opNorm u))

/-- Every exponential weight is bounded uniformly in vectors of the invariant subspace. -/
theorem angularInvariant_exponential (m : ℤ) (σ : ℂ)
    {S : Submodule ℂ AngularCoefficients} (A : S →L[ℂ] S)
    (hA : ∀ (u : S) n, (A u : AngularCoefficients) n =
      (sphericalValue m n : ℂ)*(u : AngularCoefficients) n +
        σ*coefficientCosineSquared m (u : AngularCoefficients) n)
    {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : S) n, a^n * ‖(u : AngularCoefficients) n‖ ≤ C * ‖u‖ := by
  let s := fun n => ‖coordinateOn S n‖
  let K := 5*‖σ‖+1
  have hK : 0 < K := by dsimp [K]; positivity
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sphericalValue_tendsto m).eventually_ge_atTop (‖A‖+K*a^2))
  have hTail : ∀ k j : ℕ, N+2*k ≤ j → s j ≤ (a⁻¹)^(2*k) := by
    intro k
    induction k with
    | zero =>
      intro j _
      simpa only [Nat.mul_zero,pow_zero] using coordinateOn_norm_le S j
    | succ k ih =>
      intro j hj
      have hDj := hN j (by omega)
      have hWindow : (Finset.Icc (j-2) (j+2)).card ≤ 5 := by rw [Nat.card_Icc]; omega
      have hsum : (∑ l ∈ Finset.Icc (j-2) (j+2), s l) ≤ 5*(a⁻¹)^(2*k) := by
        calc
          _ ≤ ∑ _l ∈ Finset.Icc (j-2) (j+2), (a⁻¹)^(2*k) := by
            apply Finset.sum_le_sum
            intro l hl
            obtain ⟨hl,_⟩ := Finset.mem_Icc.mp hl
            exact ih l (by omega)
          _ ≤ _ := by
            rw [Finset.sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hWindow) (by positivity)
      have hineq := angularInvariant_coordinate m σ A hA j
      change sphericalValue m j * s j ≤ ‖A‖*s j + ‖σ‖*∑ l ∈ Finset.Icc (j-2) (j+2), s l at hineq
      have hs0 : 0 ≤ s j := norm_nonneg (coordinateOn S j)
      have hProd : K*a^2*s j ≤ K*(a⁻¹)^(2*k) := calc
        _ ≤ (sphericalValue m j - ‖A‖)*s j :=
          mul_le_mul_of_nonneg_right (by linarith) hs0
        _ ≤ ‖σ‖ * ∑ l ∈ Finset.Icc (j-2) (j+2), s l := by rw [sub_mul]; linarith
        _ ≤ ‖σ‖ * (5*(a⁻¹)^(2*k)) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
        _ ≤ K*(a⁻¹)^(2*k) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [K]
          linarith
      have hstep : a^2*s j ≤ (a⁻¹)^(2*k) :=
        le_of_mul_le_mul_left (by simpa only [mul_assoc] using hProd) hK
      have ha2 : 0 < a^2 := pow_pos ha0 2
      calc
        s j ≤ (a⁻¹)^(2*k) / a^2 := (le_div_iff₀ ha2).mpr (by rwa [mul_comm])
        _ = (a⁻¹)^(2*(k+1)) := by rw [Nat.mul_add,Nat.mul_one,pow_add,div_eq_mul_inv,← inv_pow a 2]
  refine ⟨a^(N+1),by positivity,?_⟩
  intro u n
  apply (mul_le_mul_of_nonneg_left ((coordinateOn S n).le_opNorm u) (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change a^n*s n ≤ a^(N+1)
  by_cases hn : n < N
  · calc
      _ ≤ a^n*1 := mul_le_mul_of_nonneg_left (coordinateOn_norm_le S n) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_right₀ ha.le (by omega)
  · let k := (n-N)/2
    have hkn : N+2*k ≤ n := by dsimp [k]; omega
    have hnk : n ≤ N+1+2*k := by dsimp [k]; omega
    calc
      _ ≤ a^(N+1+2*k)*(a⁻¹)^(2*k) :=
        mul_le_mul (pow_le_pow_right₀ ha.le hnk) (hTail k n hkn) (norm_nonneg (coordinateOn S n)) (by positivity)
      _ = _ := by
        rw [pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha0.ne'),mul_one]

/-- Restrict the closed angular operator to the range of a contour projection. -/
theorem angularContour_restrict {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hP : let P := normalizedCircle (angularResolvent m V) c r; P*P = P) :
    let P := normalizedCircle (angularResolvent m V) c r
    let S := LinearMap.range P.toLinearMap
    let T := normalizedCircle (fun z => z • angularResolvent m V z) c r
    ∃ A : S →L[ℂ] S, (∀ u : S, (A u : AngularCoefficients) = T u) ∧
      ∀ u : S, ∃ hu : SphericalDomain m (u : AngularCoefficients),
        sphericalOperator m u hu+V u = (A u : AngularCoefficients) := by
  let F := angularResolvent m V
  let P := normalizedCircle F c r
  let T := normalizedCircle (fun z => z • F z) c r
  let S := LinearMap.range P.toLinearMap
  let w := circleMap c r 0
  have hw : w ∈ sphere c r := circleMap_mem_sphere c hr 0
  have hAction (u : S) : ∃ hu : SphericalDomain m (u : AngularCoefficients),
      sphericalOperator m u hu + V u = T u := by
    obtain ⟨hp,he⟩ := angularContour_domain_and_action hr hSep hUnit (u : AngularCoefficients)
    change SphericalDomain m (P u) at hp
    have hfixed : P u = (u : AngularCoefficients) := projection_fixed hP u.property
    let hu : SphericalDomain m (u : AngularCoefficients) := hfixed ▸ hp
    refine ⟨hu,?_⟩
    have hh : (⟨P u,hp⟩ : {v // SphericalDomain m v}) = ⟨u,hu⟩ := Subtype.ext hfixed
    exact (congrArg (fun v : {v // SphericalDomain m v} => sphericalOperator m v v.property+V v) hh).symm.trans he
  have hInv (u : S) : T u ∈ S := by
    obtain ⟨hu,he⟩ := hAction u
    obtain ⟨hp,hc⟩ := angularContour_operator_commute hr hSep hUnit (hSep w hw) (hUnit w hw) u hu
    change sphericalOperator m (P u) hp + V (P u) = _ at hc
    have hh : (⟨P u,hp⟩ : {v // SphericalDomain m v}) = ⟨u,hu⟩ :=
      Subtype.ext (projection_fixed hP u.property)
    refine ⟨T u,?_⟩
    change P (T u) = T u
    rw [← he]
    exact hc.symm.trans
      (congrArg (fun v : {v // SphericalDomain m v} => sphericalOperator m v v.property+V v) hh)
  let A : S →L[ℂ] S := (T.comp S.subtypeL).codRestrict S hInv
  exact ⟨A,fun _ => rfl,hAction⟩

/-- A Riesz contour subspace of the physical Kerr perturbation has rapid spherical decay. -/
theorem angularContour_exponential (m : ℤ) (σ : ℂ) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (σ • coefficientCosineSquared m) z))
    (hP : let P := normalizedCircle (angularResolvent m (σ • coefficientCosineSquared m)) c r
          P*P = P)
    {a : ℝ} (ha : 1 < a) :
    let P := normalizedCircle (angularResolvent m (σ • coefficientCosineSquared m)) c r
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ LinearMap.range P.toLinearMap, ∀ n, a^n*‖u n‖ ≤ C*‖u‖ := by
  let V : CoefficientEnd := σ • coefficientCosineSquared m
  let P := normalizedCircle (angularResolvent m V) c r
  let S := LinearMap.range P.toLinearMap
  obtain ⟨A,_,hAction⟩ := angularContour_restrict hr hSep hUnit hP
  have hA (u : S) (n : ℕ) : (A u : AngularCoefficients) n =
      (sphericalValue m n : ℂ)*(u : AngularCoefficients) n +
        σ*coefficientCosineSquared m (u : AngularCoefficients) n := by
    obtain ⟨hu,he⟩ := hAction u
    exact congrArg (fun v : AngularCoefficients => v n) he.symm
  obtain ⟨C,hC,h⟩ := angularInvariant_exponential m σ A hA ha
  exact ⟨C,hC,fun u hu n => h ⟨u,hu⟩ n⟩

end
end ExtremalKerr.AngularSpectral
