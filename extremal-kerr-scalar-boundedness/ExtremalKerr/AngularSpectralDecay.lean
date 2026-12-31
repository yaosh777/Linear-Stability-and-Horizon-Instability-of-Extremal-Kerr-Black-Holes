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

private theorem angularCoordinate_exponential (m : ℤ) {E B a : ℝ}
    (hB : 0 ≤ B) (ha : 1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ → ℝ, (∀ n, 0 ≤ s n) → (∀ n, s n ≤ 1) →
      (∀ n, sphericalValue m n * s n ≤ E*s n+B*∑ j ∈ Finset.Icc (n-2) (n+2), s j) →
      ∀ n, a^n*s n ≤ C := by
  let K := 5*B+1
  have hK : 0 < K := by dsimp [K]; positivity
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sphericalValue_tendsto m).eventually_ge_atTop (E+K*a^2))
  refine ⟨a^(N+1),by positivity,?_⟩
  intro s hS hUnit hIneq n
  have hTail : ∀ k j : ℕ, N+2*k ≤ j → s j ≤ (a⁻¹)^(2*k) := by
    intro k
    induction k with
    | zero =>
      intro j _
      simpa only [Nat.mul_zero,pow_zero] using hUnit j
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
      have hineq := hIneq j
      have hs0 : 0 ≤ s j := hS j
      have hProd : K*a^2*s j ≤ K*(a⁻¹)^(2*k) := calc
        _ ≤ (sphericalValue m j - E)*s j :=
          mul_le_mul_of_nonneg_right (by linarith) hs0
        _ ≤ B * ∑ l ∈ Finset.Icc (j-2) (j+2), s l := by rw [sub_mul]; linarith
        _ ≤ B * (5*(a⁻¹)^(2*k)) := mul_le_mul_of_nonneg_left hsum hB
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
  by_cases hn : n < N
  · calc
      _ ≤ a^n*1 := mul_le_mul_of_nonneg_left (hUnit n) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_right₀ ha.le (by omega)
  · let k := (n-N)/2
    have hkn : N+2*k ≤ n := by dsimp [k]; omega
    have hnk : n ≤ N+1+2*k := by dsimp [k]; omega
    calc
      _ ≤ a^(N+1+2*k)*(a⁻¹)^(2*k) :=
        mul_le_mul (pow_le_pow_right₀ ha.le hnk) (hTail k n hkn) (hS n) (by positivity)
      _ = _ := by
        rw [pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha0.ne'),mul_one]

/-- Every exponential weight is bounded uniformly in vectors of the invariant subspace. -/
theorem angularInvariant_exponential (m : ℤ) (σ : ℂ)
    {S : Submodule ℂ AngularCoefficients} (A : S →L[ℂ] S)
    (hA : ∀ (u : S) n, (A u : AngularCoefficients) n =
      (sphericalValue m n : ℂ)*(u : AngularCoefficients) n +
        σ*coefficientCosineSquared m (u : AngularCoefficients) n)
    {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : S) n, a^n * ‖(u : AngularCoefficients) n‖ ≤ C * ‖u‖ := by
  obtain ⟨C,hC,hDecay⟩ := angularCoordinate_exponential (E := ‖A‖) m (norm_nonneg σ) ha
  have hNorm := hDecay (fun n => ‖coordinateOn S n‖) (fun n => norm_nonneg (coordinateOn S n))
    (coordinateOn_norm_le S) (angularInvariant_coordinate m σ A hA)
  refine ⟨C,hC,?_⟩
  intro u n
  apply (mul_le_mul_of_nonneg_left ((coordinateOn S n).le_opNorm u) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg _)

/-- The decay constants for angular eigenvectors depend only on bounds for the
perturbation and eigenvalue. Thus they apply uniformly on a frequency disk. -/
theorem angularEigenvector_exponential_uniform (m : ℤ) {E B a : ℝ}
    (hB : 0 ≤ B) (ha : 1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ ν : ℂ) (u : AngularCoefficients) (hu : SphericalDomain m u),
      ‖σ‖ ≤ B → ‖ν‖ ≤ E →
      sphericalOperator m u hu + σ • coefficientCosineSquared m u = ν • u →
      ∀ n, a^n*‖u n‖ ≤ C*‖u‖ := by
  obtain ⟨C,hC,hDecay⟩ := angularCoordinate_exponential (E := E) m hB ha
  refine ⟨C,hC,?_⟩
  intro σ ν u hu hσ hν he n
  by_cases hZero : u = 0
  · simp [hZero]
  let T := ‖u‖
  have hT : 0 < T := norm_pos_iff.mpr hZero
  let s (j : ℕ) := ‖u j‖/T
  have hS (j : ℕ) : 0 ≤ s j := div_nonneg (norm_nonneg _) hT.le
  have hUnit (j : ℕ) : s j ≤ 1 := (div_le_one hT).mpr
    (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u j)
  have hIneq (j : ℕ) :
      sphericalValue m j*s j ≤ E*s j+B*∑ l ∈ Finset.Icc (j-2) (j+2), s l := by
    have hEq := congrArg (fun v : AngularCoefficients => v j) he
    change (sphericalValue m j : ℂ)*u j + σ*coefficientCosineSquared m u j = ν*u j at hEq
    have hN : sphericalValue m j*‖u j‖ ≤ E*‖u j‖+B*∑ l ∈ Finset.Icc (j-2) (j+2), ‖u l‖ := calc
      _ = ‖(sphericalValue m j : ℂ)*u j‖ := by
        rw [norm_mul,Complex.norm_of_nonneg (sphericalValue_nonneg m j)]
      _ = ‖ν*u j-σ*coefficientCosineSquared m u j‖ := by rw [eq_sub_of_add_eq hEq]
      _ ≤ ‖ν*u j‖+‖σ*coefficientCosineSquared m u j‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hν (norm_nonneg _))
          (mul_le_mul hσ (coefficientCosineSquared_coordinate_bound m u j) (norm_nonneg _) hB)
    simpa only [s,Finset.sum_div,mul_div_assoc,add_div] using div_le_div_of_nonneg_right hN hT.le
  have hn := hDecay s hS hUnit hIneq n
  dsimp only [s] at hn
  rw [← mul_div_assoc] at hn
  exact (div_le_iff₀ hT).mp hn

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
