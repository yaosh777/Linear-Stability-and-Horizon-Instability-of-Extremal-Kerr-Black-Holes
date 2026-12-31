import ExtremalKerr.KerrRealModalResponse
import ExtremalKerr.AngularSimpleNeighborhood

/-! Compatibility of the actual real Green responses for nested angular cutoffs. -/

namespace ExtremalKerr
noncomputable section
open Complex Metric Set MeasureTheory AngularSpectral Radial.Entire Chart
open scoped BigOperators InnerProductSpace ComplexConjugate
attribute [local instance] positivePeriod

local instance realCutoffNormedSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance realCutoffScalarTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

namespace AngularSpectral

/-- The same finite orthonormal family represents both the angular
projection and the response of the real radial Green operator. -/
structure RealCumulativeModes {M : ℝ} (hM : 0 < M) (m : ℤ) (ω : ℝ) (n : ℕ)
    (L U : ℝ → AngularCoefficients) where
  ι : Type
  [finite : Fintype ι]
  e : ι → AngularCoefficients
  lam : ι → ℝ
  orthonormal : Orthonormal ℂ e
  eigen (i : ι) : ∃ d : SphericalDomain m (e i),
    sphericalOperator m (e i) d + kerrModePotential M m (ω:ℂ) (e i) = (lam i:ℂ) • e i
  project (v : AngularCoefficients) : cumulativeAngularContour m (kerrModePotential M m (ω:ℂ)) n v =
    ∑ i, ⟪e i,v⟫_ℂ • e i
  respond (y : ℝ) : U y =
    ∑ i, ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(lam i:ℂ)) L y⟫_ℂ • e i

attribute [instance] RealCumulativeModes.finite

/-- The angular resolvent is admissible on the enclosing circle when
the gap exceeds the bounded Kerr perturbation. -/
theorem cumulativeAngularContour_regular (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : 8*‖V‖ < midpointMargin m n) {z : ℂ} (hz : z ∈ sphere 0 (midpointRadius m n)) :
    uniformlySeparated m z ∧ IsUnit (neumannFactor m V z) := by
  have hpos := midpointMargin_pos m n
  refine ⟨⟨_,hpos,midpoint_sphere_gap m n hz⟩,?_⟩
  apply neumannFactor_unit
  apply (norm_mul_le _ _).trans_lt
  apply (mul_le_mul_of_nonneg_left (freeResolvent_bound hpos (midpoint_sphere_gap m n hz))
    (norm_nonneg V)).trans_lt
  rw [← div_eq_mul_inv,div_lt_one hpos]
  linarith [norm_nonneg V]

private theorem cumulativeAngularContour_nested (m : ℤ) (V : CoefficientEnd) {n N : ℕ}
    (hLe : n ≤ N) (hn : 8*‖V‖ < midpointMargin m n) (hN : 8*‖V‖ < midpointMargin m N) :
    cumulativeAngularContour m V N * cumulativeAngularContour m V n = cumulativeAngularContour m V n := by
  rcases lt_or_eq_of_le hLe with hlt | rfl
  · have hRad : midpointRadius m n < midpointRadius m N := by
      change midpointMargin m n ^ 2 < midpointMargin m N ^ 2
      apply pow_lt_pow_left₀ _ (midpointMargin_pos m n).le two_ne_zero
      unfold midpointMargin
      have hnN : (n:ℝ) < (N:ℝ) := Nat.cast_lt.mpr hlt
      linarith
    exact angularContour_mul_of_nested_disks (midpointRadius_pos m N) (midpointRadius_pos m n).le
      (fun _ hz => (cumulativeAngularContour_regular m V N hN hz).1)
      (fun _ hz => (cumulativeAngularContour_regular m V N hN hz).2)
      (fun _ hz => (cumulativeAngularContour_regular m V n hn hz).1)
      (fun _ hz => (cumulativeAngularContour_regular m V n hn hz).2) (closedBall_subset_ball hRad)
  · exact cumulativeAngularContour_idempotent m V n (by linarith [norm_nonneg V])

private theorem angularEigenvectors_inner_eq_zero {m : ℤ} {V : CoefficientEnd}
    (hSym : V.toLinearMap.IsSymmetric) {u v : AngularCoefficients} {a b : ℝ} (hne : a ≠ b)
    {hu : SphericalDomain m u} {hv : SphericalDomain m v}
    (ha : sphericalOperator m u hu+V u = (a:ℂ) • u)
    (hb : sphericalOperator m v hv+V v = (b:ℂ) • v) :
    ⟪u,v⟫_ℂ = 0 := by
  have h : ⟪sphericalOperator m u hu+V u,v⟫_ℂ = ⟪u,sphericalOperator m v hv+V v⟫_ℂ := by
    rw [inner_add_left,inner_add_right,sphericalOperator_inner_symm m u v hu hv]
    exact congrArg (_ + ·) (hSym u v)
  rw [ha,hb,inner_smul_left,inner_smul_right,conj_ofReal] at h
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (ofReal_injective.ne hne))
  rwa [sub_mul,sub_eq_zero]

variable {M : ℝ} {hM : 0 < M} {m : ℤ} {ω : ℝ} {n N : ℕ}
  {L Uₙ U : ℝ → AngularCoefficients}

theorem RealCumulativeModes.projection_inner (S : RealCumulativeModes hM m ω n L U)
    (u v : AngularCoefficients) :
    ⟪u,cumulativeAngularContour m (kerrModePotential M m (ω:ℂ)) n v⟫_ℂ =
      ⟪cumulativeAngularContour m (kerrModePotential M m (ω:ℂ)) n u,v⟫_ℂ := by
  rw [S.project,S.project,inner_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right,inner_smul_left,inner_conj_symm u (S.e i),mul_comm]

theorem RealCumulativeModes.projection_fixed (S : RealCumulativeModes hM m ω n L U)
    (i : S.ι) : cumulativeAngularContour m (kerrModePotential M m (ω:ℂ)) n (S.e i) = S.e i := by
  classical
  rw [S.project,Finset.sum_eq_single i]
  · have h : ⟪S.e i,S.e i⟫_ℂ = 1 := (orthonormal_iff_ite.mp S.orthonormal) i i |>.trans (ite_eq_left rfl)
    rw [h,one_smul]
  · intro j _ hji
    rw [S.orthonormal.inner_eq_zero hji,zero_smul]
  · simp

/-- A larger modal response restricts to the smaller actual response. -/
theorem RealCumulativeModes.response_nested (S : RealCumulativeModes hM m ω n L Uₙ)
    (T : RealCumulativeModes hM m ω N L U)
    (hLe : n ≤ N) (hn : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    (hN : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m N) (y : ℝ) :
    cumulativeAngularContour m (kerrModePotential M m (ω:ℂ)) n (U y) = Uₙ y := by
  let V := kerrModePotential M m (ω:ℂ)
  let Q := cumulativeAngularContour m V N
  rw [S.project,S.respond]
  apply Finset.sum_congr rfl
  intro i _
  have hFix : Q (S.e i) = S.e i := by
    have hProd := cumulativeAngularContour_nested m V hLe hn hN
    have he := congrArg (fun P : CoefficientEnd => P (S.e i)) hProd
    change Q (cumulativeAngularContour m V n (S.e i)) = _ at he
    rwa [S.projection_fixed] at he
  let B := kerrModeResponse hM (m:ℝ) ((ω:ℂ),(S.lam i:ℂ)) L y
  have hPair : ⟪S.e i,U y⟫_ℂ = ⟪S.e i,Q B⟫_ℂ := by
    rw [T.respond,show Q B = ∑ j, ⟪T.e j,B⟫_ℂ • T.e j from T.project B]
    simp only [inner_sum,inner_smul_right]
    apply Finset.sum_congr rfl
    intro j _
    by_cases heq : T.lam j = S.lam i
    · simp only [B,heq]
    · obtain ⟨_,hi⟩ := S.eigen i
      obtain ⟨_,hj⟩ := T.eigen j
      have hz := angularEigenvectors_inner_eq_zero (kerrModePotential_real_symmetric M m ω)
        (Ne.symm heq) hi hj
      simp only [hz,mul_zero]
  rw [hPair,show ⟪S.e i,Q B⟫_ℂ = ⟪Q (S.e i),B⟫_ℂ from T.projection_inner _ _,hFix]

/-- Selecting a rank-one angular projection of a cumulative real Green
response selects the separated radial kernel at its eigenvalue. -/
theorem RealCumulativeModes.response_rankOne
    (S : RealCumulativeModes hM m ω n L U)
    {c μ : ℂ} {r : ℝ} (hr : 0 < r)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    (hNested : closedBall c r ⊆ ball (0:ℂ) (midpointRadius m n))
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m (ω:ℂ)) z)) :
    let P := normalizedCircle (angularResolvent m (kerrModePotential M m (ω:ℂ))) c r
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 →
      ∀ {e : AngularCoefficients}, e ≠ 0 → e ∈ LinearMap.range P.toLinearMap →
        ∀ (heD : SphericalDomain m e),
          sphericalOperator m e heD+kerrModePotential M m (ω:ℂ) e = μ • e →
          ∀ y : ℝ, P (U y) = P (kerrModeResponse hM (m:ℝ) ((ω:ℂ),μ) L y) := by
  intro P hRank e he₀ heR heD he y
  let V := kerrModePotential M m (ω:ℂ)
  let Q := cumulativeAngularContour m V n
  let s := midpointRadius m n
  have hSepQ (z : ℂ) (hz : z ∈ sphere 0 s) : uniformlySeparated m z :=
    (cumulativeAngularContour_regular m V n hSmall hz).1
  have hUnitQ (z : ℂ) (hz : z ∈ sphere 0 s) : IsUnit (neumannFactor m V z) :=
    (cumulativeAngularContour_regular m V n hSmall hz).2
  have hs := midpointRadius_pos m n
  have hPQ : P*Q = P :=
    (angularContour_commute hr.le hs.le hSep hUnit hSepQ hUnitQ).trans
      (angularContour_mul_of_nested_disks hs hr.le hSepQ hUnitQ hSep hUnit hNested)
  obtain ⟨_,hAct⟩ := angularContour_rankOne_action_of_eigenvector hr hSep hUnit hRank he₀ heR heD he
  have hz : c+(r:ℂ) ∈ sphere c r := by
    rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have hZero (i : S.ι) (hi : (S.lam i:ℂ) ≠ μ) : P (S.e i) = 0 := by
    obtain ⟨hD,hEig⟩ := S.eigen i
    obtain ⟨hDP,hComm⟩ := angularContour_operator_commute hr.le hSep hUnit
      (hSep _ hz) (hUnit _ hz) (S.e i) hD
    obtain ⟨_,hDP',hPEig⟩ := hAct (P (S.e i)) ⟨S.e i,rfl⟩
    have heq : μ • P (S.e i) = (S.lam i:ℂ) • P (S.e i) := by
      calc
        _ = sphericalOperator m (P (S.e i)) hDP'+V (P (S.e i)) := hPEig.symm
        _ = P (sphericalOperator m (S.e i) hD+V (S.e i)) := hComm
        _ = _ := by rw [hEig,map_smul]
    exact (smul_eq_zero.mp (show (μ-(S.lam i:ℂ)) • P (S.e i) = 0 by
      rw [sub_smul,heq,sub_self])).resolve_left (sub_ne_zero.mpr hi.symm)
  let B := kerrModeResponse hM (m:ℝ) ((ω:ℂ),μ) L y
  have hComposed : P (Q B) = P B := congrArg (fun F : CoefficientEnd => F B) hPQ
  rw [← hComposed,S.respond,show Q B = ∑ i, ⟪S.e i,B⟫_ℂ • S.e i from S.project B]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (S.lam i:ℂ) = μ
  · simp only [B,hi]
  · simp only [map_smul,hZero i hi,smul_zero]

end AngularSpectral

set_option maxHeartbeats 900000 in
/-- One orthogonal eigenbasis represents the real Green response and
the enclosing projection of any admissible source. -/
theorem kerrRealCumulativeResponse_modes
    {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    {L : ℂ → ℝ → AngularCoefficients}
    (hLc : Continuous (fun p : ℂ × ℝ => L p.1 p.2))
    (hBounds : ∀ K : Set ℂ, IsCompact K →
      ∃ Y B : ℝ, 0 ≤ B ∧
        (∀ ζ ∈ K, ∀ x > Y, L ζ x = 0) ∧
        (∀ ζ ∈ K, ∀ x, ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖ ≤ B) ∧
        ∀ ζ ∈ K, Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖^2)) :
    let L₀ := L (ω:ℂ)
    Nonempty (RealCumulativeModes hM m ω n L₀
      (kerrRealCumulativeResponse hM m n ω hω hκ hSmall L₀)) := by
  classical
  let z : ℂ := (ω:ℂ)
  let V := kerrModePotential M m z
  let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
    (kerrModeParameters_real_noncritical hω hκ) n hSmall)
  let d (c : ↥N.centers) := Module.finrank ℂ (LinearMap.range
    (normalizedCircle (angularResolvent m V) c.val (N.radius c.val)).toLinearMap)
  obtain ⟨es,ls,hBall,hDom,hOrth,hSum⟩ :=
    kerrRealCumulativeResponse_modal_graph_sum hM m n hω hκ hSmall hLc hBounds
  refine ⟨{ ι := Sigma (fun c : ↥N.centers => Fin (d c))
            e := fun i => (es i.1 i.2 : AngularCoefficients)
            lam := fun i => ls i.1 i.2
            orthonormal := hOrth
            eigen := fun i => hDom i.1 i.2
            project := ?_
            respond := ?_ }⟩
  · intro u
    have hz : z ∈ closedUpperFrequencyDisk z N.width := ⟨mem_closedBall_self N.width_pos.le,by simp [z]⟩
    change cumulativeAngularContour m V n u = _
    rw [Fintype.sum_sigma]
    have hOut := congrArg (fun P : CoefficientEnd => P u) (N.projection_sum z hz)
    change (∑ c ∈ N.centers, normalizedCircle (angularResolvent m V) c (N.radius c)) u =
      cumulativeAngularContour m V n u at hOut
    rw [sum_apply,← Finset.sum_coe_sort] at hOut
    rw [← hOut]
    apply Finset.sum_congr rfl
    intro c _
    have hSep := N.separated c c.property
    have hUnit := N.unit z hz c c.property
    have hr := N.radius_pos c c.property
    have hG : ContinuousOn (angularResolvent m V) (sphere c.val (N.radius c.val)) := fun w hw =>
      (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
        (differentiableAt_const V) (hSep w hw) (hUnit w hw)).continuousAt.continuousWithinAt
    change ContinuousLinearMap.apply ℂ AngularCoefficients u
      (normalizedCircle (angularResolvent m V) c.val (N.radius c.val)) = _
    rw [normalizedCircle_map _ (hG.circleIntegrable hr.le)]
    exact angularContour_symmetric_response m V (kerrModePotential_real_symmetric M m ω)
      hr hSep hUnit (es c) (ls c) (fun i => (hBall c i).1) (fun i => hDom c i)
      (B := fun _ => u) (differentiable_const u).diffContOnCl
  · intro y
    rw [Fintype.sum_sigma]
    exact hSum y

/-- The modal decomposition also diagonalizes the outer angular projection. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_modes
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
    Nonempty (RealCumulativeModes hM m ω n L
      (kerrRealCumulativeResponse hM m n ω hω hκ hSmall L)) := by
  exact kerrRealCumulativeResponse_modes hM m n hω hκ hSmall
    (logarithmicFrequencySource_continuous M b (h.components.continuous 0) m)
    (fun _ hK => h.logarithmicFrequencySource_bounds hM m hK)

/-- Compatibility of the real switched-source responses through any two admissible nested cutoffs. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_nested
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) {n N : ℕ}
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0) (hLe : n ≤ N)
    (hn : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    (hN : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m N) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
    cumulativeAngularContour m (kerrModePotential M m (ω:ℂ)) n
      (kerrRealCumulativeResponse hM m N ω hω hκ hN L y) =
      kerrRealCumulativeResponse hM m n ω hω hκ hn L y := by
  obtain ⟨S⟩ := h.cumulativeFrequencyResponse_real_modes hM m n hω hκ hn
  obtain ⟨T⟩ := h.cumulativeFrequencyResponse_real_modes hM m N hω hκ hN
  exact S.response_nested T hLe hn hN y

end
end ExtremalKerr

