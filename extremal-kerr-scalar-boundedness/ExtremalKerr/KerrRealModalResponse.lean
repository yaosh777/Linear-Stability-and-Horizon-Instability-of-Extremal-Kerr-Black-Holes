import ExtremalKerr.AngularRealSpectrum
import ExtremalKerr.KerrCumulativeBoundary

/-! The ordinary real cumulative Kerr response as a sum of separated modes. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Metric Set MeasureTheory AngularSpectral Radial.Entire Chart
open scoped Topology BigOperators InnerProductSpace
attribute [local instance] positivePeriod

local instance realModalNormedSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance realModalScalarTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 1100000 in
/-- The canonical real cumulative Green response of an admissible
source decomposes in orthogonal eigenmodes. The bases do not depend on
the observation radius. -/
theorem kerrRealCumulativeResponse_modal_graph_sum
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
    let z : ℂ := (ω:ℂ)
    let V := kerrModePotential M m z
    let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
      (kerrModeParameters_real_noncritical hω hκ) n hSmall)
    let S := fun c : ↥N.centers => LinearMap.range
      (normalizedCircle (angularResolvent m V) c.val (N.radius c.val)).toLinearMap
    let d := fun c => Module.finrank ℂ (S c)
    ∃ (e : (c : ↥N.centers) → OrthonormalBasis (Fin (d c)) ℂ (S c))
      (lam : (c : ↥N.centers) → Fin (d c) → ℝ),
      (∀ c i, (lam c i:ℂ) ∈ ball c.val (N.radius c.val) ∧
        ∃ f df, Radial.Eigenfunction M (m:ℝ) z (radialSeparation M (m:ℝ) z (lam c i:ℂ)) f df) ∧
      (∀ c i, ∃ hD : SphericalDomain m (e c i : AngularCoefficients),
        sphericalOperator m (e c i) hD + V (e c i) = (lam c i:ℂ) • (e c i : AngularCoefficients)) ∧
      Orthonormal ℂ (fun i : Sigma (fun c : ↥N.centers => Fin (d c)) =>
        (e i.1 i.2 : AngularCoefficients)) ∧
      ∀ y, kerrRealCumulativeResponse hM m n ω hω hκ hSmall (L z) y =
        ∑ c : ↥N.centers, ∑ i : Fin (d c),
          ⟪(e c i : AngularCoefficients), kerrModeResponse hM (m:ℝ) (z,(lam c i:ℂ)) (L z) y⟫_ℂ •
            (e c i : AngularCoefficients) := by
  classical
  let z : ℂ := (ω:ℂ)
  let V := kerrModePotential M m z
  let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
    (kerrModeParameters_real_noncritical hω hκ) n hSmall)
  let K := closedUpperFrequencyDisk z N.width
  let P := fun c : ↥N.centers => normalizedCircle (angularResolvent m V) c.val (N.radius c.val)
  let S := fun c : ↥N.centers => LinearMap.range (P c).toLinearMap
  let Q := cumulativeAngularContour m V n
  have hzK : z ∈ K := ⟨mem_closedBall_self N.width_pos.le,by simp [z]⟩
  have hSep (u : ℂ) (hu : u ∈ sphere 0 (midpointRadius m n)) : uniformlySeparated m u :=
    ⟨_,midpointMargin_pos m n,midpoint_sphere_gap m n hu⟩
  have hUnit (u : ℂ) (hu : u ∈ sphere 0 (midpointRadius m n)) :
      IsUnit (neumannFactor m V u) := by
    have hpos := midpointMargin_pos m n
    have hSmall' : 8*‖V‖ < midpointMargin m n := hSmall
    apply neumannFactor_unit
    apply (norm_mul_le _ _).trans_lt
    apply (mul_le_mul_of_nonneg_left (freeResolvent_bound hpos (midpoint_sphere_gap m n hu))
      (norm_nonneg V)).trans_lt
    rw [← div_eq_mul_inv,div_lt_one hpos]
    linarith [norm_nonneg V]
  let _ : FiniteDimensional ℂ (LinearMap.range Q.toLinearMap) :=
    cumulativeAngularContour_finiteDimensional m V n hSmall
  have hFin (c : ↥N.centers) : FiniteDimensional ℂ (S c) := by
    have hProd : Q*P c = P c := angularContour_mul_of_nested_disks
      (midpointRadius_pos m n) (N.radius_pos c c.property).le hSep hUnit
      (N.separated c c.property) (N.unit z hzK c c.property) (N.nested c c.property)
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Q.toLinearMap)
    rintro u ⟨v,rfl⟩
    exact ⟨P c v,congrArg (fun T : CoefficientEnd => T v) hProd⟩
  have hSym : V.toLinearMap.IsSymmetric := kerrModePotential_real_symmetric M m ω
  have hBasis (c : ↥N.centers) :
      ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ (S c))) ℂ (S c))
        (lam : Fin (Module.finrank ℂ (S c)) → ℝ), ∀ i,
        (lam i:ℂ) ∈ ball c.val (N.radius c.val) ∧
          ∃ h : SphericalDomain m (e i : AngularCoefficients),
            sphericalOperator m (e i) h+V (e i) = (lam i:ℂ) • (e i : AngularCoefficients) :=
    angularContour_symmetric_eigenbasis m V hSym (N.radius_pos c c.property)
      (N.separated c c.property) (N.unit z hzK c c.property) (hFin c)
  choose e lam he using hBasis
  refine ⟨e,lam,?_,fun c i => (he c i).2,?_,?_⟩
  · intro c i
    obtain ⟨hBall,hDom,hEig⟩ := he c i
    let u : AngularCoefficients := e c i
    have hNu : ‖u‖ = 1 := (e c).orthonormal.1 i
    have hPu : P c*P c = P c :=
      angularContour_projection (N.radius_pos c c.property) (N.separated c c.property) (N.unit z hzK c c.property)
    have hDecay (a : ℝ) (ha : 1 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, a^j*‖u j‖ ≤ C := by
      obtain ⟨C,hC,hExp⟩ := angularContour_exponential m (-(M:ℂ)^2*z^2)
        (N.radius_pos c c.property).le (N.separated c c.property) (N.unit z hzK c c.property) hPu ha
      exact ⟨C*‖u‖,by positivity,hExp u (e c i).property⟩
    have hEF := jacobiSeries_kerrEigenfunction M m z (lam c i:ℂ) u hDom hDecay hNu hEig
    exact ⟨hBall,_,_,by simpa only [radialSeparation] using hEF⟩
  · constructor
    · intro i
      exact (e i.1).orthonormal.1 i.2
    · rintro ⟨c,i⟩ ⟨d,j⟩ hne
      by_cases hcd : c = d
      · subst d
        exact (e c).orthonormal.inner_eq_zero (fun heq : i = j => hne (congrArg (Sigma.mk c) heq))
      · have hneVal : c.val ≠ d.val := fun eq => hcd (Subtype.ext eq)
        have hneLam : lam c i ≠ lam d j := by
          intro eq
          have hdis := N.disjoint c c.property d d.property hneVal
          exact Set.disjoint_left.mp hdis (ball_subset_closedBall (he c i).1)
            (by rw [eq]; exact ball_subset_closedBall (he d j).1)
        obtain ⟨hi,hei⟩ := (he c i).2
        obtain ⟨hj,hej⟩ := (he d j).2
        have hSymm : ⟪sphericalOperator m (e c i) hi + V (e c i),(e d j : AngularCoefficients)⟫_ℂ =
            ⟪(e c i : AngularCoefficients),sphericalOperator m (e d j) hj + V (e d j)⟫_ℂ := by
          rw [inner_add_left,inner_add_right,sphericalOperator_inner_symm m _ _ hi hj]
          exact congrArg (_ + ·) (hSym (e c i) (e d j))
        rw [hei,hej,inner_smul_left,inner_smul_right,conj_ofReal] at hSymm
        apply (mul_eq_zero.mp ?_).resolve_left
          (sub_ne_zero.mpr (ofReal_injective.ne hneLam))
        rw [sub_mul,sub_eq_zero]
        exact hSymm
  · intro y
    have hK : IsCompact K := isCompact_closedUpperFrequencyDisk z N.width
    obtain ⟨Y,B,hB,hY,hWJ,hI⟩ := hBounds K hK
    let p := fun ε : ℝ => z+I*(ε:ℂ)
    have hp : Continuous p := by unfold p; fun_prop
    have hp₀ : p 0 = z := by simp [p]
    have hpLim : Tendsto p (𝓝[>] 0) (𝓝 z) := by
      rw [← hp₀]
      exact hp.continuousAt.continuousWithinAt
    have hpK : ∀ᶠ ε : ℝ in 𝓝[>] 0, z+I*(ε:ℂ) ∈ K := by
      filter_upwards [hpLim.eventually (closedBall_mem_nhds z N.width_pos),self_mem_nhdsWithin]
        with ε hε hε₀
      refine ⟨hε,?_⟩
      change 0 ≤ (z+I*(ε:ℂ)).im
      simpa [z,add_im,mul_im] using (show 0 ≤ ε from hε₀.le)
    change (∑ c ∈ N.centers, kerrContourSource hM m c (N.radius c) z (L z) y) = _
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro c _
    have hHol := kerrModeResponse_horizon_separation_holomorphicDisk hM m y hK (c := c.val) (J := L)
      (N.radius_pos c c.property) hzK (by simp [z]) hpK
      (fun q hq => N.regular q.1 hq.1 c c.property q.2 hq.2) hLc.continuousOn hY hB hWJ hI
    exact angularContour_symmetric_response m V hSym (N.radius_pos c c.property)
      (N.separated c c.property) (N.unit z hzK c c.property) (e c) (lam c)
      (fun i => (he c i).1) (fun i => (he c i).2) hHol

/-- At an ordinary real frequency the actual switched-source cumulative
response is the sum of orthogonal separated Green responses on its local
angular circles. The bases are independent of the radial observation point. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_modal_graph_sum
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) :
    let z : ℂ := (ω:ℂ)
    let V := kerrModePotential M m z
    let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
      (kerrModeParameters_real_noncritical hω hκ) n hSmall)
    let S := fun c : ↥N.centers => LinearMap.range
      (normalizedCircle (angularResolvent m V) c.val (N.radius c.val)).toLinearMap
    let d := fun c => Module.finrank ℂ (S c)
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m z
    ∃ (e : (c : ↥N.centers) → OrthonormalBasis (Fin (d c)) ℂ (S c))
      (lam : (c : ↥N.centers) → Fin (d c) → ℝ),
      (∀ c i, (lam c i:ℂ) ∈ ball c.val (N.radius c.val) ∧
        ∃ f df, Radial.Eigenfunction M (m:ℝ) z (radialSeparation M (m:ℝ) z (lam c i:ℂ)) f df) ∧
      (∀ c i, ∃ hD : SphericalDomain m (e c i : AngularCoefficients),
        sphericalOperator m (e c i) hD + V (e c i) = (lam c i:ℂ) • (e c i : AngularCoefficients)) ∧
      Orthonormal ℂ (fun i : Sigma (fun c : ↥N.centers => Fin (d c)) =>
        (e i.1 i.2 : AngularCoefficients)) ∧
      ∀ y, kerrRealCumulativeResponse hM m n ω hω hκ hSmall L y =
        ∑ c : ↥N.centers, ∑ i : Fin (d c),
          ⟪(e c i : AngularCoefficients), kerrModeResponse hM (m:ℝ) (z,(lam c i:ℂ)) L y⟫_ℂ •
            (e c i : AngularCoefficients) := by
  exact kerrRealCumulativeResponse_modal_graph_sum hM m n hω hκ hSmall
    (logarithmicFrequencySource_continuous M b (h.components.continuous 0) m)
    (fun _ hK => h.logarithmicFrequencySource_bounds hM m hK)


/-- The modal decomposition without the graph-domain and orthogonality witnesses. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_modal_sum
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) :
    let z : ℂ := (ω:ℂ)
    let V := kerrModePotential M m z
    let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
      (kerrModeParameters_real_noncritical hω hκ) n hSmall)
    let S := fun c : ↥N.centers => LinearMap.range
      (normalizedCircle (angularResolvent m V) c.val (N.radius c.val)).toLinearMap
    let d := fun c => Module.finrank ℂ (S c)
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m z
    ∃ (e : (c : ↥N.centers) → OrthonormalBasis (Fin (d c)) ℂ (S c))
      (lam : (c : ↥N.centers) → Fin (d c) → ℝ),
      (∀ c i, (lam c i:ℂ) ∈ ball c.val (N.radius c.val) ∧
        ∃ f df, Radial.Eigenfunction M (m:ℝ) z (radialSeparation M (m:ℝ) z (lam c i:ℂ)) f df) ∧
      ∀ y, kerrRealCumulativeResponse hM m n ω hω hκ hSmall L y =
        ∑ c : ↥N.centers, ∑ i : Fin (d c),
          ⟪(e c i : AngularCoefficients), kerrModeResponse hM (m:ℝ) (z,(lam c i:ℂ)) L y⟫_ℂ •
            (e c i : AngularCoefficients) := by
  obtain ⟨e,lam,hEig,_,_,hSum⟩ :=
    h.cumulativeFrequencyResponse_real_modal_graph_sum hM m n hω hκ hSmall
  exact ⟨e,lam,hEig,hSum⟩

end
end ExtremalKerr
