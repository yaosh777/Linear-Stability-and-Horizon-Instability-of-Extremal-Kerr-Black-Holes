import ExtremalKerr.AngularContourSimplicity
import ExtremalKerr.AngularContourCover
import ExtremalKerr.KerrContourGreenPatch

/-! Rank-one angular contours persist through real Kerr frequencies. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set Filter MeasureTheory
open scoped Topology BigOperators Classical InnerProductSpace

private theorem projection_range_injection {P Q : CoefficientEnd}
    (hQ : Q*Q = Q) (hClose : ‖P-Q‖ < 1) :
    ∃ F : LinearMap.range Q.toLinearMap →ₗ[ℂ] LinearMap.range P.toLinearMap,
      Function.Injective F := by
  let F := LinearMap.codRestrict (LinearMap.range P.toLinearMap)
    (P.toLinearMap.comp (LinearMap.range Q.toLinearMap).subtype)
    (fun u => ⟨u,rfl⟩)
  refine ⟨F,(injective_iff_map_eq_zero F).mpr fun u hu => ?_⟩
  have hz : P (u : AngularCoefficients) = 0 := congrArg Subtype.val hu
  have h := (P-Q).le_opNorm (u : AngularCoefficients)
  change ‖P (u:AngularCoefficients)-Q (u:AngularCoefficients)‖ ≤ _ at h
  rw [hz,projection_fixed hQ u.property,zero_sub,norm_neg] at h
  by_contra hne
  have hp : 0 < ‖(u:AngularCoefficients)‖ := norm_pos_iff.mpr (fun h => hne (Subtype.ext h))
  exact (mul_lt_of_lt_one_left hp hClose).not_ge h

private theorem projection_rank_one_of_close {P Q : CoefficientEnd}
    (hP : P*P = P) (hQ : Q*Q = Q)
    (hRank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hClose : ‖P-Q‖ < 1) :
    Module.finrank ℂ (LinearMap.range Q.toLinearMap) = 1 := by
  let : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) :=
    FiniteDimensional.of_finrank_eq_succ hRank
  obtain ⟨F,hF⟩ := projection_range_injection hQ hClose
  let : FiniteDimensional ℂ (LinearMap.range Q.toLinearMap) := FiniteDimensional.of_injective F hF
  obtain ⟨G,hG⟩ := projection_range_injection hP (show ‖Q-P‖ < 1 by rwa [norm_sub_rev])
  exact ((LinearMap.finrank_le_finrank_of_injective hF).antisymm
    (LinearMap.finrank_le_finrank_of_injective hG)).trans hRank

theorem angularContour_projection_on_eigenvector {m : ℤ} {V : CoefficientEnd} {c ν : ℂ} {r : ℝ}
    (hr : 0 < r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z)) (hν : ν ∉ sphere c r)
    {u : AngularCoefficients} (hd : SphericalDomain m u)
    (he : sphericalOperator m u hd+V u = ν • u) :
    normalizedCircle (angularResolvent m V) c r u =
      if ν ∈ ball c r then u else 0 := by
  have hR : ContinuousOn (angularResolvent m V) (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  change (ContinuousLinearMap.apply ℂ AngularCoefficients u)
    (normalizedCircle (angularResolvent m V) c r) = _
  rw [normalizedCircle_map _ (hR.circleIntegrable hr.le)]
  change normalizedCircle (fun z => angularResolvent m V z u) c r = _
  rw [normalizedCircle_congr hr.le (g := fun z => (z-ν)⁻¹ • u)
    (fun z hz => angularResolvent_eigenvector (lam := ν) (hSep z hz)
      (hUnit z hz) (fun hzν => hν (hzν ▸ hz)) u hd he), normalizedCircle_inv_smul hr hν]

/-- The angular operator acts by a single eigenvalue on a rank-one contour range.
The scalar lies in the enclosed disk and has the angular moment identity. -/
theorem angularContour_rankOne_eigenvalue {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z)) :
    let P := normalizedCircle (angularResolvent m V) c r
    let T := normalizedCircle (fun z => z • angularResolvent m V z) c r
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 →
    ∃ ν ∈ ball c r, ∀ u ∈ LinearMap.range P.toLinearMap, T u = ν • u ∧
        ∃ hd : SphericalDomain m u, sphericalOperator m u hd + V u = ν • u := by
  intro P T hRank
  let S := LinearMap.range P.toLinearMap
  have hP : P*P = P := angularContour_projection hr hSep hUnit
  obtain ⟨A,hT,hA⟩ := angularContour_restrict hr.le hSep hUnit hP
  obtain ⟨ν,hν,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hRank A.toLinearMap
  have hν' (u : S) : (A u : AngularCoefficients) = ν • (u : AngularCoefficients) :=
    congrArg (fun L : S →ₗ[ℂ] S => (L u : AngularCoefficients)) hν
  have hEig (u : S) : ∃ hd : SphericalDomain m (u : AngularCoefficients),
      sphericalOperator m u hd + V u = ν • (u : AngularCoefficients) := by
    obtain ⟨hd,h⟩ := hA u
    exact ⟨hd,h.trans (hν' u)⟩
  let : Nontrivial S := Module.nontrivial_of_finrank_eq_succ hRank
  obtain ⟨u,hu⟩ := exists_ne (0:S)
  obtain ⟨hd,h⟩ := hEig u
  have hBall := angularEigenvector_mem_ball hr hSep hUnit hd
    (fun hz => hu (Subtype.ext hz)) (projection_fixed hP u.property) h
  exact ⟨ν,hBall,fun u hu => ⟨(hT ⟨u,hu⟩).symm.trans (hν' ⟨u,hu⟩),hEig ⟨u,hu⟩⟩⟩

/-- A nonzero eigenvector in a rank-one contour range determines the
eigenvalue of that entire range and the corresponding contour moment. -/
theorem angularContour_rankOne_action_of_eigenvector {m : ℤ} {V : CoefficientEnd} {c μ : ℂ} {r : ℝ}
    (hr : 0 < r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z)) :
    let P := normalizedCircle (angularResolvent m V) c r
    let T := normalizedCircle (fun z => z • angularResolvent m V z) c r
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 →
      ∀ {e : AngularCoefficients} (he₀ : e ≠ 0) (heR : e ∈ LinearMap.range P.toLinearMap)
        (heDom : SphericalDomain m e)
        (heEig : sphericalOperator m e heDom+V e = μ • e),
        μ ∈ ball c r ∧ ∀ u ∈ LinearMap.range P.toLinearMap, T u = μ • u ∧
          ∃ hd : SphericalDomain m u, sphericalOperator m u hd + V u = μ • u := by
  intro P T hRank e he₀ heR heDom heEig
  obtain ⟨ν,hν,hAct⟩ := angularContour_rankOne_eigenvalue hr hSep hUnit hRank
  obtain ⟨heDom',hEig'⟩ := (hAct e heR).2
  have heq : ν • e = μ • e := hEig'.symm.trans heEig
  have hμ : ν = μ := sub_eq_zero.mp
    ((smul_eq_zero.mp (show (ν-μ) • e = 0 by rw [sub_smul,heq,sub_self])).resolve_right he₀)
  subst ν
  exact ⟨hν,hAct⟩

/-- On a rank-one contour, the holomorphic vector response is obtained by
evaluating at the eigenvalue and projecting the result. -/
theorem angularContour_rankOne_vector_response {m : ℤ} {V : CoefficientEnd}
    {c ν : ℂ} {r : ℝ} (hr : 0 < r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hν : ν ∈ ball c r) {B : ℂ → AngularCoefficients} (hB : DiffContOnCl ℂ B (ball c r)) :
    let P := normalizedCircle (angularResolvent m V) c r
    (∀ u ∈ LinearMap.range P.toLinearMap, ∃ hd : SphericalDomain m u,
      sphericalOperator m u hd + V u = ν • u) →
    normalizedCircle (fun z => angularResolvent m V z (B z)) c r = P (B ν) := by
  intro P hEig
  let R := angularResolvent m V
  let W := normalizedCircle (fun z => R z (B z)) c r
  have hId : P*P = P := angularContour_projection hr hSep hUnit
  have hw : W ∈ LinearMap.range P.toLinearMap :=
    angularContour_holomorphicSource_mem_range hr hSep hUnit hB
  have hR : ContinuousOn R (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hSphere : sphere c r ⊆ closure (ball c r) := by
    rw [closure_ball _ hr.ne']
    exact sphere_subset_closedBall
  have hI := (hR.clm_apply (hB.continuousOn.mono hSphere)).circleIntegrable hr.le
  let F : ℂ → AngularCoefficients := fun z => P (B z)
  have hF : DiffContOnCl ℂ F (ball c r) :=
    ⟨P.differentiable.comp_differentiableOn hB.1,
      P.continuous.comp_continuousOn hB.2⟩
  have hFormula : EqOn (fun z => P (R z (B z))) (fun z => (z-ν)⁻¹ • F z) (sphere c r) := by
    intro z hz
    have hn : z ≠ ν := fun he => (mem_ball.mp hν).ne (he ▸ mem_sphere.mp hz)
    have hCov := congrArg (fun A : CoefficientEnd => A (B z))
      (angularContour_resolvent_commute hr.le hSep hUnit (hSep z hz) (hUnit z hz))
    obtain ⟨hd,he⟩ := hEig (P (B z)) ⟨B z,rfl⟩
    exact hCov.trans (angularResolvent_eigenvector (hSep z hz) (hUnit z hz) hn (P (B z)) hd he)
  change W = F ν
  rw [← projection_fixed hId hw,show P W = _ from normalizedCircle_map P hI,
    normalizedCircle_congr hr.le hFormula]
  exact hF.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hν

/-- An enclosing angular projection splits into fixed, disjoint rank-one
contours in a complex neighborhood of a real frequency. -/
structure KerrSimpleAngularNeighborhood (M : ℝ) (m : ℤ) (ω₀ : ℝ) (c : ℂ) (r : ℝ) where
  count : ℕ
  center : Fin count → ℂ
  radius : Fin count → ℝ
  width : ℝ
  width_pos : 0 < width
  radius_pos : ∀ i, 0 < radius i
  nested : ∀ i, closedBall (center i) (radius i) ⊆ ball c r
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint
    (closedBall (center i) (radius i)) (closedBall (center j) (radius j))
  separated : ∀ i, ∀ z ∈ sphere (center i) (radius i), uniformlySeparated m z
  unit : ∀ ω ∈ closedBall (ω₀:ℂ) width, ∀ i, ∀ z ∈ sphere (center i) (radius i),
    IsUnit (neumannFactor m (kerrModePotential M m ω) z)
  rankOne : ∀ ω ∈ closedBall (ω₀:ℂ) width, ∀ i, Module.finrank ℂ (LinearMap.range
    (normalizedCircle (angularResolvent m (kerrModePotential M m ω)) (center i) (radius i)).toLinearMap) = 1
  projection_sum : ∀ ω ∈ closedBall (ω₀:ℂ) width,
    (∑ i, normalizedCircle (angularResolvent m (kerrModePotential M m ω)) (center i) (radius i)) =
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) c r

private theorem finite_center_distance {ι : Type*} [Fintype ι] (d : ι → ℂ) (hd : Function.Injective d) :
    ∃ a > (0:ℝ), ∀ i j, i ≠ j → 2*a < dist (d i) (d j) := by
  have h : ∀ᶠ a : ℝ in 𝓝 0, ∀ i j, i ≠ j → 2*a < dist (d i) (d j) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall (fun _ hn => (hn he).elim)
    · have hp := dist_pos.mpr (hd.ne he)
      filter_upwards [Iio_mem_nhds (half_pos hp)] with a ha using fun _ => by
        have ha' : a < dist (d i) (d j)/2 := ha
        linarith
  obtain ⟨b,hb,hBall⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨b/2,half_pos hb,hBall ?_⟩
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hb)]
  exact half_lt_self hb

set_option maxHeartbeats 1350000 in
theorem kerrSimpleAngularNeighborhood_exists (M : ℝ) (m : ℤ) (ω₀ : ℝ)
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m (ω₀:ℂ)) z))
    (hFin : FiniteDimensional ℂ (LinearMap.range
      (normalizedCircle (angularResolvent m (kerrModePotential M m (ω₀:ℂ))) c r).toLinearMap)) :
    Nonempty (KerrSimpleAngularNeighborhood M m ω₀ c r) := by
  classical
  let V := kerrModePotential M m
  let z₀ : ℂ := ω₀
  let P := fun ω => normalizedCircle (angularResolvent m (V ω)) c r
  let S := LinearMap.range (P z₀).toLinearMap
  let n := Module.finrank ℂ S
  have hV : Differentiable ℂ V := kerrAngularPerturbation_hol M _
  have hP : P z₀ * P z₀ = P z₀ := angularContour_projection hr hSep hUnit
  have hBasis : ∃ (e : OrthonormalBasis (Fin n) ℂ S) (lam : Fin n → ℝ),
      Function.Injective lam ∧ ∀ i, (lam i:ℂ) ∈ ball c r ∧
      ∃ h : SphericalDomain m (e i:AngularCoefficients),
        sphericalOperator m (e i) h + V z₀ (e i) = (lam i:ℂ) • (e i:AngularCoefficients) :=
    angularContour_kerrReal_simple_eigenbasis M m ω₀ hr hSep hUnit hFin
  obtain ⟨e,lam,hLam,hEig⟩ := hBasis
  let d : Fin n → ℂ := fun i => lam i
  let u : Fin n → AngularCoefficients := fun i => e i
  have hd : Function.Injective d := fun _ _ h => hLam (ofReal_injective h)
  obtain ⟨a,ha,hDistances⟩ := finite_center_distance d hd
  have hChoose (i : Fin n) : ∃ s : ℝ, 0 < s ∧ s < a ∧
      closedBall (d i) s ⊆ ball c r ∧ (∀ z ∈ sphere (d i) s, uniformlySeparated m z) ∧
      ∀ z ∈ sphere (d i) s, IsUnit (neumannFactor m (V z₀) z) := by
    have hi : d i ∈ ball c r := (hEig i).1
    let ε := min a (r-dist (d i) c)
    have hε : 0 < ε := lt_min ha (sub_pos.mpr (mem_ball.mp hi))
    obtain ⟨s,hs,hsε,hS,hU⟩ := angularContour_interior_small_circle hi hε hSep hUnit hP hFin
    have hsr := hsε.trans_le (min_le_right a (r-dist (d i) c))
    exact ⟨s,hs,hsε.trans_le (min_le_left _ _),closedBall_subset_ball' (by linarith),hS,hU⟩
  choose s hs hsa hNested hSep' hUnit' using hChoose
  have hDisj {i j : Fin n} (hne : i ≠ j) :
      Disjoint (closedBall (d i) (s i)) (closedBall (d j) (s j)) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hx',dist_triangle_left (d i) (d j) x,
      hDistances i j hne,hsa i,hsa j]
  let Q := fun ω i => normalizedCircle (angularResolvent m (V ω)) (d i) (s i)
  have hAct (i j : Fin n) : Q z₀ i (u j) = if j = i then u j else 0 := by
    have hCenter : d j ∈ closedBall (d j) (s j) := mem_closedBall_self (hs j).le
    obtain ⟨hDom,hE⟩ := (hEig j).2
    by_cases he : j = i
    · subst j
      have hBall : d i ∈ ball (d i) (s i) := mem_ball_self (hs i)
      have hN : d i ∉ sphere (d i) (s i) := fun h => (mem_ball.mp hBall).ne (mem_sphere.mp h)
      rw [ite_eq_left rfl,angularContour_projection_on_eigenvector (hs i) (hSep' i) (hUnit' i)
        hN hDom hE,ite_eq_left hBall]
    · have hN : d j ∉ closedBall (d i) (s i) := fun h => Set.disjoint_left.mp (hDisj (Ne.symm he)) h hCenter
      rw [ite_eq_right he,angularContour_projection_on_eigenvector (hs i) (hSep' i) (hUnit' i)
        (fun h => hN (sphere_subset_closedBall h)) hDom hE, ite_eq_right (fun h => hN (ball_subset_closedBall h))]
  let p : AngularCoefficients → S := fun x => ⟨P z₀ x,⟨x,rfl⟩⟩
  let A := fun x j => ⟪e j,p x⟫_ℂ
  have hSum (x : AngularCoefficients) : (∑ j, A x j • u j) = P z₀ x := by
    have h := congrArg S.subtype (e.sum_repr' (p x))
    rw [map_sum] at h
    simpa only [map_smul,Submodule.subtype_apply,A,u,p] using h
  have hOutput (i : Fin n) (x : AngularCoefficients) :
      Q z₀ i x = A x i • u i := by
    have hPQ : P z₀ * Q z₀ i = Q z₀ i :=
      angularContour_mul_of_nested_disks hr (hs i).le hSep hUnit (hSep' i) (hUnit' i) (hNested i)
    have hQP := (angularContour_commute hr.le (hs i).le hSep hUnit
      (hSep' i) (hUnit' i)).symm.trans hPQ
    have hfix : Q z₀ i (P z₀ x) = Q z₀ i x :=
      congrArg (fun A : CoefficientEnd => A x) hQP
    calc
      _ = Q z₀ i (P z₀ x) := hfix.symm
      _ = ∑ j, Q z₀ i (A x j • u j) :=
        (congrArg (Q z₀ i) (hSum x).symm).trans (map_sum _ _ _)
      _ = _ := ?_
    rw [Finset.sum_eq_single i]
    · rw [map_smul,hAct,ite_eq_left rfl]
    · intro j _ hji
      rw [map_smul,hAct,ite_eq_right hji,smul_zero]
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  have hEq₀ : ∑ i, Q z₀ i = P z₀ := by
    ext x : 1
    rw [sum_apply]
    exact (Finset.sum_congr rfl fun i _ => hOutput i x).trans (hSum x)
  have hRank₀ (i : Fin n) : Module.finrank ℂ (LinearMap.range (Q z₀ i).toLinearMap) = 1 := by
    have hRange : LinearMap.range (Q z₀ i).toLinearMap = Submodule.span ℂ {u i} := by
      apply le_antisymm
      · rintro y ⟨x,rfl⟩
        change Q z₀ i x ∈ Submodule.span ℂ {u i}
        rw [hOutput]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_le]
        intro y hy
        have hy' : y = u i := mem_singleton_iff.mp hy
        exact ⟨u i, (hAct i i).trans (by simp [hy'])⟩
    rw [hRange,finrank_span_singleton]
    have hu : ‖u i‖ = 1 := e.orthonormal.1 i
    exact norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hLocal (i : Fin n) : ∀ᶠ ω in 𝓝 z₀,
      (∀ z ∈ sphere (d i) (s i), IsUnit (neumannFactor m (V ω) z)) ∧
      ‖Q z₀ i - Q ω i‖ < 1 := by
    obtain ⟨p,hp,hU⟩ := angularContour_persistent hV.continuous (hSep' i) (hUnit' i)
    have hc := angularContour_parameter_continuousAt hV (hs i).le (hSep' i) (hUnit' i)
    have hc' : ContinuousAt (fun ω => ‖Q z₀ i - Q ω i‖) z₀ := (continuousAt_const.sub hc).norm
    filter_upwards [ball_mem_nhds z₀ hp,
      hc'.tendsto.eventually (Iio_mem_nhds (show ‖Q z₀ i - Q z₀ i‖ < 1 by simp))] with ω hω hn
    exact ⟨hU ω hω,hn⟩
  have hFc : ContinuousAt (fun ω => ∑ i, Q ω i) z₀ :=
    tendsto_finsetSum Finset.univ (fun i _ =>
      (angularContour_parameter_continuousAt hV (hs i).le (hSep' i) (hUnit' i)).tendsto)
  have hPc : ContinuousAt P z₀ := angularContour_parameter_continuousAt hV hr.le hSep hUnit
  have hClose : ∀ᶠ ω in 𝓝 z₀, ‖P ω - ∑ i, Q ω i‖ < 1 :=
    ((hPc.sub hFc).norm.tendsto).eventually (Iio_mem_nhds
      (show ‖P z₀ - ∑ i, Q z₀ i‖ < 1 by rw [hEq₀,sub_self,norm_zero]; norm_num))
  obtain ⟨b,hb,hOuter⟩ := angularContour_persistent hV.continuous hSep hUnit
  have hAll : ∀ᶠ ω in 𝓝 z₀, (∀ i, ∀ z ∈ sphere (d i) (s i),
      IsUnit (neumannFactor m (V ω) z)) ∧
      (∀ i, Module.finrank ℂ (LinearMap.range (Q ω i).toLinearMap) = 1) ∧
      (∑ i, Q ω i) = P ω := by
    filter_upwards [ball_mem_nhds z₀ hb, eventually_all.mpr hLocal,hClose] with ω hω hL hC
    have hU (i : Fin n) := (hL i).1
    refine ⟨hU,fun i => ?_,?_⟩
    · exact projection_rank_one_of_close
        (angularContour_projection (hs i) (hSep' i) (hUnit' i))
        (angularContour_projection (hs i) (hSep' i) (hU i)) (hRank₀ i) (hL i).2
    · exact angularContour_sum_eq_of_close hr hSep (hOuter ω hω) Finset.univ d s
        (fun i _ => hs i) (fun i _ => hNested i) (fun i _ => hSep' i)
        (fun i _ => hU i) (fun _ _ _ _ h => hDisj h) hC
  obtain ⟨p,hp,hBall⟩ := Metric.mem_nhds_iff.mp hAll
  have hAt (ω : ℂ) (hω : ω ∈ closedBall z₀ (p/2)) :=
    hBall (closedBall_subset_ball (half_lt_self hp) hω)
  exact ⟨⟨n,d,s,p/2,half_pos hp,hs,hNested,(fun {_ _} h => hDisj h),hSep',
    fun ω hω => (hAt ω hω).1,fun ω hω => (hAt ω hω).2.1,fun ω hω => (hAt ω hω).2.2⟩⟩

theorem kerrSimpleCumulativeAngularNeighborhood_exists (M : ℝ) (m : ℤ) (ω₀ : ℝ) (n : ℕ)
    (hSmall : 8*‖kerrModePotential M m (ω₀:ℂ)‖ < midpointMargin m n) :
    Nonempty (KerrSimpleAngularNeighborhood M m ω₀ 0 (midpointRadius m n)) := by
  let V := kerrModePotential M m (ω₀:ℂ)
  have hs : 0 < midpointMargin m n := midpointMargin_pos m n
  have hSep (z : ℂ) (hz : z ∈ sphere 0 (midpointRadius m n)) : uniformlySeparated m z :=
    ⟨_,hs,midpoint_sphere_gap m n hz⟩
  have hUnit (z : ℂ) (hz : z ∈ sphere 0 (midpointRadius m n)) : IsUnit (neumannFactor m V z) := by
    apply neumannFactor_unit
    apply (norm_mul_le _ _).trans_lt
    apply (mul_le_mul_of_nonneg_left (freeResolvent_bound hs (midpoint_sphere_gap m n hz))
      (norm_nonneg V)).trans_lt
    rw [← div_eq_mul_inv,div_lt_iff₀ hs,one_mul]
    change 8*‖V‖ < midpointMargin m n at hSmall
    linarith only [hSmall,norm_nonneg V]
  exact kerrSimpleAngularNeighborhood_exists M m ω₀ (midpointRadius_pos m n) hSep hUnit
    (cumulativeAngularContour_finiteDimensional m V n hSmall)

end
end ExtremalKerr.AngularSpectral
