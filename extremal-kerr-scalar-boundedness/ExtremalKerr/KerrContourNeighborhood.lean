import ExtremalKerr.AngularContourCover
import ExtremalKerr.KerrClusterUniqueness
import ExtremalKerr.KerrContourGreenPatch
import Mathlib.Order.Filter.Finite

/-! Fixed local Green circles exhausting a finite angular part throughout a frequency disk. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Metric Set Radial.Entire
open scoped Topology BigOperators

/-- A finite family of regular Kerr circles with fixed centers and radii,
whose projections sum to the enclosing angular projection. -/
structure KerrClusterNeighborhood {M : ℝ} (hM : 0 < M) (m : ℤ) (ζ c : ℂ) (r : ℝ) where
  centers : Finset ℂ
  radius : ℂ → ℝ
  width : ℝ
  width_pos : 0 < width
  positiveImag : ∀ ω ∈ closedBall ζ width, 0 < ω.im
  radius_pos : ∀ ν ∈ centers, 0 < radius ν
  nested : ∀ ν ∈ centers, closedBall ν (radius ν) ⊆ ball c r
  disjoint : ∀ ν ∈ centers, ∀ μ ∈ centers, ν ≠ μ →
    Disjoint (closedBall ν (radius ν)) (closedBall μ (radius μ))
  separated : ∀ ν ∈ centers, ∀ z ∈ sphere ν (radius ν), uniformlySeparated m z
  unit : ∀ ω ∈ closedBall ζ width, ∀ ν ∈ centers, ∀ z ∈ sphere ν (radius ν),
    IsUnit (neumannFactor m (kerrModePotential M m ω) z)
  regular : ∀ ω ∈ closedBall ζ width, ∀ ν ∈ centers, ∀ z ∈ closedBall ν (radius ν),
    (ω,z) ∈ kerrModeRegular hM (m:ℝ)
  projection_sum : ∀ ω ∈ closedBall ζ width,
    (∑ ν ∈ centers, normalizedCircle (angularResolvent m (kerrModePotential M m ω)) ν (radius ν)) =
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) c r

/-- The part of a closed frequency disk in the closed upper half-plane. -/
def closedUpperFrequencyDisk (ζ : ℂ) (d : ℝ) : Set ℂ :=
  closedBall ζ d ∩ {ω : ℂ | 0 ≤ ω.im}

theorem isCompact_closedUpperFrequencyDisk (ζ : ℂ) (d : ℝ) :
    IsCompact (closedUpperFrequencyDisk ζ d) :=
  (isCompact_closedBall ζ d).inter_right (isClosed_le continuous_const continuous_im)

/-- A fixed angular-circle family on a closed upper frequency disk. -/
structure KerrClosedClusterNeighborhood {M : ℝ} (hM : 0 < M) (m : ℤ) (ζ c : ℂ) (r : ℝ) where
  centers : Finset ℂ
  radius : ℂ → ℝ
  width : ℝ
  width_pos : 0 < width
  radius_pos : ∀ ν ∈ centers, 0 < radius ν
  nested : ∀ ν ∈ centers, closedBall ν (radius ν) ⊆ ball c r
  disjoint : ∀ ν ∈ centers, ∀ μ ∈ centers, ν ≠ μ →
    Disjoint (closedBall ν (radius ν)) (closedBall μ (radius μ))
  separated : ∀ ν ∈ centers, ∀ z ∈ sphere ν (radius ν), uniformlySeparated m z
  unit : ∀ ω ∈ closedUpperFrequencyDisk ζ width, ∀ ν ∈ centers, ∀ z ∈ sphere ν (radius ν),
    IsUnit (neumannFactor m (kerrModePotential M m ω) z)
  regular : ∀ ω ∈ closedUpperFrequencyDisk ζ width, ∀ ν ∈ centers, ∀ z ∈ closedBall ν (radius ν),
    (ω,z) ∈ kerrModeRegular hM (m:ℝ)
  projection_sum : ∀ ω ∈ closedUpperFrequencyDisk ζ width,
    (∑ ν ∈ centers, normalizedCircle (angularResolvent m (kerrModePotential M m ω)) ν (radius ν)) =
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) c r

/-- At a positive imaginary point inside the frequency disk, the same
circle family admits a full disk in the open upper half-plane. -/
theorem KerrClosedClusterNeighborhood.open_at {M : ℝ} {hM : 0 < M} {m : ℤ} {ζ c : ℂ} {r : ℝ}
    (N : KerrClosedClusterNeighborhood hM m ζ c r)
    {ω : ℂ} (hω : ω ∈ ball ζ N.width) (hIm : 0 < ω.im) :
    ∃ P : KerrClusterNeighborhood hM m ω c r, P.centers = N.centers ∧ P.radius = N.radius := by
  have hΔ : 0 < N.width-dist ω ζ := sub_pos.mpr (mem_ball.mp hω)
  obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const continuous_im).mem_nhds hIm)
  let d := min (a/2) ((N.width-dist ω ζ)/2)
  have hd : 0 < d := lt_min (half_pos ha) (half_pos hΔ)
  have hdA : d < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hdBound : d ≤ (N.width-dist ω ζ)/2 := min_le_right _ _
  have hdN : d + dist ω ζ < N.width := by linarith
  have hPos (z : ℂ) (hz : z ∈ closedBall ω d) : 0 < z.im :=
    hA (closedBall_subset_ball hdA hz)
  have hSub (z : ℂ) (hz : z ∈ closedBall ω d) : z ∈ closedUpperFrequencyDisk ζ N.width :=
    ⟨ball_subset_closedBall (closedBall_subset_ball' hdN hz),(hPos z hz).le⟩
  exact ⟨{
    centers := N.centers
    radius := N.radius
    width := d
    width_pos := hd
    positiveImag := hPos
    radius_pos := N.radius_pos
    nested := N.nested
    disjoint := N.disjoint
    separated := N.separated
    unit := fun z hz => N.unit z (hSub z hz)
    regular := fun z hz => N.regular z (hSub z hz)
    projection_sum := fun z hz => N.projection_sum z (hSub z hz)
  },rfl,rfl⟩

private theorem finite_disk_scale (t : Finset ℂ) :
    ∃ a : ℝ, 0 < a ∧ ∀ ν ∈ t, ∀ μ ∈ t, ν ≠ μ → 2*a < dist ν μ := by
  have he : ∀ᶠ a : ℝ in 𝓝 0, ∀ ν ∈ t, ∀ μ ∈ t, ν ≠ μ → 2*a < dist ν μ := by
    refine t.eventually_all.mpr (fun ν _ => t.eventually_all.mpr (fun μ _ => ?_))
    by_cases h : ν = μ
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · filter_upwards [eventually_lt_nhds (half_pos (dist_pos.mpr h))] with a ha
      intro _
      linarith
  obtain ⟨a,ha,hBall⟩ := Metric.mem_nhds_iff.mp he
  have hf : a/2 ∈ ball 0 a := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos ha)]
    exact half_lt_self ha
  exact ⟨a/2,half_pos ha,hBall hf⟩

set_option maxHeartbeats 1100000 in
/-- At an admissible closed upper-half-plane frequency the finite angular
cluster admits a common disjoint family of regular radial Green circles. -/
theorem kerrClosedContourNeighborhood_exists {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ c : ℂ} {r : ℝ}
    (hPar : (ζ,0) ∈ kerrModeParameters M (m:ℝ)) (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    (hFin : FiniteDimensional ℂ (LinearMap.range
      (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap)) :
    Nonempty (KerrClosedClusterNeighborhood hM m ζ c r) := by
  classical
  let V := kerrModePotential M m
  let P := fun ω => normalizedCircle (angularResolvent m (V ω)) c r
  let S := LinearMap.range (P ζ).toLinearMap
  let : FiniteDimensional ℂ S := hFin
  have hV : Differentiable ℂ V := kerrAngularPerturbation_hol M _
  have hP : P ζ * P ζ = P ζ := angularContour_projection hr hSep hUnit
  obtain ⟨A,_,hAction,hAregular⟩ := kerrContour_restriction_regular_closed hM m hPar hr.le hSep hUnit hP
  let t := (Module.End.finite_spectrum A.toLinearMap).toFinset
  have ht (ν : ℂ) : ν ∈ t ↔ Module.End.HasEigenvalue A.toLinearMap ν := by
    dsimp only [t]
    rw [Set.Finite.mem_toFinset,Module.End.hasEigenvalue_iff_mem_spectrum]
  have hInside (ν : ℂ) (hν : ν ∈ t) : ν ∈ ball c r := by
    obtain ⟨u,hu⟩ := ((ht ν).mp hν).exists_hasEigenvector
    obtain ⟨hd,hDe⟩ := hAction u
    have hne : (u : AngularCoefficients) ≠ 0 :=
      fun h => (Module.End.hasEigenvector_iff.mp hu).2 (Subtype.ext h)
    have he : sphericalOperator m u hd + V ζ u = ν • (u : AngularCoefficients) :=
      hDe.trans (congrArg Subtype.val hu.apply_eq_smul)
    exact angularEigenvector_mem_ball hr hSep hUnit hd hne (projection_fixed hP u.property) he
  obtain ⟨a,ha,hDistances⟩ := finite_disk_scale t
  have hChosen (ν : ℂ) : ∃ s : ℝ, ν ∈ t →
      0 < s ∧ s < a ∧ closedBall ν s ⊆ ball c r ∧
      (∀ z ∈ sphere ν s, uniformlySeparated m z) ∧
      ∀ᶠ ω in 𝓝 ζ,
        (∀ z ∈ sphere ν s, IsUnit (neumannFactor m (V ω) z)) ∧
        ∀ z ∈ closedBall ν s, 0 ≤ ω.im → (ω,z) ∈ kerrModeRegular hM (m:ℝ) := by
    by_cases hν : ν ∈ t
    · obtain ⟨b,hb,hB⟩ := kerrModeRegular_product hM (m:ℝ) (hAregular ν ((ht ν).mp hν))
      have hνr := mem_ball.mp (hInside ν hν)
      let ε := min a (min b (r - dist ν c))
      have hε : 0 < ε := lt_min ha (lt_min hb (sub_pos.mpr hνr))
      obtain ⟨s,hs,hsε,hS,hU⟩ := angularContour_interior_small_circle
        (hInside ν hν) hε hSep hUnit hP hFin
      have hsa : s < a := hsε.trans_le (min_le_left _ _)
      have hsb : s < b := hsε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hsr : s < r - dist ν c := hsε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨d,hd,hD⟩ := angularContour_persistent hV.continuous hS hU
      refine ⟨s,fun _ => ⟨hs,hsa,closedBall_subset_ball' (by linarith),hS,?_⟩⟩
      filter_upwards [ball_mem_nhds ζ hd,closedBall_mem_nhds ζ hb] with ω hω hω'
      exact ⟨hD ω hω,fun z hz => hB ω hω' z (closedBall_subset_closedBall hsb.le hz)⟩
    · exact ⟨1,fun h => (hν h).elim⟩
  choose s hs using hChosen
  have hs₀ (ν : ℂ) (hν : ν ∈ t) := (hs ν hν).1
  have hNested (ν : ℂ) (hν : ν ∈ t) := (hs ν hν).2.2.1
  have hSep' (ν : ℂ) (hν : ν ∈ t) := (hs ν hν).2.2.2.1
  have hLocal (ν : ℂ) (hν : ν ∈ t) := (hs ν hν).2.2.2.2
  have hDisj (ν : ℂ) (hν : ν ∈ t) (μ : ℂ) (hμ : μ ∈ t) (hne : ν ≠ μ) :
      Disjoint (closedBall ν (s ν)) (closedBall μ (s μ)) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h₁ := mem_closedBall.mp hx
    have h₂ := mem_closedBall.mp hx'
    have h₃ := dist_triangle_left ν μ x
    have h₄ := hDistances ν hν μ hμ hne
    linarith [(hs ν hν).2.1,(hs μ hμ).2.1]
  have hUnit₀ (ν : ℂ) (hν : ν ∈ t) := (hLocal ν hν).self_of_nhds.1
  have hCover (ν : ℂ) (u : AngularCoefficients) (hd : SphericalDomain m u)
      (hu : u ∈ S) (hne : u ≠ 0) (he : sphericalOperator m u hd+V ζ u = ν • u) :
      ∃ i ∈ t, ν ∈ ball i (s i) := by
    let x : S := ⟨u,hu⟩
    obtain ⟨hx,hxA⟩ := hAction x
    have hEq : A x = ν • x := Subtype.ext (hxA.symm.trans he)
    have hEig : Module.End.HasEigenvector A.toLinearMap ν x := Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr hEq,fun h => hne (congrArg Subtype.val h)⟩
    have hν := (ht ν).mpr (Module.End.hasEigenvalue_of_hasEigenvector hEig)
    exact ⟨ν,hν,mem_ball_self (hs₀ ν hν)⟩
  let F := fun ω => ∑ ν ∈ t, normalizedCircle (angularResolvent m (V ω)) ν (s ν)
  have hEq₀ : F ζ = P ζ := angularContour_sum_of_eigenvalue_cover hr hSep hUnit hFin
    t id s hs₀ hNested hSep' hUnit₀ hDisj hCover
  have hFc : ContinuousAt F ζ :=
    tendsto_finsetSum t (fun ν hν => (angularContour_parameter_continuousAt hV (hs₀ ν hν).le
      (hSep' ν hν) (hUnit₀ ν hν)).tendsto)
  have hPc : ContinuousAt P ζ := angularContour_parameter_continuousAt hV hr.le hSep hUnit
  have hBound : ‖P ζ - F ζ‖ < 1 := by rw [hEq₀,sub_self,norm_zero]; norm_num
  have hClose : ∀ᶠ ω in 𝓝 ζ, ‖P ω - F ω‖ < 1 :=
    ((hPc.sub hFc).norm.tendsto).eventually (eventually_lt_nhds hBound)
  obtain ⟨δ,hδ,hOuter⟩ := angularContour_persistent hV.continuous hSep hUnit
  have hAll : ∀ᶠ ω in 𝓝 ζ,
      (∀ ν ∈ t, ∀ z ∈ sphere ν (s ν), IsUnit (neumannFactor m (V ω) z)) ∧
      (∀ ν ∈ t, ∀ z ∈ closedBall ν (s ν), 0 ≤ ω.im → (ω,z) ∈ kerrModeRegular hM (m:ℝ)) ∧
      F ω = P ω := by
    filter_upwards [ball_mem_nhds ζ hδ,t.eventually_all.mpr hLocal,hClose] with ω hω hL hC
    have hU (ν : ℂ) (hν : ν ∈ t) := (hL ν hν).1
    exact ⟨hU,fun ν hν => (hL ν hν).2,
      angularContour_sum_eq_of_close hr hSep (hOuter ω hω) t id s hs₀ hNested hSep' hU hDisj hC⟩
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hAll
  have hAt (ω : ℂ) (hω : ω ∈ closedUpperFrequencyDisk ζ (d/2)) :=
    hD (closedBall_subset_ball (half_lt_self hd) hω.1)
  exact ⟨{
    centers := t
    radius := s
    width := d/2
    width_pos := half_pos hd
    radius_pos := hs₀
    nested := hNested
    disjoint := hDisj
    separated := hSep'
    unit := fun ω hω => (hAt ω hω).1
    regular := fun ω hω ν hν z hz => (hAt ω hω).2.1 ν hν z hz hω.2
    projection_sum := fun ω hω => (hAt ω hω).2.2
  }⟩

/-- A cumulative angular projection away from the radial thresholds admits
fixed local Green circles on a closed upper frequency disk. -/
theorem kerrClosedCumulativeContourNeighborhood_exists {M : ℝ} (hM : 0 < M) (m : ℤ)
    {ζ : ℂ} (hPar : (ζ,0) ∈ kerrModeParameters M (m:ℝ)) (n : ℕ)
    (hSmall : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n) :
    Nonempty (KerrClosedClusterNeighborhood hM m ζ 0 (midpointRadius m n)) := by
  let V := kerrModePotential M m ζ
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
  exact kerrClosedContourNeighborhood_exists hM m hPar (midpointRadius_pos m n) hSep hUnit
    (cumulativeAngularContour_finiteDimensional m V n hSmall)

/-- Near any positive imaginary frequency the finite angular cluster admits
a simultaneous radial Green representation on a disjoint family of circles. -/
theorem kerrContourNeighborhood_exists {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ c : ℂ} {r : ℝ}
    (hζ : 0 < ζ.im) (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    (hFin : FiniteDimensional ℂ (LinearMap.range
      (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap)) :
    Nonempty (KerrClusterNeighborhood hM m ζ c r) := by
  obtain ⟨N⟩ := kerrClosedContourNeighborhood_exists hM m (kerrModeParameters_of_pos_im hM hζ)
    hr hSep hUnit hFin
  obtain ⟨P,_,_⟩ := N.open_at (mem_ball_self N.width_pos) hζ
  exact ⟨P⟩

/-- The angular truncations used in the full scalar series admit the local
finite Green representation for every sufficiently large truncation. -/
theorem kerrCumulativeContourNeighborhood_exists {M : ℝ} (hM : 0 < M) (m : ℤ)
    {ζ : ℂ} (hζ : 0 < ζ.im) (n : ℕ)
    (hSmall : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n) :
    Nonempty (KerrClusterNeighborhood hM m ζ 0 (midpointRadius m n)) := by
  obtain ⟨N⟩ := kerrClosedCumulativeContourNeighborhood_exists hM m (kerrModeParameters_of_pos_im hM hζ) n hSmall
  obtain ⟨P,_,_⟩ := N.open_at (mem_ball_self N.width_pos) hζ
  exact ⟨P⟩

end
end ExtremalKerr.AngularSpectral
