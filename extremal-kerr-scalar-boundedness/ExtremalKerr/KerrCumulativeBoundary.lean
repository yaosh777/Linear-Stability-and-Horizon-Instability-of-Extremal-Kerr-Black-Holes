import ExtremalKerr.KerrCumulativeFrequency
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The ordinary real boundary of finite cumulative responses for the switched source. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex

theorem kerrModeParameters_real_noncritical {M m ω : ℝ} {ν : ℂ}
    (hω : ω ≠ 0) (hκ : realKappa M m ω ≠ 0) :
    ((ω:ℂ),ν) ∈ kerrModeParameters M m := by
  refine ⟨by simp,ofReal_ne_zero.mpr hω,?_⟩
  rw [kappa_real]
  exact ofReal_ne_zero.mpr hκ

end
end ExtremalKerr.Radial.Entire

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set MeasureTheory Radial.Entire
open scoped Topology BigOperators

def KerrClosedClusterNeighborhood.response {M : ℝ} {hM : 0 < M}
    {m : ℤ} {ζ c : ℂ} {r : ℝ} (N : KerrClosedClusterNeighborhood hM m ζ c r)
    (ω : ℂ) (J : ℝ → AngularCoefficients) (y : ℝ) : AngularCoefficients :=
  ∑ ν ∈ N.centers, kerrContourSource hM m ν (N.radius ν) ω J y

/-- The contour formula in a closed upper disk agrees with the cumulative
response at interior positive imaginary frequencies. -/
theorem kerrCumulativeResponse_eq_closedLocal {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ζ : ℂ} (N : KerrClosedClusterNeighborhood hM m ζ 0 (midpointRadius m n))
    {ω : ℂ} (hω : ω ∈ ball ζ N.width) (hIm : 0 < ω.im)
    (hSmall : 8*‖kerrModePotential M m ω‖ < midpointMargin m n)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun x => ‖(kerrAxisWeight M ω.im x:ℂ) • J x‖^2))
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) (y : ℝ) :
    kerrCumulativeResponse hM m n ω J y = N.response ω J y := by
  obtain ⟨P,ht,hs⟩ := N.open_at hω hIm
  have h := kerrCumulativeResponse_eq_local hM m n P (mem_closedBall_self P.width_pos.le)
    hSmall hJ hI hY y
  simpa only [KerrClusterNeighborhood.response, KerrClosedClusterNeighborhood.response,ht,hs] using h

/-- The finite cumulative Green formula at an ordinary real frequency. -/
def kerrRealCumulativeResponse {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ) (ω : ℝ)
    (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    (J : ℝ → AngularCoefficients) (y : ℝ) : AngularCoefficients :=
  (Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
    (kerrModeParameters_real_noncritical hω hκ) n hSmall)).response (ω:ℂ) J y

end
end ExtremalKerr.AngularSpectral

namespace ExtremalKerr
noncomputable section
open Complex Filter Metric Set MeasureTheory AngularSpectral Radial.Entire Chart
open scoped BigOperators Topology
attribute [local instance] positivePeriod

set_option maxHeartbeats 700000 in
/-- At an ordinary real frequency a holomorphic source with a locally
uniform weighted bound has the canonical real Green trace. -/
theorem kerrCumulativeResponse_real_graph_extension
    {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    {L : ℂ → ℝ → AngularCoefficients}
    (hLc : Continuous (fun p : ℂ × ℝ => L p.1 p.2))
    (hLHol : ∀ x, Differentiable ℂ (L · x))
    (hBounds : ∀ K : Set ℂ, IsCompact K →
      ∃ Y B : ℝ, 0 ≤ B ∧
        (∀ ζ ∈ K, ∀ x > Y, L ζ x = 0) ∧
        (∀ ζ ∈ K, ∀ x, ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖ ≤ B) ∧
        ∀ ζ ∈ K, Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖^2))
    (y : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∃ W A : ℂ → AngularCoefficients,
      ContinuousOn W (closedUpperFrequencyDisk (ω:ℂ) d) ∧
      ContinuousOn A (closedUpperFrequencyDisk (ω:ℂ) d) ∧
      (∀ ζ ∈ closedUpperFrequencyDisk (ω:ℂ) d,
        ∃ hDom : SphericalDomain m (W ζ), sphericalOperator m (W ζ) hDom = A ζ) ∧
      EqOn (fun ζ => kerrCumulativeResponse hM m n ζ (L ζ) y) W
        (ball (ω:ℂ) d ∩ {ζ : ℂ | 0 < ζ.im}) ∧
      W (ω:ℂ) = kerrRealCumulativeResponse hM m n ω hω hκ hSmall (L (ω:ℂ)) y := by
  let ζ₀ : ℂ := (ω:ℂ)
  let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
    (kerrModeParameters_real_noncritical hω hκ) n hSmall)
  let W := fun ζ => N.response ζ (L ζ) y
  have hV : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hSize : Continuous (fun ζ => 8*‖kerrModePotential M m ζ‖) := hV.continuous.norm.const_mul _
  obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hSize continuous_const).mem_nhds hSmall)
  let d := min N.width (a/2)
  have hd := lt_min N.width_pos (half_pos ha)
  let K := closedUpperFrequencyDisk ζ₀ d
  let U := ball ζ₀ d ∩ {ζ : ℂ | 0 < ζ.im}
  have hKW : K ⊆ closedUpperFrequencyDisk ζ₀ N.width :=
    fun _ hz => ⟨closedBall_subset_closedBall (min_le_left _ _) hz.1,hz.2⟩
  have hUK : U ⊆ K := by
    intro z hz
    have hIm : 0 < z.im := hz.2
    exact ⟨ball_subset_closedBall hz.1,show z ∈ {q : ℂ | 0 ≤ q.im} from hIm.le⟩
  have hks (ζ : ℂ) (hζ : ζ ∈ K) : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n :=
    hA (closedBall_subset_ball ((min_le_right N.width (a/2)).trans_lt (half_lt_self ha)) hζ.1)
  have hK : IsCompact K := isCompact_closedUpperFrequencyDisk ζ₀ d
  obtain ⟨Y,B,hB,hY,hWJ,hI⟩ := hBounds K hK
  have hLocal (ν : ℂ) (hν : ν ∈ N.centers) :
      let F := fun ζ => kerrContourSource hM m ν (N.radius ν) ζ (L ζ) y
      ContinuousOn F K ∧ ∃ A : ℂ → AngularCoefficients, ContinuousOn A K ∧
        ∀ ζ ∈ K, ∃ hDom : SphericalDomain m (F ζ), sphericalOperator m (F ζ) hDom = A ζ := by
    have hG := kerrContourSource_horizon_graph_regular hM m (N.radius_pos ν hν).le hK
      (isOpen_ball.inter (isOpen_lt continuous_const continuous_im)) hUK (fun _ hζ => hζ.2)
      (N.separated ν hν) (fun ζ hζ => N.unit ζ (hKW hζ) ν hν)
      (fun p hp => N.regular p.1 (hKW hp.1) ν hν p.2 (sphere_subset_closedBall hp.2))
      hLc.continuousOn (fun x => (hLHol x).differentiableOn) hY hB hWJ y
    exact ⟨hG.1.1,hG.2⟩
  classical
  let C := fun ν : ℂ => if hν : ν ∈ N.centers then (hLocal ν hν).2.choose else fun _ => 0
  have hC (ν : ℂ) (hν : ν ∈ N.centers) : ContinuousOn (C ν) K := by
    rw [show C ν = (hLocal ν hν).2.choose from dite_eq_left hν]
    exact (hLocal ν hν).2.choose_spec.1
  have hA (ζ : ℂ) (hζ : ζ ∈ K) :
      ∃ hDom : SphericalDomain m (W ζ),
        sphericalOperator m (W ζ) hDom = ∑ ν ∈ N.centers, C ν ζ := by
    apply sphericalOperator_finset_sum N.centers
    intro ν hν
    rw [show C ν = (hLocal ν hν).2.choose from dite_eq_left hν]
    exact (hLocal ν hν).2.choose_spec.2 ζ hζ
  have hCont : ContinuousOn W K := continuousOn_finsetSum N.centers (fun ν hν => (hLocal ν hν).1)
  refine ⟨d,hd,W,fun ζ => ∑ ν ∈ N.centers, C ν ζ,hCont,
    continuousOn_finsetSum N.centers hC,hA,?_,rfl⟩
  intro ζ hζ
  have hζK := hUK hζ
  have hIm : 0 < ζ.im := hζ.2
  let e := fun x : ℝ => (ζ,x)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hLζ : Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e) := hLc.comp he
  exact kerrCumulativeResponse_eq_closedLocal hM m n N
    (ball_subset_ball (min_le_left _ _) hζ.1) hIm (hks ζ hζK) hLζ (hI ζ hζK) (hY ζ hζK) y

/-- At an ordinary real frequency, the actual finite cumulative response
extends in the spherical graph norm to the real Green contour formula. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_graph_extension
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ d : ℝ, 0 < d ∧ ∃ W A : ℂ → AngularCoefficients,
      ContinuousOn W (closedUpperFrequencyDisk (ω:ℂ) d) ∧
      ContinuousOn A (closedUpperFrequencyDisk (ω:ℂ) d) ∧
      (∀ ζ ∈ closedUpperFrequencyDisk (ω:ℂ) d,
        ∃ hDom : SphericalDomain m (W ζ), sphericalOperator m (W ζ) hDom = A ζ) ∧
      EqOn (fun ζ => kerrCumulativeResponse hM m n ζ (L ζ) y) W
        (ball (ω:ℂ) d ∩ {ζ : ℂ | 0 < ζ.im}) ∧
      W (ω:ℂ) = kerrRealCumulativeResponse hM m n ω hω hκ hSmall (L (ω:ℂ)) y := by
  exact kerrCumulativeResponse_real_graph_extension hM m n hω hκ hSmall
    (logarithmicFrequencySource_continuous M b (h.components.continuous 0) m)
    (logarithmicFrequencySource_hol M b (h.components.continuous 0) m)
    (fun _ hK => h.logarithmicFrequencySource_bounds hM m hK) y

/-- The ordinary real extension in the angular coefficient norm. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_extension
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ d : ℝ, 0 < d ∧ ∃ W : ℂ → AngularCoefficients,
      ContinuousOn W (closedUpperFrequencyDisk (ω:ℂ) d) ∧
      EqOn (fun ζ => kerrCumulativeResponse hM m n ζ (L ζ) y) W
        (ball (ω:ℂ) d ∩ {ζ : ℂ | 0 < ζ.im}) ∧
      W (ω:ℂ) = kerrRealCumulativeResponse hM m n ω hω hκ hSmall (L (ω:ℂ)) y := by
  obtain ⟨d,hd,W,_,hC,_,_,hEq,hValue⟩ :=
    h.cumulativeFrequencyResponse_real_graph_extension hM m n hω hκ hSmall y
  exact ⟨d,hd,W,hC,hEq,hValue⟩

theorem CauchyEstimates.cumulativeFrequencyResponse_real_tendsto
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    Tendsto (fun ζ => kerrCumulativeResponse hM m n ζ (L ζ) y)
      (𝓝[{ζ : ℂ | 0 < ζ.im}] (ω:ℂ))
      (𝓝 (kerrRealCumulativeResponse hM m n ω hω hκ hSmall (L (ω:ℂ)) y)) := by
  obtain ⟨d,hd,W,hCont,hEq,hValue⟩ := h.cumulativeFrequencyResponse_real_extension hM m n hω hκ hSmall y
  let ζ₀ : ℂ := (ω:ℂ)
  let S : Set ℂ := {ζ | 0 < ζ.im}
  let K := closedUpperFrequencyDisk ζ₀ d
  have hζK : ζ₀ ∈ K := ⟨mem_closedBall_self hd.le,by simp [ζ₀]⟩
  have hId : Tendsto id (𝓝[S] ζ₀) (𝓝[K] ζ₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuousAt_id.continuousWithinAt,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds ζ₀ hd),
      self_mem_nhdsWithin] with ζ hζ hIm
    have hi : 0 < ζ.im := hIm
    exact ⟨hζ,show ζ ∈ {q : ℂ | 0 ≤ q.im} from hi.le⟩
  have hLim := (hCont ζ₀ hζK).tendsto.comp hId
  rw [show W ζ₀ = _ from hValue] at hLim
  apply hLim.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ₀ hd),
    self_mem_nhdsWithin] with ζ hζ hIm
  exact (hEq ⟨hζ,hIm⟩).symm

/-- At each fixed exterior observation radius a compact set of ordinary
real frequencies has a common nearby upper-half-plane bound for the
finite cumulative response in the angular coefficient norm. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_bounded_near_real_compact
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K)
    (hOrd : ∀ ω ∈ K, ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
      8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ U : Set ℂ, IsOpen U ∧ Complex.ofReal '' K ⊆ U ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ U, 0 < ζ.im →
        ‖kerrCumulativeResponse hM m n ζ (L ζ) y‖ ≤ B := by
  classical
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  have hLocal (ω : K) : ∃ d B : ℝ, 0 < d ∧ 0 ≤ B ∧
      ∀ ζ ∈ ball (ω.val:ℂ) d, 0 < ζ.im → ‖kerrCumulativeResponse hM m n ζ (L ζ) y‖ ≤ B := by
    obtain ⟨d,hd,W,hC,hEq,_⟩ := h.cumulativeFrequencyResponse_real_extension hM m n
      (hOrd _ ω.property).1 (hOrd _ ω.property).2.1 (hOrd _ ω.property).2.2 y
    obtain ⟨B,hB⟩ := (isCompact_closedUpperFrequencyDisk (ω.val:ℂ) d).exists_bound_of_continuousOn hC
    refine ⟨d,max 0 B,hd,le_max_left _ _,?_⟩
    intro ζ hζ hIm
    have hVal : kerrCumulativeResponse hM m n ζ (L ζ) y = W ζ :=
      hEq (show ζ ∈ ball (ω.val:ℂ) d ∩ {z : ℂ | 0 < z.im} from ⟨hζ,hIm⟩)
    rw [hVal]
    exact (hB ζ ⟨ball_subset_closedBall hζ,show ζ ∈ {q : ℂ | 0 ≤ q.im} from hIm.le⟩).trans
      (le_max_right _ _)
  choose d B hd hB hLocalBound using hLocal
  let V := fun ω : K => ball (ω.val:ℂ) (d ω)
  have hCov : Complex.ofReal '' K ⊆ ⋃ ω : K, V ω := by
    rintro _ ⟨ω,hω,rfl⟩
    exact mem_iUnion.mpr ⟨⟨ω,hω⟩,mem_ball_self (hd ⟨ω,hω⟩)⟩
  obtain ⟨t,ht⟩ := (hK.image Complex.continuous_ofReal).elim_finite_subcover V
    (fun _ => isOpen_ball) hCov
  let C := ∑ ω ∈ t, B ω
  refine ⟨⋃ ω ∈ t, V ω,isOpen_biUnion (fun _ _ => isOpen_ball),ht,C,Finset.sum_nonneg (fun _ _ => hB _),?_⟩
  intro ζ hζ hIm
  obtain ⟨ω,hω⟩ := mem_iUnion.mp hζ
  obtain ⟨hωt,hζω⟩ := mem_iUnion.mp hω
  have hBC : B ω ≤ C := Finset.single_le_sum (f := B) (fun x _ => hB x) hωt
  exact (hLocalBound ω ζ hζω hIm).trans hBC

set_option maxHeartbeats 900000 in
/-- On compact ordinary real-frequency sets, the finite cumulative response
converges in the integral of the angular coefficient norm to its real trace. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_L1
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K)
    (hOrd : ∀ ω ∈ K, ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
      8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ Z : ℝ → AngularCoefficients,
      (∀ ω (hω : ω ∈ K),
        Z ω = kerrRealCumulativeResponse hM m n ω (hOrd ω hω).1
          (hOrd ω hω).2.1 (hOrd ω hω).2.2 (L (ω:ℂ)) y) ∧
      Tendsto (fun ε : ℝ => ∫ ω in K,
        ‖kerrCumulativeResponse hM m n ((ω:ℂ)+I*(ε:ℂ)) (L ((ω:ℂ)+I*(ε:ℂ))) y - Z ω‖)
        (𝓝[>] 0) (𝓝 0) := by
  classical
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let Z := fun ω : ℝ =>
    if hω : ω ∈ K then kerrRealCumulativeResponse hM m n ω (hOrd ω hω).1
      (hOrd ω hω).2.1 (hOrd ω hω).2.2 (L (ω:ℂ)) y else 0
  have hZ (ω : ℝ) (hω : ω ∈ K) : Z ω = kerrRealCumulativeResponse hM m n ω
      (hOrd ω hω).1 (hOrd ω hω).2.1 (hOrd ω hω).2.2 (L (ω:ℂ)) y :=
    dite_eq_left hω
  refine ⟨Z,hZ,?_⟩
  obtain ⟨U,hU,hKU,B,hB,hBound⟩ :=
    h.cumulativeFrequencyResponse_bounded_near_real_compact hM m n hK hOrd y
  let T := {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m n} ∩ U
  let S : Set ℂ := {ζ | 0 < ζ.im}
  let v := fun p : ℝ × ℝ => (p.1:ℂ)+I*(p.2:ℂ)
  let R := fun ε ω : ℝ => kerrCumulativeResponse hM m n (v (ω,ε)) (L (v (ω,ε))) y
  let μ : Measure ℝ := volume.restrict K
  have hv : Continuous v := by unfold v; fun_prop
  have hvIm (ω ε : ℝ) : (v (ω,ε)).im = ε := by
    simp [v,add_im,mul_im]
  have hV : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hSize : Continuous (fun ζ => 8*‖kerrModePotential M m ζ‖) := hV.continuous.norm.const_mul _
  have hT : IsOpen T := (isOpen_lt hSize continuous_const).inter hU
  have hS : IsOpen S := isOpen_lt continuous_const continuous_im
  have hSub : K ×ˢ ({0} : Set ℝ) ⊆ v ⁻¹' T := by
    rintro ⟨ω,ε⟩ ⟨hω,hε⟩
    have he : ε = 0 := hε
    subst ε
    have hTω : (ω:ℂ) ∈ T := ⟨(hOrd ω hω).2.2,hKU (mem_image_of_mem _ hω)⟩
    simpa [v] using hTω
  obtain ⟨A,D,_,hD,hKA,hD₀,hAD⟩ := generalized_tube_lemma hK isCompact_singleton
    (hT.preimage hv) hSub
  obtain ⟨δ,hδ,hδD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds (hD₀ (mem_singleton 0)))
  have hNear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε he₀ heδ
    exact ⟨he₀,heδ⟩
  have hShift (ε : ℝ) (hε : ε ∈ Ioo 0 δ) (ω : ℝ) (hω : ω ∈ K) : v (ω,ε) ∈ S ∩ T := by
    have heB : ε ∈ ball (0:ℝ) δ := by
      have he : 0 < ε := hε.1
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
      exact hε.2
    refine ⟨?_,hAD (show (ω,ε) ∈ A ×ˢ D from ⟨hKA hω,hδD heB⟩)⟩
    change 0 < (v (ω,ε)).im
    rw [hvIm]
    exact hε.1
  have hLimit (ω : ℝ) (hω : ω ∈ K) :
      Tendsto (R · ω) (𝓝[>] 0) (𝓝 (Z ω)) := by
    have he : Continuous (fun ε : ℝ => v (ω,ε)) := hv.comp (continuous_const.prodMk continuous_id)
    have ht : Tendsto (fun ε : ℝ => v (ω,ε)) (𝓝[>] 0) (𝓝[S] (ω:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have he' : Tendsto (fun ε : ℝ => v (ω,ε)) (𝓝[>] 0) (𝓝 (v (ω,0))) :=
          he.continuousAt.continuousWithinAt
        simpa only [v,ofReal_zero,mul_zero,add_zero] using he'
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        change 0 < (v (ω,ε)).im
        rw [hvIm]
        exact hε
    rw [hZ ω hω]
    exact (h.cumulativeFrequencyResponse_real_tendsto hM m n (hOrd ω hω).1 (hOrd ω hω).2.1
      (hOrd ω hω).2.2 y).comp ht
  have hMain (ε : ℝ) (hε : ε ∈ Ioo 0 δ) (ω : ℝ) (hω : ω ∈ K) : ‖R ε ω‖ ≤ B :=
    hBound (v (ω,ε)) (hShift ε hε ω hω).2.2 (hShift ε hε ω hω).1
  have hZB (ω : ℝ) (hω : ω ∈ K) : ‖Z ω‖ ≤ B :=
    le_of_tendsto (hLimit ω hω).norm (hNear.mono fun ε hε => hMain ε hε ω hω)
  have hHol := h.cumulativeFrequencyResponse_hol hM m n (hS.inter hT)
    (fun ζ (hζ : ζ ∈ S ∩ T) => ⟨hζ.1,hζ.2.1⟩) y
  have hm (ε : ℝ) (hε : ε ∈ Ioo 0 δ) : AEStronglyMeasurable (R ε) μ := by
    let e := fun ω : ℝ => v (ω,ε)
    have he : Continuous e := hv.comp (continuous_id.prodMk continuous_const)
    have hE : MapsTo e K (S ∩ T) := fun ω hω => hShift ε hε ω hω
    have hc : ContinuousOn ((fun ζ => kerrCumulativeResponse hM m n ζ (L ζ) y) ∘ e) K :=
      hHol.continuousOn.comp he.continuousOn hE
    exact hc.aestronglyMeasurable hK.isClosed.measurableSet
  let G := fun ε : ℝ => if ε ∈ Ioo 0 δ then R ε else fun _ => 0
  have hmG (ε : ℝ) : AEStronglyMeasurable (G ε) μ := by
    by_cases hε : ε ∈ Ioo 0 δ
    · simpa only [G,ite_eq_left hε] using hm ε hε
    · change AEStronglyMeasurable (if ε ∈ Ioo 0 δ then R ε else fun _ => 0) μ
      rw [ite_eq_right hε]
      exact aestronglyMeasurable_const
  have hAE : ∀ᵐ ω ∂μ, ω ∈ K := ae_restrict_mem hK.isClosed.measurableSet
  have hmZ : AEStronglyMeasurable Z μ := aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) hmG
    (hAE.mono fun ω hω => (hLimit ω hω).congr' (hNear.mono fun ε hε => by
      change R ε ω = (if ε ∈ Ioo 0 δ then R ε else fun _ => 0) ω
      rw [ite_eq_left hε]))
  have hρ : Integrable (fun _ : ℝ => 2*B) μ :=
    integrableOn_const hK.measure_lt_top.ne
  have hTendsto :
      Tendsto (fun ε : ℝ => ∫ ω, ‖R ε ω-Z ω‖ ∂μ) (𝓝[>] 0)
        (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (fun _ => 2*B) ?_ ?_ hρ ?_
    · exact hNear.mono fun ε hε => ((hm ε hε).sub hmZ).norm
    · refine hNear.mono fun ε hε => hAE.mono fun ω hω => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _),two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hMain ε hε ω hω) (hZB ω hω))
    · refine hAE.mono fun ω hω => ?_
      simpa only [sub_self,norm_zero] using ((hLimit ω hω).sub
        (tendsto_const_nhds (x := Z ω))).norm
  simpa only [integral_zero,μ,R,v] using hTendsto

end
end ExtremalKerr
