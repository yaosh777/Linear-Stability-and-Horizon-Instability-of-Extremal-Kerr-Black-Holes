import ExtremalKerr.KerrContourNeighborhood
import ExtremalKerr.KerrContourOverlap
import ExtremalKerr.KerrProjectedRegular
import ExtremalKerr.AngularContourDomain

/-! Gluing the local finite-cluster Green responses on the regular upper frequency domain. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Metric Set Radial.Entire
open scoped BigOperators Topology

local instance kerrClusterResponseRealSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance kerrClusterResponseScalarTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

variable {M : ℝ} {hM : 0 < M} {m : ℤ} {ζ ζ' c : ℂ} {r : ℝ}

def KerrClusterNeighborhood.response (N : KerrClusterNeighborhood hM m ζ c r)
    (ω : ℂ) (J : ℝ → AngularCoefficients) (y : ℝ) : AngularCoefficients :=
  ∑ ν ∈ N.centers, kerrContourSource hM m ν (N.radius ν) ω J y

private def KerrClusterNeighborhood.greenCircle (N : KerrClusterNeighborhood hM m ζ c r)
    {ω : ℂ} (hω : ω ∈ closedBall ζ N.width) (ν : {ν // ν ∈ N.centers}) : KerrGreenCircle hM m ω where
  center := ν
  radius := N.radius ν
  positive := N.radius_pos ν ν.property
  separated := N.separated ν ν.property
  unit := N.unit ω hω ν ν.property
  regular := N.regular ω hω ν ν.property

/-- Overlapping frequency disks with the same enclosing angular contour
give identical responses at every common positive imaginary frequency. -/
theorem KerrClusterNeighborhood.response_agree
    (N : KerrClusterNeighborhood hM m ζ c r) (N' : KerrClusterNeighborhood hM m ζ' c r)
    {ω : ℂ} (hω : ω ∈ closedBall ζ N.width) (hω' : ω ∈ closedBall ζ' N'.width)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun x => ‖(kerrAxisWeight M ω.im x:ℂ) • J x‖^2))
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) (y : ℝ) :
    N.response ω J y = N'.response ω J y := by
  classical
  let C := N.greenCircle hω
  let D := N'.greenCircle hω'
  have hPC : (∑ ν ∈ N.centers.attach, (C ν).projection) =
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) c r := by
    change (∑ ν ∈ N.centers.attach,
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) ν.val (N.radius ν.val)) = _
    rw [Finset.sum_attach N.centers (fun ν : ℂ =>
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) ν (N.radius ν))]
    exact N.projection_sum ω hω
  have hPD : (∑ ν ∈ N'.centers.attach, (D ν).projection) =
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) c r := by
    change (∑ ν ∈ N'.centers.attach,
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) ν.val (N'.radius ν.val)) = _
    rw [Finset.sum_attach N'.centers (fun ν : ℂ =>
      normalizedCircle (angularResolvent m (kerrModePotential M m ω)) ν (N'.radius ν))]
    exact N'.projection_sum ω hω'
  have hEq := kerrContourFamilies_agree N.centers.attach N'.centers.attach C D
    (fun ν _ μ _ hn => N.disjoint ν ν.property μ μ.property (fun he => hn (Subtype.ext he)))
    (fun ν _ μ _ hn => N'.disjoint ν ν.property μ μ.property (fun he => hn (Subtype.ext he)))
    (hPC.trans hPD.symm) (N.positiveImag ω hω) hJ hI hY y
  change (∑ ν ∈ N.centers.attach, kerrContourSource hM m ν.val (N.radius ν.val) ω J y) =
    (∑ ν ∈ N'.centers.attach, kerrContourSource hM m ν.val (N'.radius ν.val) ω J y) at hEq
  rw [Finset.sum_attach N.centers (fun ν : ℂ => kerrContourSource hM m ν (N.radius ν) ω J y),
    Finset.sum_attach N'.centers (fun ν : ℂ => kerrContourSource hM m ν (N'.radius ν) ω J y)] at hEq
  exact hEq

theorem KerrClusterNeighborhood.compactResponse_regular
    (N : KerrClusterNeighborhood hM m ζ c r) {d : ℝ} (hd : d ≤ N.width)
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (closedBall ζ d ×ˢ univ))
    (hJHol : ∀ x : ℝ, DifferentiableOn ℂ (J · x) (ball ζ d)) {a b : ℝ}
    (hSupport : ∀ ω ∈ closedBall ζ d, ∀ x ∉ Icc a b, J ω x = 0) (y : ℝ) :
    ContinuousOn (fun ω => N.response ω (J ω) y) (closedBall ζ d) ∧
    DifferentiableOn ℂ (fun ω => N.response ω (J ω) y) (ball ζ d) := by
  have hK : closedBall ζ d ⊆ closedBall ζ N.width := closedBall_subset_closedBall hd
  have hν (ν : ℂ) (hν : ν ∈ N.centers) :=
    kerrContourSource_regular hM m (N.radius_pos ν hν).le (isCompact_closedBall ζ d)
      isOpen_ball ball_subset_closedBall
      (fun ω hω => N.positiveImag ω (hK (ball_subset_closedBall hω)))
      (N.separated ν hν) (fun ω hω => N.unit ω (hK hω) ν hν)
      (fun p hp => N.regular p.1 (hK hp.1) ν hν p.2 (sphere_subset_closedBall hp.2))
      hJ hJHol hSupport y
  exact ⟨continuousOn_finsetSum N.centers (fun ν h => (hν ν h).1),
    DifferentiableOn.fun_sum (fun ν h => (hν ν h).2)⟩

/-- The finite cumulative Green response, defined on the positive imaginary
frequencies for which the enclosing angular contour has the requisite gap. -/
def kerrCumulativeResponse (hM : 0 < M) (m : ℤ) (n : ℕ)
    (ω : ℂ) (J : ℝ → AngularCoefficients) (y : ℝ) : AngularCoefficients :=
  if h : 0 < ω.im ∧ 8*‖kerrModePotential M m ω‖ < midpointMargin m n then
    (Classical.choice (kerrCumulativeContourNeighborhood_exists hM m h.1 n h.2)).response ω J y
  else 0

/-- The cumulative response agrees with any regular local family on the same
enclosing contour. The source can reach the horizon. -/
theorem kerrCumulativeResponse_eq_local (hM : 0 < M) (m : ℤ) (n : ℕ)
    (N : KerrClusterNeighborhood hM m ζ 0 (midpointRadius m n))
    {ω : ℂ} (hω : ω ∈ closedBall ζ N.width)
    (hSmall : 8*‖kerrModePotential M m ω‖ < midpointMargin m n)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun x => ‖(kerrAxisWeight M ω.im x:ℂ) • J x‖^2))
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) (y : ℝ) :
    kerrCumulativeResponse hM m n ω J y = N.response ω J y := by
  have hw : 0 < ω.im := N.positiveImag ω hω
  rw [kerrCumulativeResponse,dite_eq_left ⟨hw,hSmall⟩]
  let D := Classical.choice (kerrCumulativeContourNeighborhood_exists hM m hw n hSmall)
  exact D.response_agree N (mem_closedBall_self D.width_pos.le) hω hJ hI hY y

/-- Radial measurability on a fixed admissible positive-imaginary frequency.
This follows by cutting off the source towards the horizon and taking the
pointwise limit of continuous compact-source Green responses. -/
theorem kerrCumulativeResponse_aestronglyMeasurable_radius (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hSmall : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2))
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) :
    AEStronglyMeasurable (kerrCumulativeResponse hM m n ζ J) volume := by
  classical
  let N := Classical.choice (kerrCumulativeContourNeighborhood_exists hM m hζ n hSmall)
  have hN : ζ ∈ closedBall ζ N.width := mem_closedBall_self N.width_pos.le
  have he : kerrCumulativeResponse hM m n ζ J = N.response ζ J :=
    funext (fun y => kerrCumulativeResponse_eq_local hM m n N hN hSmall hJ hI hY y)
  rw [he]
  let Jₖ := fun (k : ℕ) x => (sourceHorizonCutoff k x:ℂ) • J x
  obtain ⟨hCut,_⟩ := weightedSource_horizonApproximation hJ hI hY
  have hC (k : ℕ) (ν : ℂ) (hν : ν ∈ N.centers) :
      Continuous (kerrContourSource hM m ν (N.radius ν) ζ (Jₖ k)) :=
    continuous_iff_continuousAt.2 fun y =>
      (kerrContourSource_equation hM m (N.radius_pos ν hν) hζ (N.regular ζ hN ν hν)
        (N.separated ν hν) (N.unit ζ hN ν hν) (hCut k).1 (hCut k).2 y).1.continuousAt
  have hm (k : ℕ) : AEStronglyMeasurable (N.response ζ (Jₖ k)) volume := by
    change AEStronglyMeasurable
      (fun y => ∑ ν ∈ N.centers, kerrContourSource hM m ν (N.radius ν) ζ (Jₖ k) y) volume
    exact (continuous_finsetSum N.centers (hC k)).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hm (Eventually.of_forall fun y => ?_)
  change Tendsto (fun k => ∑ ν ∈ N.centers,
    kerrContourSource hM m ν (N.radius ν) ζ (Jₖ k) y) atTop
      (𝓝 (∑ ν ∈ N.centers, kerrContourSource hM m ν (N.radius ν) ζ J y))
  exact tendsto_finsetSum N.centers (fun ν hν => (kerrContourSource_horizonLimit hM m y hζ
    (N.radius_pos ν hν) (fun w hw => N.regular ζ hN ν hν w (sphere_subset_closedBall hw))
    (N.separated ν hν) (N.unit ζ hN ν hν) hJ hI hY).2)

set_option maxHeartbeats 700000 in
/-- Patching the local families gives a holomorphic finite cumulative
response for a compact radial source. -/
theorem kerrCumulativeResponse_compact_hol (hM : 0 < M) (m : ℤ) (n : ℕ)
    {U : Set ℂ} (hU : IsOpen U)
    (hΩ : ∀ ω ∈ U, 0 < ω.im ∧ 8*‖kerrModePotential M m ω‖ < midpointMargin m n)
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (U ×ˢ univ))
    (hJHol : ∀ x : ℝ, DifferentiableOn ℂ (J · x) U) {a b : ℝ}
    (hSupport : ∀ ω ∈ U, ∀ x ∉ Icc a b, J ω x = 0) (y : ℝ) :
    DifferentiableOn ℂ (fun ω => kerrCumulativeResponse hM m n ω (J ω) y) U := by
  intro ζ hζ
  let N := Classical.choice (kerrCumulativeContourNeighborhood_exists hM m (hΩ ζ hζ).1 n (hΩ ζ hζ).2)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hζ)
  let ε := min N.width (d/2)
  have hε : 0 < ε := lt_min N.width_pos (half_pos hd)
  have hεw : ε ≤ N.width := min_le_left _ _
  have hK : closedBall ζ ε ⊆ U :=
    (closedBall_subset_ball ((min_le_right N.width (d/2)).trans_lt (half_lt_self hd))).trans hD
  have hLoc := N.compactResponse_regular hεw (hJ.mono (prod_mono_left hK))
    (fun x => (hJHol x).mono (ball_subset_closedBall.trans hK)) (fun ω hω => hSupport ω (hK hω)) y
  have hder : DifferentiableAt ℂ (fun ω => N.response ω (J ω) y) ζ :=
    (hLoc.2 ζ (mem_ball_self hε)).differentiableAt (ball_mem_nhds ζ hε)
  apply DifferentiableAt.differentiableWithinAt
  apply hder.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds ζ hε] with ω hω
  have hωK := ball_subset_closedBall hω
  have hωU := hK hωK
  let e := fun x : ℝ => (ω,x)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hE : MapsTo e univ (U ×ˢ univ) := fun _ hx => ⟨hωU,hx⟩
  have hJω : Continuous (J ω) := continuousOn_univ.mp (hJ.comp he.continuousOn hE)
  have hI : Integrable (fun x => ‖(kerrAxisWeight M ω.im x:ℂ) • J ω x‖^2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((Complex.continuous_ofReal.comp (continuous_kerrAxisWeight M ω.im)).smul hJω).norm.pow 2
    · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      intro x hx
      by_contra ht
      exact hx (by simp [hSupport ω hωU x ht])
  exact kerrCumulativeResponse_eq_local hM m n N (closedBall_subset_closedBall hεw hωK)
    (hΩ ω hωU).2 hJω hI (fun x hx => hSupport ω hωU x (fun hm => (not_lt_of_ge hm.2) hx)) y

end
end ExtremalKerr.AngularSpectral

namespace ExtremalKerr
noncomputable section
open Complex Filter Metric Set AngularSpectral Radial.Entire Chart
open scoped Topology BigOperators
attribute [local instance] positivePeriod

/-- Above a common imaginary frequency, every admissible finite angular
projection of the Cauchy transform equals its Green response. -/
theorem CauchyEstimates.highAxis_cumulativeResponse_eq
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (n : ℕ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n →
        ∀ y, cumulativeAngularContour m (kerrModePotential M m ζ) n
          (kerrLaplaceState M h.cont χ ζ m y) = kerrCumulativeResponse hM m n ζ L y := by
  filter_upwards [h.highLine_matchesGreen_horizon hM,eventually_gt_atTop (0:ℝ)] with s hs hs₀
  intro m n
  dsimp only
  let ζ : ℂ := (s:ℂ)*I
  let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
  let V := kerrModePotential M m ζ
  have hζ : 0 < ζ.im := by simpa [ζ,mul_im] using hs₀
  intro hn y
  let u := kerrLaplaceState M h.cont χ ζ m y
  let N := Classical.choice (kerrCumulativeContourNeighborhood_exists hM m hζ n hn)
  have hnζ : ζ ∈ closedBall ζ N.width := mem_closedBall_self N.width_pos.le
  change cumulativeAngularContour m V n u = kerrCumulativeResponse hM m n ζ L y
  rw [kerrCumulativeResponse,dite_eq_left ⟨hζ,hn⟩]
  change normalizedCircle (angularResolvent m V) 0 (midpointRadius m n) u = N.response ζ L y
  rw [← N.projection_sum ζ hnζ,sum_apply]
  apply Finset.sum_congr rfl
  intro ν hν
  exact hs m ν (N.radius ν) (N.radius_pos ν hν)
    (N.regular ζ hnζ ν hν) (N.separated ν hν) (N.unit ζ hnζ ν hν) y


private theorem CauchyEstimates.highLine_cumulativeResponse_eventually_eq
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (y : ℝ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
      (fun n => cumulativeAngularContour m (kerrModePotential M m ζ) n
        (kerrLaplaceState M h.cont χ ζ m y)) =ᶠ[atTop]
        (fun n => kerrCumulativeResponse hM m n ζ L y) := by
  filter_upwards [h.highAxis_cumulativeResponse_eq hM] with s hs
  intro m y
  let V := kerrModePotential M m ((s:ℂ)*I)
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSize : ∀ᶠ n in atTop, 8*‖V‖ < midpointMargin m n := by
    filter_upwards [hnat.eventually (eventually_gt_atTop (8*‖V‖))] with n hn
    unfold midpointMargin
    linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
  filter_upwards [hSize] with n hn
  exact hs m n hn y

/-- At high imaginary frequency the cumulative Green responses converge in
the full angular coefficient norm to the actual Laplace transformed field. -/
theorem CauchyEstimates.highLine_cumulativeResponse_tendsto
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (y : ℝ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
      Tendsto (fun n => kerrCumulativeResponse hM m n ζ L y) atTop
        (𝓝 (kerrLaplaceState M h.cont χ ζ m y)) := by
  filter_upwards [h.highLine_cumulativeResponse_eventually_eq hM] with s hs
  intro m y
  exact (cumulativeAngularContour_tendsto m _ _).congr' (hs m y)

set_option maxHeartbeats 500000 in
/-- The cumulative responses at high imaginary frequency converge to the
actual Laplace transform in the graph norm of the spherical operator. -/
theorem CauchyEstimates.highLine_cumulativeResponse_graph_tendsto
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (y : ℝ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
      let u := kerrLaplaceState M h.cont χ ζ m y
      let R := fun n => kerrCumulativeResponse hM m n ζ L y
      ∃ (hu : SphericalDomain m u) (a : ℕ → AngularCoefficients),
        (∀ᶠ n in atTop, ∃ hn : SphericalDomain m (R n), sphericalOperator m (R n) hn = a n) ∧
        Tendsto (fun n => (R n,a n)) atTop (𝓝 (u,sphericalOperator m u hu)) := by
  filter_upwards [h.highLine_cumulativeResponse_eventually_eq hM,h.highLineStrong hM] with s he hStrong
  intro m y
  obtain ⟨_,_,hDom,_,_⟩ := hStrong.2 m
  obtain ⟨a,ha,ht⟩ := cumulativeAngularContour_graph_tendsto m _ _ (hDom y)
  refine ⟨hDom y,a,?_,ht.congr' ?_⟩
  · filter_upwards [ha,he m y] with n hn heq
    exact heq ▸ hn
  · exact (he m y).mono (fun n hn => congrArg (fun x => (x,a n)) hn)

end
end ExtremalKerr
