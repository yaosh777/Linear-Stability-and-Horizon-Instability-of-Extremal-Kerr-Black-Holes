import ExtremalKerr.KerrClusterResponse
import ExtremalKerr.KerrFrequencyGreen
import ExtremalKerr.KerrFrequencySource

/-! Holomorphic finite cumulative responses for the actual switched source. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Metric Set AngularSpectral Radial.Entire Chart
open scoped BigOperators Topology
attribute [local instance] positivePeriod

set_option maxHeartbeats 550000 in
/-- The finite cumulative response to the actual switched source is
holomorphic locally wherever the enclosing angular contour has the gap
used in the cumulative truncation. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_hol
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {U : Set ℂ} (hU : IsOpen U)
    (hΩ : ∀ ω ∈ U, 0 < ω.im ∧ 8*‖kerrModePotential M m ω‖ < midpointMargin m n)
    (y : ℝ) :
    DifferentiableOn ℂ (fun ω => kerrCumulativeResponse hM m n ω
      (logarithmicFrequencySource M b (h.components.continuous 0) m ω) y) U := by
  intro ζ hζ
  let N := Classical.choice (kerrCumulativeContourNeighborhood_exists hM m (hΩ ζ hζ).1 n (hΩ ζ hζ).2)
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  have hLc : Continuous (fun p : ℂ × ℝ => L p.1 p.2) :=
    logarithmicFrequencySource_continuous M b (h.components.continuous 0) m
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hζ)
  let ε := min N.width (d/2)
  have hε : 0 < ε := lt_min N.width_pos (half_pos hd)
  have hεw : ε ≤ N.width := min_le_left _ _
  let K := closedBall ζ ε
  let V := ball ζ ε
  have hK : K ⊆ U :=
    (closedBall_subset_ball ((min_le_right N.width (d/2)).trans_lt (half_lt_self hd))).trans hD
  have hN : K ⊆ closedBall ζ N.width := closedBall_subset_closedBall hεw
  obtain ⟨Y,B,hB,hY,hWJ,hI⟩ := h.logarithmicFrequencySource_bounds hM m (isCompact_closedBall ζ ε)
  have hLocal (ν : ℂ) (hν : ν ∈ N.centers) :
      DifferentiableOn ℂ (fun ω => kerrContourSource hM m ν (N.radius ν) ω (L ω) y) V :=
    (kerrContourSource_horizon_regular hM m (N.radius_pos ν hν).le (isCompact_closedBall ζ ε)
      isOpen_ball ball_subset_closedBall (fun ω hω => N.positiveImag ω (hN (ball_subset_closedBall hω)))
      (N.separated ν hν) (fun ω hω => N.unit ω (hN hω) ν hν)
      (fun p hp => N.regular p.1 (hN hp.1) ν hν p.2 (sphere_subset_closedBall hp.2))
      hLc.continuousOn (fun x => (logarithmicFrequencySource_hol M b
        (h.components.continuous 0) m x).differentiableOn) hY hB hWJ y).2
  have hNHol : DifferentiableOn ℂ (fun ω => N.response ω (L ω) y) V :=
    DifferentiableOn.fun_sum (fun ν hν => hLocal ν hν)
  have hNAt : DifferentiableAt ℂ (fun ω => N.response ω (L ω) y) ζ :=
    (hNHol ζ (mem_ball_self hε)).differentiableAt (ball_mem_nhds _ hε)
  apply DifferentiableAt.differentiableWithinAt
  apply hNAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds ζ hε] with ω hω
  have hωK : ω ∈ K := ball_subset_closedBall hω
  let e := fun x : ℝ => (ω,x)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hLω : Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e) := hLc.comp he
  exact kerrCumulativeResponse_eq_local hM m n N (hN hωK) (hΩ ω (hK hωK)).2
    hLω (hI ω hωK) (hY ω hωK) y

/-- The same holomorphic source moment agrees with the verified high-line
Cauchy construction along sufficiently large positive imaginary frequencies. -/
theorem CauchyEstimates.highLine_frequencyResponse_tendsto
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (y : ℝ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m ζ
      Tendsto (fun n => kerrCumulativeResponse hM m n ζ L y) atTop
        (𝓝 (kerrLaplaceState M h.cont χ ζ m y)) := by
  simpa only [logarithmicFrequencySource_imaginaryAxis] using h.highLine_cumulativeResponse_tendsto hM

end
end ExtremalKerr
