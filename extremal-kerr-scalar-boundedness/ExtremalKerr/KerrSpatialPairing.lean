import ExtremalKerr.KerrFrequencyStripSource
import ExtremalKerr.KerrCauchyHighFrequency
import ExtremalKerr.RadialWeightedPairing

/-! Estimates for spatially tested Cauchy Green responses in upper frequency strips. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory Metric AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace BigOperators
attribute [local instance] positivePeriod

/-- The finite Green response in Boyer–Lindquist time paired against a
radial-angular spatial test function in logarithmic radius. -/
def kerrCumulativeSpatialPairing {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ)
    (J : ℂ → ℝ → AngularCoefficients) (ψ : ℝ → AngularCoefficients) (ζ : ℂ) : ℂ :=
  ∫ y, (Real.exp (-y/2):ℂ)*⟪ψ y,kerrCumulativeResponse hM m n ζ (J ζ) y⟫_ℂ

private theorem sqrt_mul_le {c A B : ℝ} (hc : 0 ≤ c) (h : c^2*A ≤ B) :
    c*Real.sqrt A ≤ Real.sqrt B := by
  have hh := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc] at hh

set_option maxHeartbeats 950000 in
/-- The spatially tested response, including its absolute integral, has
arbitrary polynomial decay in the real frequency and azimuthal number in
a bounded upper strip after multiplication by the bulk factor
`ζ.im*|ζ.re|`. The constant is independent of the admissible cutoff. -/
theorem CauchyEstimates.cumulativeSpatialPairing_strip_bound
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M) (hF : FrameSmooth M F)
    (H₀ : ℝ) (p q : ℕ) {ψ : ℝ → AngularCoefficients}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := fun m => logarithmicFrequencySource M 2 (h.components.continuous 0) m
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (n : ℕ) {ζ : ℂ}, 0 < ζ.im → ζ.im ≤ H₀ →
      ζ.re ≠ 0 → 2*|(m:ℝ)| ≤ M*|ζ.re| →
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n →
      let a := fun y => (Real.exp (-y/2):ℂ)*⟪ψ y,kerrCumulativeResponse hM m n ζ (L m ζ) y⟫_ℂ
      Integrable a ∧ ζ.im*|ζ.re| *(∫ y, ‖a y‖) ≤
        C/((1+|ζ.re|)^p*(1+|(m:ℝ)|)^q) := by
  obtain ⟨C,hC,hSource⟩ := h.logarithmicFrequencySource_strip_sq hF hM H₀ p q
  let ψ₀ := fun y : ℝ => (Real.exp (-y/2):ℂ) • ψ y
  have hψ₀ : Continuous ψ₀ := (by fun_prop : Continuous (fun y : ℝ => (Real.exp (-y/2):ℂ))).smul hψ
  have hψ₀c : HasCompactSupport ψ₀ := hψc.smul_left (f := fun y : ℝ => (Real.exp (-y/2):ℂ))
  have hLen : Continuous (kerrAxisLength M) := by
    unfold kerrAxisLength
    exact (Real.continuous_exp.add continuous_const).add
      (continuous_const.div Real.continuous_exp Real.exp_ne_zero)
  let t := fun y => (‖ψ₀ y‖/kerrAxisLength M y)^2
  have ht : Integrable t := by
    have hc : Continuous t :=
      (hψ₀.norm.div hLen (fun y => (kerrAxisLength_pos hM y).ne')).pow 2
    apply hc.integrable_of_hasCompactSupport
    apply hψ₀c.mono
    intro y hy hzero
    exact hy (by simp [t,hzero])
  let T := Real.sqrt (∫ y, t y)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  refine ⟨4*T*C,by positivity,?_⟩
  intro m n ζ hζ hζH hre hhigh hSmall
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m ζ
  let U := kerrCumulativeResponse hM m n ζ L
  let P := cumulativeAngularContour m (kerrModePotential M m ζ) n
  let f := fun y => (kerrAxisLength M y*‖U y‖)^2
  let d := (1+|ζ.re|)^p*(1+|(m:ℝ)|)^q
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨Y,_,_,hY,_,hI⟩ :=
    h.logarithmicFrequencySource_bounds hM m (isCompact_singleton (x := ζ))
  let e : ℝ → ℂ × ℝ := fun y => (ζ,y)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hLc : Continuous L := by
    change Continuous ((fun p : ℂ × ℝ => logarithmicFrequencySource M 2
      (h.components.continuous 0) m p.1 p.2) ∘ e)
    exact (logarithmicFrequencySource_continuous M 2 (h.components.continuous 0) m).comp he
  have hMeas : AEStronglyMeasurable U :=
    kerrCumulativeResponse_aestronglyMeasurable_radius hM m n hζ hSmall hLc
      (hI ζ (mem_singleton ζ)) (hY ζ (mem_singleton ζ))
  have hEstimate : Integrable f ∧
      (ζ.im*|ζ.re|/2)^2*(∫ y, f y) ≤ ∫ y, (‖P (L y)‖/kerrAxisLength M y)^2 :=
    h.cumulativeFrequencyResponse_highFrequency_sq hM m n hζ hre hhigh hSmall
  obtain ⟨hf,hBulk⟩ := hEstimate
  have hi (y : ℝ) : ⟪ψ₀ y,U y⟫_ℂ = (Real.exp (-y/2):ℂ)*⟪ψ y,U y⟫_ℂ := by
    change ⟪(Real.exp (-y/2):ℂ) • ψ y,U y⟫_ℂ = _
    rw [inner_smul_left,Complex.conj_ofReal]
  obtain ⟨hInt,hPair⟩ := Radial.weighted_inner_integral (u := U) (ψ := ψ₀)
    hLen (kerrAxisLength_pos hM) hMeas hψ₀.aestronglyMeasurable hf ht
  have hQ : ‖P‖ ≤ 2 := cumulativeAngularContour_norm_le m _ n hSmall
  obtain ⟨hg,hgB⟩ := hSource m ζ hζ.le hζH
  let g := fun y => (‖L y‖/kerrAxisLength M y)^2
  let j := fun y => (‖P (L y)‖/kerrAxisLength M y)^2
  have hJc : Continuous j :=
    ((P.continuous.comp hLc).norm.div hLen (fun y => (kerrAxisLength_pos hM y).ne')).pow 2
  have hj (y : ℝ) : j y ≤ 4*g y := by
    have hp : ‖P (L y)‖ ≤ 2*‖L y‖ := P.le_of_opNorm_le hQ _
    have hl := (kerrAxisLength_pos hM y).le
    have hh := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hl) (div_le_div_of_nonneg_right hp hl) 2
    exact hh.trans_eq (by dsimp only [g]; rw [mul_div_assoc,mul_pow]; norm_num)
  have hJ : Integrable j := (hg.const_mul 4).mono' hJc.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hj y)
  have hSqrt : Real.sqrt (∫ y, j y) ≤ 2*(C/d) := by
    have hh := Real.sqrt_le_sqrt (integral_mono hJ (hg.const_mul 4) hj)
    rw [integral_const_mul,Real.sqrt_mul (by norm_num),show Real.sqrt (4:ℝ) = 2 by norm_num] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hgB (by norm_num))
  let w := ζ.im*|ζ.re|
  have hw : 0 ≤ w := mul_nonneg hζ.le (abs_nonneg _)
  have hU : (w/2)*Real.sqrt (∫ y, f y) ≤ 2*(C/d) :=
    (sqrt_mul_le (div_nonneg hw (by norm_num)) hBulk).trans hSqrt
  simp only [hi] at hInt hPair
  refine ⟨hInt,?_⟩
  change w*(∫ y, ‖(Real.exp (-y/2):ℂ)*⟪ψ y,U y⟫_ℂ‖) ≤ (4*T*C)/d
  calc
    _ ≤ w*(T*Real.sqrt (∫ y, f y)) := mul_le_mul_of_nonneg_left hPair hw
    _ = (2*T)*((w/2)*Real.sqrt (∫ y, f y)) := by ring
    _ ≤ (2*T)*(2*(C/d)) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by simp only [div_eq_mul_inv]; ring

set_option maxHeartbeats 950000 in
/-- Testing against a compact radial-angular profile preserves holomorphy
on the positive-imaginary frequency domain of an admissible cutoff. -/
theorem CauchyEstimates.cumulativeSpatialPairing_hol
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hAd : ∀ ζ ∈ Ω, 0 < ζ.im ∧ 8*‖kerrModePotential M m ζ‖ < midpointMargin m n)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    DifferentiableOn ℂ
      (kerrCumulativeSpatialPairing hM m n (logarithmicFrequencySource M b (h.components.continuous 0) m) ψ)
      Ω := by
  classical
  intro ζ hζ
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  obtain ⟨a₀,ha₀⟩ := ((HasCompactSupport.isCompact hψc).bddBelow : BddBelow (tsupport ψ))
  let N := Classical.choice (kerrCumulativeContourNeighborhood_exists hM m (hAd ζ hζ).1 n (hAd ζ hζ).2)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hζ)
  let ε := min N.width (d/2)
  have hε : 0 < ε := lt_min N.width_pos (half_pos hd)
  let K := closedBall ζ ε
  let U := ball ζ ε
  have hK : K ⊆ Ω :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hd))).trans hD
  have hN : K ⊆ closedBall ζ N.width := closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨Y,B,hB,hY,hWJ,hI⟩ := h.logarithmicFrequencySource_bounds hM m (isCompact_closedBall ζ ε)
  have hLc : Continuous (fun p : ℂ × ℝ => L p.1 p.2) :=
    logarithmicFrequencySource_continuous M b (h.components.continuous 0) m
  have hLc' (ω : ℂ) : Continuous (L ω) := by
    let e : ℝ → ℂ × ℝ := fun y => (ω,y)
    have he : Continuous e := continuous_const.prodMk continuous_id
    change Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e)
    exact hLc.comp he
  have hLocal (ν : ℂ) (hν : ν ∈ N.centers) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ K, ∀ y ≥ a₀,
        ‖kerrContourSource hM m ν (N.radius ν) ω (L ω) y‖ ≤ C*Real.exp (-y/2) := by
    obtain ⟨C,hC,hBd⟩ := kerrContourSource_exterior_graph_bound hM m a₀
      (N.radius_pos ν hν).le (isCompact_closedBall ζ ε)
      (N.separated ν hν) (fun ω hw => N.unit ω (hN hw) ν hν)
      (fun p hp => N.regular p.1 (hN hp.1) ν hν p.2 (sphere_subset_closedBall hp.2))
      hLc.continuousOn hY hB hWJ
    exact ⟨C,hC,fun ω hω y hy => by
      obtain ⟨_,h⟩ := hBd ω hω y hy
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans h⟩
  let C := fun ν => if hν : ν ∈ N.centers then (hLocal ν hν).choose else 0
  let A := ∑ ν ∈ N.centers, C ν
  have hC (ν : ℂ) (hν : ν ∈ N.centers) : 0 ≤ C ν := by
    rw [show C ν = (hLocal ν hν).choose from dite_eq_left hν]
    exact (hLocal ν hν).choose_spec.1
  have hA : 0 ≤ A := Finset.sum_nonneg hC
  have hBd (ω : ℂ) (hω : ω ∈ K) (y : ℝ) (hy : a₀ ≤ y) :
      ‖kerrCumulativeResponse hM m n ω (L ω) y‖ ≤ A*Real.exp (-y/2) := by
    rw [kerrCumulativeResponse_eq_local hM m n N (hN hω) (hAd ω (hK hω)).2
      (hLc' ω) (hI ω hω) (hY ω hω) y]
    unfold KerrClusterNeighborhood.response
    apply (norm_sum_le _ _).trans
    rw [show A*Real.exp (-y/2) = ∑ ν ∈ N.centers, C ν*Real.exp (-y/2) from
      Finset.sum_mul N.centers C _]
    apply Finset.sum_le_sum
    intro ν hν
    rw [show C ν = (hLocal ν hν).choose from dite_eq_left hν]
    exact (hLocal ν hν).choose_spec.2 ω hω y hy
  let V := fun (ω : ℂ) (y : ℝ) => if ω ∈ K then (Real.exp (-y/2):ℂ)*
      ⟪ψ y,kerrCumulativeResponse hM m n ω (L ω) y⟫_ℂ else 0
  let ρ := fun y : ℝ => A*Real.exp (-y)*‖ψ y‖
  have hρ : Integrable ρ :=
    (((Real.continuous_exp.comp continuous_neg).const_mul A).mul hψ.norm).integrable_of_hasCompactSupport
      ((hasCompactSupport_norm_iff.mpr hψc).mul_left)
  have hm (ω : ℂ) : AEStronglyMeasurable (V ω) volume := by
    by_cases hω : ω ∈ K
    · have hU := kerrCumulativeResponse_aestronglyMeasurable_radius hM m n
        (hAd ω (hK hω)).1 (hAd ω (hK hω)).2 (hLc' ω) (hI ω hω) (hY ω hω)
      have hU' : AEStronglyMeasurable (fun y => ⟪ψ y,kerrCumulativeResponse hM m n ω (L ω) y⟫_ℂ) volume :=
        hψ.aestronglyMeasurable.inner hU
      have he : AEStronglyMeasurable (fun y : ℝ => (Real.exp (-y/2):ℂ)) volume :=
        (by fun_prop : Continuous (fun y : ℝ => (Real.exp (-y/2):ℂ))).aestronglyMeasurable
      change AEStronglyMeasurable (fun y => if ω ∈ K then (Real.exp (-y/2):ℂ)*
        ⟪ψ y,kerrCumulativeResponse hM m n ω (L ω) y⟫_ℂ else 0) volume
      simp only [ite_eq_left hω]
      exact he.mul hU'
    · simp only [V,ite_eq_right hω]
      exact aestronglyMeasurable_const
  have hP (y : ℝ) : DifferentiableOn ℂ (V · y) U ∧ ∀ ω ∈ U, ‖V ω y‖ ≤ ρ y := by
    constructor
    · have hf := h.cumulativeFrequencyResponse_hol hM m n (U := U) isOpen_ball
        (fun ω hω => hAd ω (hK (ball_subset_closedBall hω))) y
      have hTest := ((innerSL ℂ (ψ y)).differentiable.comp_differentiableOn hf).const_mul
        (Real.exp (-y/2):ℂ)
      apply hTest.congr
      intro ω hω
      exact ite_eq_left (ball_subset_closedBall hω)
    · intro ω hω
      have hωK : ω ∈ K := ball_subset_closedBall hω
      rw [show V ω y = _ from ite_eq_left hωK]
      by_cases hy : y ∈ Function.support ψ
      · have hya := ha₀ (subset_tsupport _ hy)
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
        calc
          _ ≤ Real.exp (-y/2)*(‖ψ y‖*‖kerrCumulativeResponse hM m n ω (L ω) y‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Real.exp_pos _).le
          _ ≤ Real.exp (-y/2)*(‖ψ y‖*(A*Real.exp (-y/2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBd ω hωK y hya) (norm_nonneg _))
              (Real.exp_pos _).le
          _ = ρ y := by
            dsimp [ρ]
            rw [show Real.exp (-y) = Real.exp (-y/2)*Real.exp (-y/2) by
              rw [← Real.exp_add,show -y/2 + -y/2 = -y by ring]]
            ring
      · have h0 : ψ y = 0 := by simpa using hy
        simp [h0,ρ]
  have hh := Radial.Endpoint.differentiable_integral (U := U) (F := V) (B := ρ)
    isOpen_ball hm hρ (Eventually.of_forall hP)
  have hD' : DifferentiableOn ℂ (kerrCumulativeSpatialPairing hM m n L ψ) U := by
    apply hh.congr
    intro ω hω
    have hωK : ω ∈ K := ball_subset_closedBall hω
    simp only [kerrCumulativeSpatialPairing,V,ite_eq_left hωK]
  exact ((hD' ζ (mem_ball_self hε)).differentiableAt (ball_mem_nhds ζ hε)).differentiableWithinAt

end
end ExtremalKerr
