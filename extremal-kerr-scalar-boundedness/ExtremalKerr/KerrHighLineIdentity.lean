import ExtremalKerr.KerrSpatialPairing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Matching the actual Cauchy transform on high horizontal lines. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Metric Set AngularSpectral Radial.Entire Chart
open scoped BigOperators Topology InnerProductSpace
attribute [local instance] positivePeriod

private theorem CauchyEstimates.laplaceState_hol
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (m : ℤ) (y : ℝ) :
    DifferentiableOn ℂ (fun ζ => kerrLaplaceState M h.cont χ ζ m y)
      {ζ : ℂ | γ+v+1 < ζ.im} := by
  let U := {ζ : ℂ | γ+v+1 < ζ.im}
  let r := M+Real.exp y
  let P := fun ζ t => laplacePolarIntegrand h.cont χ ζ m r t
  have hr : M < r := lt_add_of_pos_right _ (Real.exp_pos _)
  obtain ⟨B,_,hB⟩ := h.slices.laplacePolar_dominated h.energy h.cont h.switch
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hMeas (ζ : ℂ) : AEStronglyMeasurable (P ζ) volume := by
    have he : Continuous (fun t : ℝ => (r,t)) := continuous_const.prodMk continuous_id
    exact ((laplacePolarIntegrand_continuous h.cont h.switch.cont ζ m).comp he).aestronglyMeasurable
  have hDom (t : ℝ) : DifferentiableOn ℂ (P · t) U ∧ ∀ ζ ∈ U, ‖P ζ t‖ ≤ radialWeight B r t := by
    refine ⟨?_,fun ζ hζ => hB ζ (le_of_lt hζ) m r hr t⟩
    have hExp : Differentiable ℂ (fun ζ => Complex.exp (I*ζ*(t:ℂ))) := by fun_prop
    exact (hExp.smul_const (χ t • azimuthPolar h.cont m (t,r))).differentiableOn
  have hInt := Radial.Endpoint.differentiable_integral (U := U) (F := P) (B := radialWeight B r)
    hU hMeas (radialWeight_int B r) (Eventually.of_forall hDom)
  have hA : DifferentiableOn ℂ (fun ζ => laplaceAngularCoefficients h.cont χ ζ m r) U :=
    (polarCoefficients m).differentiable.comp_differentiableOn hInt
  have hPhase : Differentiable ℂ (fun ζ => kerrRadialFactor M (m:ℝ) ζ y) := by
    unfold kerrRadialFactor Radial.kappa
    fun_prop
  exact hPhase.differentiableOn.smul hA

/-- The enclosing angular projection is holomorphic where its spectral gap holds. -/
theorem cumulativeAngularContour_frequency_hol (M : ℝ) (m : ℤ) (n : ℕ)
    {U : Set ℂ} (hU : IsOpen U)
    (hGap : ∀ ζ ∈ U, 8*‖kerrModePotential M m ζ‖ < midpointMargin m n) :
    DifferentiableOn ℂ (fun ζ => cumulativeAngularContour m (kerrModePotential M m ζ) n) U := by
  let V := kerrModePotential M m
  let r := midpointRadius m n
  let s := midpointMargin m n
  have hr : 0 ≤ r := (midpointRadius_pos m n).le
  have hs : 0 < s := midpointMargin_pos m n
  have hSep (ν : ℂ) (hν : ν ∈ sphere 0 r) : uniformlySeparated m ν :=
    ⟨s,hs,midpoint_sphere_gap m n hν⟩
  have hUnit (ζ : ℂ) (hζ : ζ ∈ U) (ν : ℂ) (hν : ν ∈ sphere 0 r) :
      IsUnit (neumannFactor m (V ζ) ν) := by
    apply neumannFactor_unit
    apply (norm_mul_le _ _).trans_lt
    apply (mul_le_mul_of_nonneg_left (freeResolvent_bound hs (midpoint_sphere_gap m n hν))
      (norm_nonneg (V ζ))).trans_lt
    rw [← div_eq_mul_inv,div_lt_iff₀ hs,one_mul]
    have h := hGap ζ hζ
    change 8*‖V ζ‖ < s at h
    linarith [norm_nonneg (V ζ)]
  have hV : Differentiable ℂ V := kerrAngularPerturbation_hol M _
  have h := angularContourResponse_hol hU m V (F := fun _ _ => (1:ℂ)) (c := 0)
    hr hV.differentiableOn hSep hUnit continuousOn_const (fun _ _ => differentiableOn_const _)
  apply h.congr
  intro ζ _
  change normalizedCircle (angularResolvent m (V ζ)) 0 r =
    normalizedCircle (fun ν => (1:ℂ) • angularResolvent m (V ζ) ν) 0 r
  simp only [one_smul]

private theorem CauchyEstimates.highAxis_projected_eq
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (n : ℕ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m ζ
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n →
        ∀ y, cumulativeAngularContour m (kerrModePotential M m ζ) n
          (kerrLaplaceState M h.cont χ ζ m y) = kerrCumulativeResponse hM m n ζ L y := by
  simpa only [logarithmicFrequencySource_imaginaryAxis] using h.highAxis_cumulativeResponse_eq hM

set_option maxHeartbeats 850000 in
/-- Once the Cauchy transform is holomorphic on a positive-height
half-plane, the high-axis identity propagates throughout that
half-plane. The angular cutoff is uniform on bounded frequency sets. -/
theorem CauchyEstimates.projectedResponse_eq_of_laplaceState_hol
    {M R₀ v γ b σ : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (hσ : 0 ≤ σ)
    (hHol : ∀ m y, DifferentiableOn ℂ (fun ζ => kerrLaplaceState M h.cont χ ζ m y)
      {ζ : ℂ | σ < ζ.im}) :
    ∀ (D : ℝ) (m : ℤ), ∀ᶠ n in atTop,
      ∀ ζ : ℂ, σ < ζ.im → ‖ζ‖ < D → ∀ y,
        cumulativeAngularContour m (kerrModePotential M m ζ) n (kerrLaplaceState M h.cont χ ζ m y) =
          kerrCumulativeResponse hM m n ζ
            (logarithmicFrequencySource M b (h.components.continuous 0) m ζ) y := by
  obtain ⟨s,hAxis⟩ := eventually_atTop.mp (h.highAxis_projected_eq hM)
  intro D m
  let a := max s σ+1
  let R := max D (a+1)
  have haσ : σ < a := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  have has : s ≤ a := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have haR : a < R := (lt_add_one a).trans_le (le_max_right _ _)
  let U := ball (0:ℂ) R ∩ {ω : ℂ | σ < ω.im}
  let A : ℝ → ℂ := fun x => (x:ℂ)*I
  have hIm (x : ℝ) : (A x).im = x := by simp [A,mul_im]
  have hNorm (x : ℝ) : ‖A x‖ = |x| := by simp [A,Complex.norm_real,Real.norm_eq_abs]
  have hAc : Continuous A := continuous_ofReal.mul continuous_const
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hConv : Convex ℝ U := (convex_ball (0:ℂ) R).inter
    ((convex_Ioi σ).linear_preimage imCLM.toLinearMap)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hNat.eventually (eventually_gt_atTop (8*(M^2*R^2)))] with n hn ζ hζ hD y
  have hζR : ‖ζ‖ < R := hD.trans_le (le_max_left _ _)
  have hζU : ζ ∈ U := ⟨by simpa only [mem_ball,dist_zero_right] using hζR,hζ⟩
  have hGap (ω : ℂ) (hω : ω ∈ U) : 8*‖kerrModePotential M m ω‖ < midpointMargin m n := by
    have hωR : ‖ω‖ < R := by simpa only [mem_ball,dist_zero_right] using hω.1
    have hV := kerrAngularPerturbation_bound M (coefficientCosineSquared_norm_le m) ω
    have h₁ : ‖kerrModePotential M m ω‖ ≤ M^2*R^2 :=
      hV.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hωR.le 2) (sq_nonneg _))
    have h₂ : (n:ℝ) ≤ midpointMargin m n := by
      unfold midpointMargin
      linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
    exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans_lt (hn.trans_le h₂)
  let f := fun ω => cumulativeAngularContour m (kerrModePotential M m ω) n
    (kerrLaplaceState M h.cont χ ω m y)
  let g := fun ω => kerrCumulativeResponse hM m n ω
    (logarithmicFrequencySource M b (h.components.continuous 0) m ω) y
  have hf : DifferentiableOn ℂ f U :=
    (cumulativeAngularContour_frequency_hol M m n hU hGap).clm_apply
      ((hHol m y).mono (fun _ hω => hω.2))
  have hg : DifferentiableOn ℂ g U := h.cumulativeFrequencyResponse_hol hM m n hU
    (fun ω hω => ⟨hσ.trans_lt hω.2,hGap ω hω⟩) y
  have hA : A a ∈ U := by
    refine ⟨?_,by change σ < (A a).im; rwa [hIm]⟩
    rw [mem_ball,dist_zero_right,hNorm,abs_of_nonneg (hσ.trans haσ.le)]
    exact haR
  have hMap : Tendsto A (𝓝[>] a) (𝓝[≠] (A a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hAc.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a)] with x hx
    change A x ≠ A a
    intro e
    have he := congrArg Complex.im e
    rw [hIm,hIm] at he
    exact (ne_of_gt hx) he
  have hLocal : ∀ᶠ x in 𝓝[>] a, f (A x) = g (A x) := by
    have hE : ∀ᶠ x in 𝓝[>] a, A x ∈ U :=
      hAc.continuousAt.continuousWithinAt.eventually (hU.mem_nhds hA)
    filter_upwards [hE,self_mem_nhdsWithin (a := a) (s := Ioi a)] with x hx hxa
    exact hAxis x (has.trans (le_of_lt hxa)) m n (hGap (A x) hx) y
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU) hConv.isPreconnected hA (hMap.frequently hLocal.frequently) hζU

/-- Above the time-domain growth rate the projected Cauchy transform
equals the finite Green response for sufficiently large angular cutoffs. -/
theorem CauchyEstimates.highLine_projectedResponse_eq
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ (D : ℝ) (m : ℤ), ∀ᶠ n in atTop,
      ∀ ζ : ℂ, σ < ζ.im → ‖ζ‖ < D → ∀ y,
        cumulativeAngularContour m (kerrModePotential M m ζ) n (kerrLaplaceState M h.cont χ ζ m y) =
          kerrCumulativeResponse hM m n ζ
            (logarithmicFrequencySource M b (h.components.continuous 0) m ζ) y := by
  let σ := max 0 (γ+v+1)
  have hσ : 0 ≤ σ := le_max_left _ _
  exact ⟨σ,hσ,h.projectedResponse_eq_of_laplaceState_hol hM hσ
    (fun m y => (h.laplaceState_hol m y).mono
      (fun ζ hζ => (le_max_right (0 : ℝ) (γ+v+1)).trans_lt hζ))⟩


set_option maxHeartbeats 800000 in
/-- At each frequency above the growth rate, the spatial pairings converge
to the pairing of the actual high-line Cauchy transform. -/
theorem CauchyEstimates.highLine_spatialPairing_tendsto
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ (m : ℤ) (ζ : ℂ), σ < ζ.im →
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m
      Tendsto (fun n => kerrCumulativeSpatialPairing hM m n L ψ ζ) atTop
        (𝓝 (∫ y, (Real.exp (-y/2):ℂ)*⟪ψ y,kerrLaplaceState M h.cont χ ζ m y⟫_ℂ)) := by
  obtain ⟨s,hs,hLine⟩ := h.highLine_projectedResponse_eq hM
  let σ := max s (γ+v+1)
  refine ⟨σ,hs.trans (le_max_left _ _),fun m ζ hζ => ?_⟩
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let V := kerrModePotential M m ζ
  let u := kerrLaplaceState M h.cont χ ζ m
  let P := cumulativeAngularContour m V
  let w := fun y : ℝ => Real.exp (-y/2)
  let f := fun n y => (w y:ℂ)*⟪ψ y,P n (u y)⟫_ℂ
  let g := fun y => (w y:ℂ)*⟪ψ y,u y⟫_ℂ
  let B := fun y => 2*w y*‖ψ y‖*‖u y‖
  have hU : Continuous u :=
    (laplaceAngular_weighted hM h.slices h.energy h.cont h.switch ζ
      ((le_max_right _ _).trans hζ.le) m).2.1
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hB : Integrable B := by
    have hb : Continuous B := ((hw.const_mul 2).mul hψ.norm).mul hU.norm
    apply hb.integrable_of_hasCompactSupport
    apply hψc.mono
    intro y hy h0
    exact hy (by simp [B,h0])
  have hm (n : ℕ) : AEStronglyMeasurable (f n) volume :=
    (continuous_ofReal.comp hw).aestronglyMeasurable.mul
      (hψ.inner ((P n).continuous.comp hU)).aestronglyMeasurable
  have hGap : ∀ᶠ n in atTop, 8*‖V‖ < midpointMargin m n := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hn.eventually_gt_atTop (8*‖V‖)] with n hn
    unfold midpointMargin
    linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
  have hBound : ∀ᶠ n in atTop, ∀ᵐ y ∂volume, ‖f n y‖ ≤ B y := by
    filter_upwards [hGap] with n hn
    refine Eventually.of_forall fun y => ?_
    have hP := (P n).le_of_opNorm_le (cumulativeAngularContour_norm_le m V n hn) (u y)
    have hwy : 0 ≤ w y := (Real.exp_pos _).le
    change ‖(w y:ℂ)*⟪ψ y,P n (u y)⟫_ℂ‖ ≤ B y
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hwy]
    calc
      _ ≤ w y*(‖ψ y‖*‖P n (u y)‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hwy
      _ ≤ w y*(‖ψ y‖*(2*‖u y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) hwy
      _ = B y := by dsimp only [B]; ring
  have ht (y : ℝ) : Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
    have hP : Tendsto (fun n => P n (u y)) atTop (𝓝 (u y)) :=
      cumulativeAngularContour_tendsto m V (u y)
    have hInner : Tendsto (fun n => ⟪ψ y,P n (u y)⟫_ℂ) atTop (𝓝 ⟪ψ y,u y⟫_ℂ) :=
      ((innerSL ℂ (ψ y)).continuous.tendsto (u y)).comp hP
    exact hInner.const_mul (w y:ℂ)
  have hInt : Tendsto (fun n => ∫ y, f n y) atTop (𝓝 (∫ y, g y)) :=
    tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hm) hBound hB
      (Eventually.of_forall ht)
  apply hInt.congr'
  filter_upwards [hLine (‖ζ‖+1) m] with n hn
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (w y:ℂ)*⟪ψ y,P n (u y)⟫_ℂ = (w y:ℂ)*⟪ψ y,kerrCumulativeResponse hM m n ζ (L ζ) y⟫_ℂ
    rw [hn ζ ((le_max_left _ _).trans_lt hζ) (lt_add_of_pos_right _ zero_lt_one) y]

end
end ExtremalKerr

