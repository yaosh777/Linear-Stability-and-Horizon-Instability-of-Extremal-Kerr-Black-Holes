import ExtremalKerr.AngularPointwise
import ExtremalKerr.KerrCumulativeBoundary
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The ordinary real boundary of the reconstructed polar profiles. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Metric Set AngularSpectral Radial.Entire Chart
open scoped Topology
attribute [local instance] positivePeriod

/-- The spherical angular series in the supremum norm on the closed polar interval. -/
def sphericalPolarSeries (m : ℤ) (u : AngularCoefficients) : C(PolarInterval,ℂ) :=
  ∑' j, u j • polarModeContinuous m j

private theorem sphericalPolarSeries_graph (m : ℤ) (u : AngularCoefficients)
    (hu : SphericalDomain m u) :
    sphericalPolarSeries m u = polarGraphObservation m (u+sphericalOperator m u hu) :=
  (polarGraphObservation_hasSum m u hu).tsum_eq

set_option maxHeartbeats 550000 in
/-- The ordinary real trace of a finite Green response is continuous in the
polar supremum norm, including at both poles. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_polar_extension
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ d : ℝ, 0 < d ∧ ∃ P : ℂ → C(PolarInterval,ℂ),
      ContinuousOn P (closedUpperFrequencyDisk (ω:ℂ) d) ∧
      EqOn (fun ζ => sphericalPolarSeries m (kerrCumulativeResponse hM m n ζ (L ζ) y)) P
        (ball (ω:ℂ) d ∩ {ζ : ℂ | 0 < ζ.im}) ∧
      P (ω:ℂ) = sphericalPolarSeries m
        (kerrRealCumulativeResponse hM m n ω hω hκ hSmall (L (ω:ℂ)) y) := by
  obtain ⟨d,hd,W,A,hW,hA,hDomain,hEq,hValue⟩ :=
    h.cumulativeFrequencyResponse_real_graph_extension hM m n hω hκ hSmall y
  let P := fun ζ => polarGraphObservation m (W ζ+A ζ)
  have hP (ζ : ℂ) (hζ : ζ ∈ closedUpperFrequencyDisk (ω:ℂ) d) :
      sphericalPolarSeries m (W ζ) = P ζ := by
    obtain ⟨hDom,hOp⟩ := hDomain ζ hζ
    exact (sphericalPolarSeries_graph m (W ζ) hDom).trans
      (congrArg (fun a => polarGraphObservation m (W ζ+a)) hOp)
  refine ⟨d,hd,P,(polarGraphObservation m).continuous.comp_continuousOn (hW.add hA),?_,?_⟩
  · intro ζ hζ
    have hζK : ζ ∈ closedUpperFrequencyDisk (ω:ℂ) d :=
      ⟨ball_subset_closedBall hζ.1,show 0 ≤ ζ.im from le_of_lt hζ.2⟩
    exact (congrArg (sphericalPolarSeries m) (hEq hζ)).trans (hP ζ hζK)
  · have hωK : (ω:ℂ) ∈ closedUpperFrequencyDisk (ω:ℂ) d :=
      ⟨mem_closedBall_self hd.le,by simp⟩
    exact (hP (ω:ℂ) hωK).symm.trans (congrArg (sphericalPolarSeries m) hValue)

private def frequencyShift (p : ℝ × ℝ) : ℂ := (p.1:ℂ)+I*(p.2:ℂ)

private theorem frequencyShift_continuous : Continuous frequencyShift := by
  unfold frequencyShift
  fun_prop

private theorem frequencyShift_zero (x : ℝ) : frequencyShift (x,0) = (x:ℂ) := by
  simp [frequencyShift]

private theorem frequencyShift_im (p : ℝ × ℝ) : (frequencyShift p).im = p.2 := by
  simp [frequencyShift,add_im,mul_im]

private theorem vertical_trace_of_disk {X : Type*} [TopologicalSpace X]
    {R P : ℂ → X} {x ω : ℝ} {d : ℝ}
    (hx : (x:ℂ) ∈ ball (ω:ℂ) d) (hC : ContinuousOn P (closedUpperFrequencyDisk (ω:ℂ) d))
    (hEq : EqOn R P (ball (ω:ℂ) d ∩ {ζ : ℂ | 0 < ζ.im})) :
    Tendsto (fun ε : ℝ => R (frequencyShift (x,ε))) (𝓝[>] 0) (𝓝 (P (x:ℂ))) := by
  let e := fun ε : ℝ => frequencyShift (x,ε)
  have he : Continuous e := frequencyShift_continuous.comp (continuous_const.prodMk continuous_id)
  have ht : Tendsto e (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    simpa only [e,frequencyShift_zero] using
      (he.continuousAt.continuousWithinAt : ContinuousWithinAt e (Ioi (0:ℝ)) 0).tendsto
  have hv : ∀ᶠ ε : ℝ in 𝓝[>] 0, e ε ∈ ball (ω:ℂ) d ∩ {ζ : ℂ | 0 < ζ.im} := by
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds hx),self_mem_nhdsWithin] with ε hb hi
    have hi' : 0 < (frequencyShift (x,ε)).im := by rwa [frequencyShift_im]
    exact ⟨hb,hi'⟩
  have hWithin : Tendsto e (𝓝[>] 0) (𝓝[closedUpperFrequencyDisk (ω:ℂ) d] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hv.mono fun ε hε => by
      have hi : 0 < (e ε).im := hε.2
      exact ⟨ball_subset_closedBall hε.1,show 0 ≤ (e ε).im from hi.le⟩⟩
  have h0 : (x:ℂ) ∈ closedUpperFrequencyDisk (ω:ℂ) d := ⟨ball_subset_closedBall hx,by simp⟩
  exact ((hC _ h0).tendsto.comp hWithin).congr' (hv.mono fun _ hε => (hEq hε).symm)

/-- Vertical convergence to the reconstructed ordinary real response. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_polar_tendsto
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    Tendsto (fun ε : ℝ => sphericalPolarSeries m
      (kerrCumulativeResponse hM m n ((ω:ℂ)+I*(ε:ℂ)) (L ((ω:ℂ)+I*(ε:ℂ))) y))
      (𝓝[>] 0) (𝓝 (sphericalPolarSeries m
        (kerrRealCumulativeResponse hM m n ω hω hκ hSmall (L (ω:ℂ)) y))) := by
  obtain ⟨d,hd,P,hC,hEq,hValue⟩ :=
    h.cumulativeFrequencyResponse_real_polar_extension hM m n hω hκ hSmall y
  simpa only [frequencyShift,hValue] using vertical_trace_of_disk (mem_ball_self hd) hC hEq

/-- A finite real polar profile, extended by zero where its contour is
inadmissible or the radial frequency is critical. -/
def kerrRealPolarCutoffProfile {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ)
    (L : ℂ → ℝ → AngularCoefficients) (y ω : ℝ) : C(PolarInterval,ℂ) := by
  classical
  exact if h : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
      8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n then
    sphericalPolarSeries m (kerrRealCumulativeResponse hM m n ω h.1 h.2.1 h.2.2 (L (ω:ℂ)) y)
  else 0

/-- The finite Green profiles are measurable on the entire real axis. -/
theorem CauchyEstimates.realPolarCutoffProfile_measurable
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ) (y : ℝ) :
    Measurable
      (kerrRealPolarCutoffProfile hM m n (logarithmicFrequencySource M b (h.components.continuous 0) m) y) := by
  classical
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let W := kerrRealPolarCutoffProfile hM m n L y
  let S : Set ℝ := {ω | ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
      8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n}
  have hK : Continuous (realKappa M (m:ℝ)) := by unfold realKappa; fun_prop
  have hV : Differentiable ℂ (kerrModePotential M m) :=
    kerrAngularPerturbation_hol M _
  have hSize : Continuous (fun ω : ℝ => 8*‖kerrModePotential M m (ω:ℂ)‖) :=
    (hV.continuous.comp Complex.continuous_ofReal).norm.const_mul _
  have hS : IsOpen S := (isOpen_ne (x := (0:ℝ))).inter
    ((isOpen_ne_fun hK continuous_const).inter (isOpen_lt hSize continuous_const))
  have hWC : ContinuousOn W S := by
    intro ω hω
    obtain ⟨d,hd,P,hP,hEq,_⟩ := h.cumulativeFrequencyResponse_real_polar_extension hM m n
      hω.1 hω.2.1 hω.2.2 y
    let T : Set ℝ := S ∩ Complex.ofReal ⁻¹' ball (ω:ℂ) d
    have hT : IsOpen T := hS.inter (isOpen_ball.preimage Complex.continuous_ofReal)
    have hp : ContinuousOn (fun x : ℝ => P (x:ℂ)) T :=
      hP.comp Complex.continuous_ofReal.continuousOn (fun q hq =>
        ⟨ball_subset_closedBall hq.2,by simp⟩)
    have hAgree : EqOn W (fun x : ℝ => P (x:ℂ)) T := by
      intro x hx
      have hxS : x ≠ 0 ∧ realKappa M (m:ℝ) x ≠ 0 ∧
          8*‖kerrModePotential M m (x:ℂ)‖ < midpointMargin m n := hx.1
      have ht := vertical_trace_of_disk hx.2 hP hEq
      have hw := h.cumulativeFrequencyResponse_real_polar_tendsto hM m n hxS.1 hxS.2.1 hxS.2.2 y
      have he := tendsto_nhds_unique hw ht
      simpa only [W,kerrRealPolarCutoffProfile,dite_eq_left hxS,L] using he
    have hωT : ω ∈ T := ⟨hω,mem_ball_self hd⟩
    exact (((hp.congr hAgree) ω hωT).continuousAt (hT.mem_nhds hωT)).continuousWithinAt
  have hInd : S.indicator W = W := by
    funext x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
    · have hn : ¬ (x ≠ 0 ∧ realKappa M (m:ℝ) x ≠ 0 ∧
          8*‖kerrModePotential M m (x:ℂ)‖ < midpointMargin m n) := hx
      simp only [indicator_of_notMem hx,W,kerrRealPolarCutoffProfile,dite_eq_right hn]
  have hZero : ContinuousOn (fun _ : ℝ => (0 : C(PolarInterval,ℂ))) Sᶜ :=
    continuous_const.continuousOn
  have hMeas := hWC.measurable_piecewise hZero hS.measurableSet
  change Measurable W
  rw [← hInd]
  have hpw : S.indicator W = S.piecewise W (fun _ => (0 : C(PolarInterval,ℂ))) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,piecewise_eq_of_mem _ _ _ hx]
    · rw [indicator_of_notMem hx,piecewise_eq_of_notMem _ _ _ hx]
  rw [hpw]
  exact hMeas

theorem CauchyEstimates.realPolarCutoffProfile_aestronglyMeasurable
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ) (y : ℝ) :
    AEStronglyMeasurable
      (kerrRealPolarCutoffProfile hM m n (logarithmicFrequencySource M b (h.components.continuous 0) m) y)
      (volume : Measure ℝ) := by
  exact (h.realPolarCutoffProfile_measurable hM m n y).aestronglyMeasurable

/-- Glue local upper-disk extensions on a compact real set into a continuous
profile on a common vertical strip. -/
private theorem continuous_strip_of_real_extensions {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set ℝ} (hK : IsCompact K) (R : ℂ → X) (Z : ℝ → X)
    (hLocal : ∀ ω ∈ K, ∃ d : ℝ, 0 < d ∧ ∃ P : ℂ → X,
      ContinuousOn P (closedUpperFrequencyDisk (ω:ℂ) d) ∧
      EqOn R P (ball (ω:ℂ) d ∩ {ζ : ℂ | 0 < ζ.im}) ∧ P (ω:ℂ) = Z ω) :
    ∃ δ > 0, ContinuousOn (fun p : ℝ × ℝ => if p.2 = 0 then Z p.1 else R (frequencyShift p))
      (K ×ˢ Icc 0 δ) := by
  have hloc (ω : K) := hLocal ω ω.property
  choose d hd P hC hEq hZ using hloc
  let U := ⋃ ω : K, ball (ω.val:ℂ) (d ω)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have hCov : K ×ˢ ({0} : Set ℝ) ⊆ frequencyShift ⁻¹' U := by
    rintro ⟨ω,ε⟩ ⟨hω,hε⟩
    have h0 : ε = 0 := hε
    subst ε
    change frequencyShift (ω,0) ∈ U
    rw [frequencyShift_zero]
    exact mem_iUnion.mpr ⟨⟨ω,hω⟩,mem_ball_self (hd ⟨ω,hω⟩)⟩
  obtain ⟨A,D,_,hD,hKA,hD₀,hAD⟩ := generalized_tube_lemma hK isCompact_singleton
    (hU.preimage frequencyShift_continuous) hCov
  obtain ⟨ρ,hρ,hρD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds (hD₀ (mem_singleton 0)))
  let δ := ρ/2
  have hδ : 0 < δ := half_pos hρ
  have hSub : K ×ˢ Icc 0 δ ⊆ frequencyShift ⁻¹' U := by
    intro p hp
    apply hAD
    refine ⟨hKA hp.1,hρD ?_⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hp.2.1]
    exact hp.2.2.trans_lt (half_lt_self hρ)
  refine ⟨δ,hδ,continuousOn_of_locally_continuousOn ?_⟩
  intro p hp
  obtain ⟨ω,hω⟩ := mem_iUnion.mp (hSub hp)
  let V := frequencyShift ⁻¹' ball (ω.val:ℂ) (d ω)
  refine ⟨V,isOpen_ball.preimage frequencyShift_continuous,hω,?_⟩
  have hMap : MapsTo frequencyShift ((K ×ˢ Icc 0 δ) ∩ V)
      (closedUpperFrequencyDisk (ω.val:ℂ) (d ω)) := by
    intro q hq
    exact ⟨ball_subset_closedBall hq.2,by
      change 0 ≤ (frequencyShift q).im
      rw [frequencyShift_im]
      exact hq.1.2.1⟩
  apply ((hC ω).comp frequencyShift_continuous.continuousOn hMap).congr
  rintro ⟨x,ε⟩ hq
  by_cases he : ε = 0
  · subst ε
    have hxK : x ∈ K := hq.1.1
    have hxV : (x:ℂ) ∈ ball (ω.val:ℂ) (d ω) := by
      have hv : frequencyShift (x,0) ∈ ball (ω.val:ℂ) (d ω) := hq.2
      rwa [frequencyShift_zero] at hv
    let xK : K := ⟨x,hxK⟩
    have t₁ := vertical_trace_of_disk hxV (hC ω) (hEq ω)
    have t₂ : Tendsto (fun ε : ℝ => R (frequencyShift (x,ε))) (𝓝[>] 0) (𝓝 (Z x)) := by
      simpa only [hZ xK] using
        (vertical_trace_of_disk (mem_ball_self (hd xK)) (hC xK) (hEq xK))
    change (if (0:ℝ) = 0 then Z x else R (frequencyShift (x,0))) = P ω (frequencyShift (x,0))
    rw [ite_eq_left rfl,frequencyShift_zero]
    exact tendsto_nhds_unique t₂ t₁
  · have he₀ : 0 < ε := lt_of_le_of_ne hq.1.2.1 (Ne.symm he)
    change (if ε = 0 then Z x else R (frequencyShift (x,ε))) = P ω (frequencyShift (x,ε))
    rw [ite_eq_right he]
    exact hEq ω ⟨hq.2,show 0 < (frequencyShift (x,ε)).im by rwa [frequencyShift_im]⟩

set_option maxHeartbeats 700000 in
/-- On a compact set of ordinary real frequencies, the finite switched
response converges to its real trace uniformly in frequency and polar
angle and in the integral of the polar supremum norm. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_polar_L1
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K)
    (hOrd : ∀ ω ∈ K, ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
      8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    let R := fun ε ω : ℝ =>
      sphericalPolarSeries m (kerrCumulativeResponse hM m n ((ω:ℂ)+I*(ε:ℂ)) (L ((ω:ℂ)+I*(ε:ℂ))) y)
    ∃ Z : ℝ → C(PolarInterval,ℂ),
      (∀ ω (hω : ω ∈ K), Z ω = sphericalPolarSeries m
        (kerrRealCumulativeResponse hM m n ω (hOrd ω hω).1
          (hOrd ω hω).2.1 (hOrd ω hω).2.2 (L (ω:ℂ)) y)) ∧
      (∀ η > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ω ∈ K, ‖R ε ω-Z ω‖ < η) ∧
      IntegrableOn Z K ∧ (∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn (R ε) K) ∧
      Tendsto (fun ε : ℝ => ∫ ω in K, ‖R ε ω-Z ω‖) (𝓝[>] 0) (𝓝 0) := by
  classical
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let R := fun ζ => sphericalPolarSeries m (kerrCumulativeResponse hM m n ζ (L ζ) y)
  let Z := fun ω : ℝ => if hω : ω ∈ K then sphericalPolarSeries m
    (kerrRealCumulativeResponse hM m n ω (hOrd ω hω).1
      (hOrd ω hω).2.1 (hOrd ω hω).2.2 (L (ω:ℂ)) y) else 0
  have hZ (ω : ℝ) (hω : ω ∈ K) : Z ω = sphericalPolarSeries m
        (kerrRealCumulativeResponse hM m n ω (hOrd ω hω).1
          (hOrd ω hω).2.1 (hOrd ω hω).2.2 (L (ω:ℂ)) y) := dite_eq_left hω
  have hLocal (ω : ℝ) (hω : ω ∈ K) :
      ∃ d : ℝ, 0 < d ∧ ∃ P : ℂ → C(PolarInterval,ℂ),
        ContinuousOn P (closedUpperFrequencyDisk (ω:ℂ) d) ∧
        EqOn R P (ball (ω:ℂ) d ∩ {ζ : ℂ | 0 < ζ.im}) ∧ P (ω:ℂ) = Z ω := by
    rw [hZ ω hω]
    exact h.cumulativeFrequencyResponse_real_polar_extension hM m n (hOrd ω hω).1
      (hOrd ω hω).2.1 (hOrd ω hω).2.2 y
  let G := fun p : ℝ × ℝ => if p.2 = 0 then Z p.1 else R (frequencyShift p)
  obtain ⟨δ,hδ,hG⟩ := continuous_strip_of_real_extensions hK R Z hLocal
  let μ : Measure ℝ := volume.restrict K
  let r := fun ε ω : ℝ => R (frequencyShift (ω,ε))
  have hStrip : ContinuousOn G (K ×ˢ Icc 0 δ) := hG
  have hAt (ε : ℝ) (hε : ε ∈ Icc 0 δ) : ContinuousOn (fun ω => G (ω,ε)) K :=
    hStrip.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hε⟩)
  have hZC : ContinuousOn Z K := by
    simpa only [G,ite_eq_left rfl] using hAt 0 (left_mem_Icc.mpr hδ.le)
  have hRC (ε : ℝ) (hε : ε ∈ Ioc 0 δ) : ContinuousOn (r ε) K := by
    simpa only [G,ite_eq_right hε.1.ne',r] using hAt ε ⟨hε.1.le,hε.2⟩
  have hNear (a : ℝ) (ha : 0 < a) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 a := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with ε hε hε'
    exact ⟨hε,hε'⟩
  have hUni : ∀ η > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ω ∈ K, ‖r ε ω-Z ω‖ < η := by
    intro η hη
    have hUC := Metric.uniformContinuousOn_iff.mp
      ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hStrip)
    obtain ⟨a,ha,hA⟩ := hUC η hη
    filter_upwards [hNear (min a δ) (lt_min ha hδ)] with ε hε
    intro ω hω
    have hεa := hε.2.trans_le (min_le_left a δ)
    have hεδ := hε.2.trans_le (min_le_right a δ)
    have hDist : dist (ω,ε) (ω,0) < a := by
      rw [Prod.dist_eq,dist_self,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hε.1]
      exact ⟨ha,hεa⟩
    have hB := hA (ω,ε) ⟨hω,hε.1.le,hεδ.le⟩ (ω,0) ⟨hω,le_rfl,hδ.le⟩ hDist
    simpa only [G,ite_eq_right hε.1.ne',ite_eq_left rfl,r,dist_eq_norm] using hB
  have hIZ : IntegrableOn Z K := hZC.integrableOn_compact hK
  have hIR : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn (r ε) K :=
    (hNear δ hδ).mono (fun ε hε => (hRC ε ⟨hε.1,hε.2.le⟩).integrableOn_compact hK)
  refine ⟨Z,hZ,hUni,hIZ,hIR,?_⟩
  have hAE : ∀ᵐ ω ∂μ, ω ∈ K := ae_restrict_mem hK.measurableSet
  have hb : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrableOn_const hK.measure_lt_top.ne
  have hLim : Tendsto (fun ε : ℝ => ∫ ω, ‖r ε ω-Z ω‖ ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (fun _ => 1) ?_ ?_ hb ?_
    · exact hIR.mono (fun ε hi => (hi.sub hIZ).norm.aestronglyMeasurable)
    · exact (hUni 1 zero_lt_one).mono (fun ε hε => hAE.mono (fun ω hω => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (hε ω hω).le))
    · refine hAE.mono (fun ω hω => Metric.tendsto_nhds.mpr ?_)
      intro η hη
      filter_upwards [hUni η hη] with ε hε
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using hε ω hω
  simpa only [integral_zero,μ,r,R,frequencyShift] using hLim

end
end ExtremalKerr
