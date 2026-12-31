import ExtremalKerr.KerrSourceApproximation
import ExtremalKerr.KerrProjectedSource
import ExtremalKerr.KerrWeightedEnds

/-! Green contours for sources reaching the horizon, obtained as limits of radial cutoffs. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Set Metric MeasureTheory Chart
open Radial Radial.Entire
open scoped Topology

local instance kerrHorizonGreenRealSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance kerrHorizonGreenScalarTower : IsScalarTower ℝ ℂ AngularCoefficients :=
  IsScalarTower.restrictScalars ℝ ℂ _

private theorem kerrHorizonGreen_majorant {M : ℝ} (hM : 0 < M) (m y : ℝ)
    {ζ : ℂ} (hζ : 0 < ζ.im) {K : Set ℂ} (hK : IsCompact K)
    (hReg : ∀ z ∈ K, (ζ,z) ∈ kerrModeRegular hM m)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2)
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) :
    ∃ ρ : ℝ → ℝ, Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      ∀ z ∈ K, ∀ x, ‖kerrModeGreen hM m y x (ζ,z) • J x‖ ≤ ρ x := by
  let H := fun z x => (kerrHorizonAxis hM m (ζ,z) x).1
  let G := fun z => (kerrInfinityAxis hM m (ζ,z) y).1
  let W := fun z => kerrModeWronskian hM m (ζ,z)
  let w := kerrAxisWeight M ζ.im
  let f := fun z x => kerrModeGreen hM m y x (ζ,z) • J x
  obtain ⟨D,C,_,hD,hC,_,hH,_⟩ := kerrModeAxis_weighted_tailBounds hM m hζ hK
  let a := min y (-D)
  have hG : ContinuousOn G K :=
    (kerrModeAxis_joint hM m).2.fst.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun z hz => ⟨(hReg z hz).1,mem_univ _⟩)
  have hW : ContinuousOn W K := (kerrModeWronskian_joint hM m).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun z hz => (hReg z hz).1)
  obtain ⟨B₀,hB₀⟩ := hK.exists_bound_of_continuousOn (hG.div hW (fun z hz => (hReg z hz).2))
  let B := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  let b := max a Y
  have hMap : Continuous (fun p : ℂ × ℝ => ((ζ,p.1),y,p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  have hF : ContinuousOn (fun p : ℂ × ℝ => f p.1 p.2) (K ×ˢ Icc a b) :=
    ((kerrModeGreen_joint_spatial hM m).comp hMap.continuousOn
      (fun p hp => ⟨hReg p.1 hp.1,mem_univ _⟩)).smul (hJ.comp continuous_snd).continuousOn
  obtain ⟨B₁,hB₁⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hF
  let δ := B*(C/M)/M
  have hδ : 0 ≤ δ := by positivity
  let g := fun x => δ*(Real.exp x+‖(w x:ℂ) • J x‖^2)
  let ρ := fun x => (Iic a).indicator g x + (Ioc a b).indicator (fun _ => max 0 B₁) x
  have hNonneg (x : ℝ) : 0 ≤ ρ x := by
    exact add_nonneg (indicator_nonneg (fun _ _ => by dsimp only [g]; positivity) _)
      (indicator_nonneg (fun _ _ => le_max_left _ _) _)
  have hExp : IntegrableOn Real.exp (Iic a) := by
    simpa only [one_mul] using integrableOn_exp_mul_Iic (a := 1) zero_lt_one a
  have hIρ : Integrable ρ := ((integrable_indicator_iff measurableSet_Iic).mpr
    ((hExp.add hI.integrableOn).const_mul δ)).add ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (measure_Ioc_lt_top.ne)))
  refine ⟨ρ,hIρ,hNonneg,?_⟩
  intro z hz x
  by_cases hx : x ≤ a
  · have hxD : x ≤ -D := hx.trans (min_le_right _ _)
    have hxy : x ≤ y := hx.trans (min_le_left _ _)
    have hx₀ : x ≤ 0 := by linarith
    have hw : M ≤ w x := by
      unfold w kerrAxisWeight
      have hExp₁ : 1 ≤ Real.exp (-(2*M*ζ.im)*x + 2*M^2*ζ.im*Real.exp (-x)) := by
        apply Real.one_le_exp_iff.mpr
        exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hx₀) (by positivity)
      exact (le_add_of_nonneg_right (Real.exp_pos x).le).trans
        (le_mul_of_one_le_right (by positivity) hExp₁)
    have hHz : ‖H z x‖ ≤ C*Real.exp (x/2)/M :=
      (le_div_iff₀ hM).mpr ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
        (by rw [mul_comm]; exact hH z hz x hxD))
    have hJz : ‖J x‖ ≤ ‖(w x:ℂ) • J x‖/M := by
      apply (le_div_iff₀ hM).mpr
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ((le_of_lt hM).trans hw),mul_comm]
      exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    have hKz : ‖kerrModeGreen hM m y x (ζ,z) • J x‖ =
        ‖G z/W z‖ * ‖H z x‖ * ‖J x‖ := by
      change ‖(H z (min y x)*(kerrInfinityAxis hM m (ζ,z) (max y x)).1/W z) • J x‖ = _
      rw [min_eq_right hxy,max_eq_left hxy,norm_smul,mul_div_assoc]
      change ‖H z x*(G z/W z)‖ * ‖J x‖ = _
      rw [norm_mul,mul_comm ‖H z x‖]
    have hProd : Real.exp (x/2)*‖(w x:ℂ) • J x‖ ≤ Real.exp x+‖(w x:ℂ) • J x‖^2 := by
      have he : Real.exp (x/2)^2 = Real.exp x := by
        rw [pow_two,← Real.exp_add,show x/2+x/2=x by ring]
      nlinarith [sq_nonneg (Real.exp (x/2)-‖(w x:ℂ) • J x‖),sq_nonneg (Real.exp (x/2)),
        sq_nonneg (‖(w x:ℂ) • J x‖)]
    have hρa : g x ≤ ρ x := by
      unfold ρ
      rw [indicator_of_mem (show x ∈ Iic a from hx)]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => le_max_left _ _) _)
    calc
      _ = ‖G z/W z‖*‖H z x‖*‖J x‖ := hKz
      _ ≤ (B*(C*Real.exp (x/2)/M))*(‖(w x:ℂ) • J x‖/M) :=
        mul_le_mul (mul_le_mul ((hB₀ z hz).trans (le_max_right _ _)) hHz (norm_nonneg _) hB)
          hJz (norm_nonneg _) (by positivity)
      _ = δ*(Real.exp (x/2)*‖(w x:ℂ) • J x‖) := by dsimp only [δ]; ring
      _ ≤ g x := mul_le_mul_of_nonneg_left hProd hδ
      _ ≤ _ := hρa
  · by_cases hxY : x ≤ Y
    · have hh : x ∈ Ioc a b := ⟨lt_of_not_ge hx,hxY.trans (le_max_right _ _)⟩
      have hMρ : max 0 B₁ ≤ ρ x := by
        unfold ρ
        rw [indicator_of_mem hh]
        exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => by dsimp only [g]; positivity) _)
      exact ((hB₁ (z,x) ⟨hz,Ioc_subset_Icc_self hh⟩).trans (le_max_right _ _)).trans hMρ
    · rw [hY x (lt_of_not_ge hxY),smul_zero,norm_zero]
      exact hNonneg x

set_option maxHeartbeats 550000 in
private theorem radialResponse_on_set {M : ℝ} (hM : 0 < M) (m y : ℝ)
    {ζ : ℂ} {K : Set ℂ} (hReg : ∀ z ∈ K, (ζ,z) ∈ kerrModeRegular hM m)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {ρ : ℝ → ℝ} (hρ : Integrable ρ)
    (hBd : ∀ z ∈ K, ∀ x, ‖kerrModeGreen hM m y x (ζ,z) • J x‖ ≤ ρ x) :
    (∀ z ∈ K, Integrable (fun x => kerrModeGreen hM m y x (ζ,z) • J x)) ∧
      ContinuousOn (fun z => kerrModeResponse hM m (ζ,z) J y) K := by
  let g := fun z x => kerrModeGreen hM m y x (ζ,z)
  have hGx (z : ℂ) (hz : z ∈ K) : Continuous (g z) := by
    let e := fun t : ℝ => ((ζ,z),y,t)
    have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hE : MapsTo e univ (kerrModeRegular hM m ×ˢ (univ : Set (ℝ × ℝ))) :=
      fun _ _ => ⟨hReg z hz,mem_univ _⟩
    apply continuousOn_univ.mp
    change ContinuousOn ((fun p : (ℂ × ℂ) × ℝ × ℝ => kerrModeGreen hM m p.2.1 p.2.2 p.1) ∘ e) univ
    exact (kerrModeGreen_joint_spatial hM m).comp he.continuousOn hE
  have hGν (x : ℝ) : ContinuousOn (g · x) K := by
    let e := fun t : ℂ => ((ζ,t),y,x)
    have he : Continuous e := (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hE : MapsTo e K (kerrModeRegular hM m ×ˢ (univ : Set (ℝ × ℝ))) :=
      fun z hz => ⟨hReg z hz,mem_univ _⟩
    change ContinuousOn ((fun p : (ℂ × ℂ) × ℝ × ℝ => kerrModeGreen hM m p.2.1 p.2.2 p.1) ∘ e) K
    exact (kerrModeGreen_joint_spatial hM m).comp he.continuousOn hE
  refine ⟨fun z hz => hρ.mono' ((hGx z hz).smul hJ).aestronglyMeasurable
    (Eventually.of_forall (hBd z hz)),?_⟩
  change ContinuousOn (fun z => ∫ x, g z x • J x) K
  exact continuousOn_of_dominated (bound := ρ)
    (fun z hz => ((hGx z hz).smul hJ).aestronglyMeasurable)
    (fun z hz => Eventually.of_forall (hBd z hz)) hρ
    (Eventually.of_forall fun x => (hGν x).smul continuousOn_const)

/-- A source reaching the horizon still has a holomorphic radial response
in the separation parameter on a regular disk at a fixed upper frequency. -/
theorem kerrModeResponse_radial_diffContOnCl {M : ℝ} (hM : 0 < M) (m y : ℝ)
    {ζ c : ℂ} (hζ : 0 < ζ.im) {r : ℝ}
    (hReg : ∀ z ∈ closedBall c r, (ζ,z) ∈ kerrModeRegular hM m)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2))
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) :
    (∀ z ∈ closedBall c r, Integrable (fun x => kerrModeGreen hM m y x (ζ,z) • J x)) ∧
    DiffContOnCl ℂ (fun z => kerrModeResponse hM m (ζ,z) J y) (ball c r) := by
  classical
  let K := closedBall c r
  let F := fun z x => kerrModeGreen hM m y x (ζ,z) • J x
  let G := fun z : ℂ => if z ∈ K then F z else fun _ => 0
  obtain ⟨ρ,hρ,_,hBd⟩ := kerrHorizonGreen_majorant hM m y hζ (isCompact_closedBall c r)
    hReg hJ hI hY
  obtain ⟨hInt,hCont⟩ := radialResponse_on_set hM m y hReg hJ hρ hBd
  refine ⟨hInt,⟨?_,hCont.mono closure_ball_subset_closedBall⟩⟩
  have hMeas (z : ℂ) : AEStronglyMeasurable (G z) volume := by
    by_cases hz : z ∈ K
    · simpa only [G,if_pos hz] using (hInt z hz).aestronglyMeasurable
    · simp only [G,if_neg hz]
      exact aestronglyMeasurable_const
  have hEq (z : ℂ) (hz : z ∈ ball c r) : G z = F z := if_pos (ball_subset_closedBall hz)
  have hHol (x : ℝ) : DifferentiableOn ℂ (F · x) (ball c r) :=
    (kerrModeGreen_hol_path hM m y x isOpen_ball (differentiableOn_const _)
      differentiableOn_id (fun _ _ => hζ) (fun z hz => hReg z (ball_subset_closedBall hz))).smul
      (differentiableOn_const _)
  have h := Radial.Endpoint.differentiable_integral isOpen_ball hMeas hρ
    (Eventually.of_forall fun x => ⟨(hHol x).congr (fun z hz => congrFun (hEq z hz) x),
      fun z hz => by rw [hEq z hz]; exact hBd z (ball_subset_closedBall hz) x⟩)
  exact h.congr (fun z hz => congrArg (fun f : ℝ → AngularCoefficients => ∫ x, f x) (hEq z hz).symm)

private def horizonCutoffError (ρ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1-sourceHorizonCutoff n x)*ρ x

private theorem horizonCutoffError_integrable {ρ : ℝ → ℝ} (hρ : Integrable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) :
    (∀ n, Integrable (horizonCutoffError ρ n)) ∧
      Tendsto (fun n => ∫ x, horizonCutoffError ρ n x) atTop (𝓝 0) := by
  let δ := horizonCutoffError ρ
  have hδB (n : ℕ) (x : ℝ) : ‖δ n x‖ ≤ ρ x := by
    have hpos : 0 ≤ δ n x :=
      mul_nonneg (sub_nonneg.mpr (sourceHorizonCutoff_bounds n x).2) (hρ₀ x)
    rw [Real.norm_of_nonneg hpos]
    exact mul_le_of_le_one_left (hρ₀ x) (by linarith [(sourceHorizonCutoff_bounds n x).1])
  have hCutCont (n : ℕ) : Continuous (sourceHorizonCutoff n) := by unfold sourceHorizonCutoff; fun_prop
  have hδC (n : ℕ) : AEStronglyMeasurable (δ n) volume :=
    ((continuous_const.sub (hCutCont n)).aestronglyMeasurable.mul hρ.aestronglyMeasurable)
  have hδPt (x : ℝ) : Tendsto (fun n => δ n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1-x)] with n hn
    have h₁ : 1 ≤ x+(n:ℝ) := by linarith
    have h₀ : 0 ≤ x+(n:ℝ) := zero_le_one.trans h₁
    simp [δ,horizonCutoffError,sourceHorizonCutoff,max_eq_right h₀,min_eq_left h₁]
  refine ⟨fun n => hρ.mono' (hδC n) (Eventually.of_forall (hδB n)),?_⟩
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence ρ
    (Eventually.of_forall hδC) (Eventually.of_forall fun n => Eventually.of_forall (hδB n))
    hρ (Eventually.of_forall hδPt)

private theorem radialResponse_cutoffError {g : ℝ → ℂ} {J : ℝ → AngularCoefficients} {ρ : ℝ → ℝ}
    (n : ℕ) (hB : ∀ x, ‖g x • J x‖ ≤ ρ x)
    (hI : Integrable (fun x => g x • J x))
    (hIₙ : Integrable (fun x => g x • ((sourceHorizonCutoff n x:ℂ) • J x)))
    (hδ : Integrable (horizonCutoffError ρ n)) :
    ‖(∫ x, g x • ((sourceHorizonCutoff n x:ℂ) • J x)) - (∫ x, g x • J x)‖ ≤
      ∫ x, horizonCutoffError ρ n x := by
  rw [← integral_sub hIₙ hI]
  apply norm_integral_le_of_norm_le hδ
  refine Eventually.of_forall fun x => ?_
  have hC := sourceHorizonCutoff_bounds n x
  have he : g x • ((sourceHorizonCutoff n x:ℂ) • J x)-g x • J x =
    ((sourceHorizonCutoff n x:ℂ)-1) • (g x • J x) := by
    rw [sub_smul,one_smul,smul_comm]
  rw [he,norm_smul,← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hC.2),neg_sub]
  exact mul_le_mul_of_nonneg_left (hB x) (sub_nonneg.mpr hC.2)

private theorem normalizedCircle_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℕ → ℂ → E} {g : ℂ → E}
    (hf : ∀ n, ContinuousOn (f n) (sphere c r)) (hg : ContinuousOn g (sphere c r))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ n z, z ∈ sphere c r → ‖f n z-g z‖ ≤ ε n) :
    Tendsto (fun n => normalizedCircle (f n) c r) atTop (𝓝 (normalizedCircle g c r)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hLim : Tendsto (fun n => r*ε n) atTop (𝓝 0) := by simpa only [mul_zero] using hε.const_mul r
  apply squeeze_zero (fun _ => norm_nonneg _) _ hLim
  intro n
  rw [normalizedCircle_sub ((hf n).circleIntegrable hr) (hg.circleIntegrable hr)]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr (h n)

set_option maxHeartbeats 1000000 in
/-- At each exterior observation radius the actual contour response to a
source reaching the horizon is the limit of the responses to compact radial
cutoffs. In particular, the defining radial integrals converge there. -/
theorem kerrContourSource_horizonLimit {M : ℝ} (hM : 0 < M) (m : ℤ) (y : ℝ)
    {ζ c : ℂ} (hζ : 0 < ζ.im) {r : ℝ} (hr : 0 < r)
    (hReg : ∀ z ∈ sphere c r, (ζ,z) ∈ kerrModeRegular hM (m:ℝ))
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2)
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) :
    let Jₙ := fun (n : ℕ) x => (sourceHorizonCutoff n x:ℂ) • J x
    (∀ z ∈ sphere c r, Integrable (fun x => kerrModeGreen hM (m:ℝ) y x (ζ,z) • J x)) ∧
      Tendsto (fun n => kerrContourSource hM m c r ζ (Jₙ n) y) atTop
        (𝓝 (kerrContourSource hM m c r ζ J y)) := by
  let Jₙ := fun (n : ℕ) x => (sourceHorizonCutoff n x:ℂ) • J x
  let K := sphere c r
  let g := fun z x => kerrModeGreen hM (m:ℝ) y x (ζ,z)
  let R := angularResolvent m (kerrModePotential M m ζ)
  obtain ⟨ρ,hρ,hρ₀,hB⟩ := kerrHorizonGreen_majorant hM (m:ℝ) y hζ (isCompact_sphere c r)
    hReg hJ hI hY
  have hJₙ (n : ℕ) : Continuous (Jₙ n) := by
    unfold Jₙ sourceHorizonCutoff
    fun_prop
  have hBₙ (n : ℕ) (z : ℂ) (hz : z ∈ K) (x : ℝ) :
      ‖g z x • Jₙ n x‖ ≤ ρ x := by
    have hCut := sourceHorizonCutoff_bounds n x
    change ‖g z x • ((sourceHorizonCutoff n x:ℂ) • J x)‖ ≤ ρ x
    rw [smul_comm (g z x),norm_smul,Complex.norm_real,Real.norm_of_nonneg hCut.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hCut.2).trans (hB z hz x)
  obtain ⟨hInt,hC⟩ := radialResponse_on_set hM (m:ℝ) y hReg hJ hρ hB
  have hRespₙ (n : ℕ) := radialResponse_on_set hM (m:ℝ) y hReg (hJₙ n) hρ (hBₙ n)
  have hRc : ContinuousOn R K := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => kerrModePotential M m ζ)
      differentiableAt_id (differentiableAt_const _) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  obtain ⟨B₀,hB₀⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hRc
  let B := max 0 B₀
  have hBnon : 0 ≤ B := le_max_left _ _
  obtain ⟨hδ,hδLim⟩ := horizonCutoffError_integrable hρ hρ₀
  refine ⟨hInt,?_⟩
  have hLim : Tendsto (fun n => B*∫ x, horizonCutoffError ρ n x) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδLim.const_mul B
  apply normalizedCircle_limit hr.le (fun n => hRc.clm_apply (hRespₙ n).2)
    (hRc.clm_apply hC) hLim
  intro n z hz
  rw [← map_sub]
  apply ((R z).le_opNorm _).trans
  exact mul_le_mul ((hB₀ z hz).trans (le_max_right _ _))
    (radialResponse_cutoffError n (hB z hz) (hInt z hz) ((hRespₙ n).1 z hz) (hδ n))
    (norm_nonneg _) hBnon

end
end ExtremalKerr.AngularSpectral
