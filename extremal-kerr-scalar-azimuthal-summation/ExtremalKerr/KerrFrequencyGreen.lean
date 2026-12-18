import ExtremalKerr.KerrWeightedEnds
import ExtremalKerr.KerrProjectedRegular
import ExtremalKerr.KerrWeightedResponse
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphic local Green responses to sources that can reach the horizon. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Metric Set MeasureTheory Radial Radial.Entire
open scoped Topology

local instance kerrFrequencyGreenRealSpace : NormedSpace ℝ AngularCoefficients :=
  NormedSpace.complexToReal
local instance kerrFrequencyGreenScalarTower : IsScalarTower ℝ ℂ AngularCoefficients :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 550000 in
private theorem kerrFrequencyGreen_exterior_dominated {M : ℝ} (hM : 0 < M) (m a : ℝ)
    {P : Set (ℂ × ℂ)} (hP : IsCompact P) (hReg : P ⊆ kerrModeRegular hM m)
    {J : ℂ × ℂ → ℝ → AngularCoefficients}
    {Y B : ℝ} (hY : ∀ p ∈ P, ∀ x > Y, J p x = 0) (hB : 0 ≤ B)
    (hWJ : ∀ p ∈ P, ∀ x, ‖(kerrAxisWeight M p.1.im x:ℂ) • J p x‖ ≤ B) :
    ∃ ρ : ℝ → ℝ, Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∀ p ∈ P, ∀ y ≥ a, ∀ x,
      ‖kerrModeGreen hM m y x p • J p x‖ ≤ Real.exp (-y/2)*ρ x := by
  obtain ⟨C,hC,hKer⟩ := kerrModeGreen_compact_exterior_bound hM m a Y hP hReg
  obtain ⟨S,hS⟩ := hP.exists_bound_of_continuousOn
    (continuous_im.comp continuous_fst).continuousOn
  let w := M*Real.exp (-(2*M*max 0 S)*max 0 Y)
  have hw : 0 < w := by dsimp [w]; positivity
  let ρ := (Iic Y).indicator (fun x => (C*(B/w))*Real.exp (x/2))
  have hρ₀ (x : ℝ) : 0 ≤ ρ x := indicator_nonneg (fun _ _ => by positivity) _
  have hExp : IntegrableOn (fun x => Real.exp (x/2)) (Iic Y) := by
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm ((2:ℝ)⁻¹)] using
      integrableOn_exp_mul_Iic (a := (1:ℝ)/2) (by norm_num) Y
  have hρ : Integrable ρ := (integrable_indicator_iff measurableSet_Iic).mpr (hExp.const_mul _)
  refine ⟨ρ,hρ,hρ₀,?_⟩
  intro p hp y hy x
  by_cases hx : x ≤ Y
  · have hIm : 0 ≤ p.1.im := (hReg hp).1.1
    have hImS : p.1.im ≤ max 0 S :=
      (le_abs_self _).trans ((hS p hp).trans (le_max_right _ _))
    have hxY : x ≤ max 0 Y := hx.trans (le_max_right _ _)
    have hMul : (2*M*p.1.im)*x ≤ (2*M*max 0 S)*max 0 Y :=
      (mul_le_mul_of_nonneg_left hxY (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hImS (by positivity)) (le_max_left _ _))
    have hsmall : w ≤ kerrAxisWeight M p.1.im x := by
      apply le_trans _ (kerrAxisWeight_lower hM hIm x)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM.le
    have hJ : ‖J p x‖ ≤ B/w := by
      apply (le_div_iff₀ hw).mpr
      have he := hWJ p hp x
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (hw.le.trans hsmall)] at he
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)).trans he
    rw [norm_smul,show ρ x = (C*(B/w))*Real.exp (x/2) from indicator_of_mem (show x ∈ Iic Y from hx) _]
    calc
      _ ≤ (C*Real.exp ((x-y)/2))*(B/w) :=
        mul_le_mul (hKer p hp y hy x hx) hJ (norm_nonneg _) (by positivity)
      _ = _ := by rw [show (x-y)/2 = x/2+(-y/2) by ring,Real.exp_add]; ring
  · rw [hY p hp x (lt_of_not_ge hx),smul_zero,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (hρ₀ _)

/-- Uniform decay of the radial Green response, with an exterior lower
cutoff and a common outer support radius for the source. -/
theorem kerrModeResponse_compact_exterior_bound {M : ℝ} (hM : 0 < M) (m a : ℝ)
    {P : Set (ℂ × ℂ)} (hP : IsCompact P) (hReg : P ⊆ kerrModeRegular hM m)
    {J : ℂ × ℂ → ℝ → AngularCoefficients}
    {Y B : ℝ} (hY : ∀ p ∈ P, ∀ x > Y, J p x = 0) (hB : 0 ≤ B)
    (hWJ : ∀ p ∈ P, ∀ x, ‖(kerrAxisWeight M p.1.im x:ℂ) • J p x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ P, ∀ y ≥ a,
      ‖kerrModeResponse hM m p (J p) y‖ ≤ C*Real.exp (-y/2) := by
  obtain ⟨ρ,hρ,hρ₀,hBd⟩ := kerrFrequencyGreen_exterior_dominated hM m a hP hReg hY hB hWJ
  refine ⟨∫ x, ρ x,integral_nonneg hρ₀,?_⟩
  intro p hp y hy
  have h := norm_integral_le_of_norm_le (hρ.const_mul (Real.exp (-y/2)))
    (Eventually.of_forall (hBd p hp y hy))
  rw [integral_const_mul] at h
  exact h.trans_eq (mul_comm _ _)

set_option maxHeartbeats 1000000 in
private theorem kerrModeResponse_horizon_frequency_regular {M : ℝ} (hM : 0 < M) (m : ℤ)
    {D K U : Set ℂ} (hD : IsCompact D)
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) (hIm : ∀ ζ ∈ U, 0 < ζ.im)
    (hReg : K ×ˢ D ⊆ kerrModeRegular hM (m:ℝ))
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (K ×ˢ univ))
    (hJHol : ∀ x : ℝ, DifferentiableOn ℂ (J · x) U)
    {Y B : ℝ} (hSupport : ∀ ζ ∈ K, ∀ x > Y, J ζ x = 0) (hB : 0 ≤ B)
    (hWJ : ∀ ζ ∈ K, ∀ x, ‖(kerrAxisWeight M ζ.im x:ℂ) • J ζ x‖ ≤ B) (y : ℝ) :
    let G := fun ζ ν => kerrModeResponse hM (m:ℝ) (ζ,ν) (J ζ) y
    ContinuousOn (fun p : ℂ × ℂ => G p.1 p.2) (K ×ˢ D) ∧
      ∀ ν ∈ D, DifferentiableOn ℂ (G · ν) U := by
  let P := K ×ˢ D
  let F := fun (p : ℂ × ℂ) x => kerrModeGreen hM (m:ℝ) y x p • J p.1 x
  let G := fun ζ ν => kerrModeResponse hM (m:ℝ) (ζ,ν) (J ζ) y
  have hJ' : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => J q.1.1 q.2) (P ×ˢ univ) :=
    hJ.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn (fun _ hq => ⟨hq.1.1,hq.2⟩)
  obtain ⟨ρ₀,hρ₀,_,hBd₀⟩ := kerrFrequencyGreen_exterior_dominated hM (m:ℝ) y
    (hK.prod hD) hReg
    (fun _ hp => hSupport _ hp.1) hB (fun _ hp => hWJ _ hp.1)
  let ρ := fun x => Real.exp (-y/2)*ρ₀ x
  have hρ : Integrable ρ := hρ₀.const_mul _
  have hBd (p : ℂ × ℂ) (hp : p ∈ P) (x : ℝ) : ‖F p x‖ ≤ ρ x := hBd₀ p hp y le_rfl x
  have hMap : Continuous (fun q : (ℂ × ℂ) × ℝ => (q.1,y,q.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hFC : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => F q.1 q.2) (P ×ˢ univ) :=
    ((kerrModeGreen_joint_spatial hM (m:ℝ)).comp hMap.continuousOn
      (fun _ hq => ⟨hReg hq.1,mem_univ _⟩)).smul hJ'
  have hMeas (p : ℂ × ℂ) (hp : p ∈ P) : AEStronglyMeasurable (F p) volume := by
    let e := fun x : ℝ => (p,x)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hE : MapsTo e univ (P ×ˢ univ) := fun _ _ => ⟨hp,mem_univ _⟩
    have hFx : Continuous ((fun q : (ℂ × ℂ) × ℝ => F q.1 q.2) ∘ e) :=
      continuousOn_univ.mp (hFC.comp he.continuousOn hE)
    exact hFx.aestronglyMeasurable
  have hBy (x : ℝ) : ContinuousOn (F · x) P := by
    let e := fun p : ℂ × ℂ => (p,x)
    have he : Continuous e := continuous_id.prodMk continuous_const
    have hE : MapsTo e P (P ×ˢ univ) := fun _ hp => ⟨hp,mem_univ _⟩
    change ContinuousOn ((fun q : (ℂ × ℂ) × ℝ => F q.1 q.2) ∘ e) P
    exact hFC.comp he.continuousOn hE
  have hG : ContinuousOn (fun p : ℂ × ℂ => G p.1 p.2) P := by
    change ContinuousOn (fun p : ℂ × ℂ => ∫ x, F p x) P
    exact continuousOn_of_dominated (F := F) (bound := ρ) (s := P) (μ := volume)
      hMeas (fun p hp => Eventually.of_forall (hBd p hp)) hρ
      (Eventually.of_forall hBy)
  refine ⟨hG,?_⟩
  intro ν hν
  classical
  let L := fun (ζ : ℂ) x => if ζ ∈ K then F (ζ,ν) x else 0
  have hLmeas (ζ : ℂ) : AEStronglyMeasurable (L ζ) volume := by
    by_cases hζ : ζ ∈ K
    · simpa only [L,ite_eq_left hζ] using hMeas (ζ,ν) ⟨hζ,hν⟩
    · have hz : L ζ = (fun _ : ℝ => (0:AngularCoefficients)) := funext fun _ => ite_eq_right hζ
      rw [hz]
      exact aestronglyMeasurable_const
  have hLHol (x : ℝ) : DifferentiableOn ℂ (L · x) U := by
    apply ((kerrModeGreen_hol_path hM (m:ℝ) y x hU (ζ := id) (ν := fun _ => ν) differentiableOn_id
      (differentiableOn_const ν) hIm
      (fun ζ hζ => hReg ⟨hUK hζ,hν⟩)).smul (hJHol x)).congr
    intro ζ hζ
    exact ite_eq_left (hUK hζ)
  have hDiff := Endpoint.differentiable_integral (F := L) hU hLmeas hρ
    (Eventually.of_forall fun x => ⟨hLHol x,fun ζ hζ => by
      change ‖L ζ x‖ ≤ ρ x
      rw [show L ζ x = F (ζ,ν) x from ite_eq_left (hUK hζ)]
      exact hBd (ζ,ν) ⟨hUK hζ,hν⟩ x⟩)
  apply hDiff.congr
  intro ζ hζ
  change (∫ x, F (ζ,ν) x) = ∫ x, L ζ x
  simp only [L,ite_eq_left (hUK hζ)]

set_option maxHeartbeats 650000 in
/-- The separation parameter remains holomorphic across an ordinary real
frequency on any angular disk regular along the vertical approach. -/
theorem kerrModeResponse_horizon_separation_holomorphicDisk {M : ℝ} (hM : 0 < M)
    (m : ℤ) (y : ℝ) {K : Set ℂ} (hK : IsCompact K) {ζ c : ℂ} {r : ℝ} (hr : 0 < r)
    (hζK : ζ ∈ K) (hζ : 0 ≤ ζ.im)
    (hNear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ζ+I*(ε:ℂ) ∈ K)
    (hReg : K ×ˢ closedBall c r ⊆ kerrModeRegular hM (m:ℝ))
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (K ×ˢ univ))
    {Y B : ℝ} (hSupport : ∀ ω ∈ K, ∀ x > Y, J ω x = 0) (hB : 0 ≤ B)
    (hWJ : ∀ ω ∈ K, ∀ x, ‖(kerrAxisWeight M ω.im x:ℂ) • J ω x‖ ≤ B)
    (hI : ∀ ω ∈ K, Integrable (fun x => ‖(kerrAxisWeight M ω.im x:ℂ) • J ω x‖^2)) :
    DiffContOnCl ℂ (fun ν => kerrModeResponse hM (m:ℝ) (ζ,ν) (J ζ) y) (ball c r) := by
  let G := fun p : ℂ × ℂ => kerrModeResponse hM (m:ℝ) p (J p.1) y
  let e := fun ε : ℝ => ζ+I*(ε:ℂ)
  let D := closedBall c r
  have hD : IsCompact D := isCompact_closedBall c r
  have hG : ContinuousOn G (K ×ˢ D) :=
    (kerrModeResponse_horizon_frequency_regular hM m (U := ∅) hD hK isOpen_empty
      (empty_subset _) (fun _ h => h.elim) hReg hJ (fun _ _ h => h.elim) hSupport hB hWJ y).1
  have hGζ : ContinuousOn (fun ν => G (ζ,ν)) D :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hν => ⟨hζK,hν⟩)
  have he : Continuous e := by unfold e; fun_prop
  have heLim : Tendsto e (𝓝[>] 0) (𝓝 ζ) := by
    simpa only [e,ofReal_zero,mul_zero,add_zero] using
      (he.continuousAt.continuousWithinAt : ContinuousWithinAt e (Ioi (0:ℝ)) 0).tendsto
  have hUni : TendstoUniformlyOn (fun ε ν => G (e ε,ν)) (fun ν => G (ζ,ν)) (𝓝[>] 0) D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    obtain ⟨δ,hδ,hδG⟩ := Metric.uniformContinuousOn_iff.mp
      ((hK.prod hD).uniformContinuousOn_of_continuous hG) η hη
    filter_upwards [hNear,heLim.eventually (ball_mem_nhds ζ hδ)] with ε hε hεD
    intro ν hν
    have hDist : dist (e ε,ν) (ζ,ν) < δ := by
      rw [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨hεD,hδ⟩
    rw [dist_comm]
    exact hδG (e ε,ν) ⟨hε,hν⟩ (ζ,ν) ⟨hζK,hν⟩ hDist
  have hHol : ∀ᶠ ε : ℝ in 𝓝[>] 0, DifferentiableOn ℂ (fun ν => G (e ε,ν)) (ball c r) := by
    filter_upwards [hNear,self_mem_nhdsWithin] with ε hε hε₀
    have hi : 0 < (e ε).im := by
      rw [show (e ε).im = ζ.im+ε by simp [e,add_im,mul_im]]
      exact add_pos_of_nonneg_of_pos hζ hε₀
    have hJε : Continuous (J (e ε)) := continuousOn_univ.mp
      (hJ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hε,mem_univ _⟩))
    exact (kerrModeResponse_weighted_holomorphicDisk hM (m:ℝ) y hi
      (fun ν hν => hReg ⟨hε,hν⟩) hJε (hI _ hε)).1
  refine ⟨(hUni.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn hHol isOpen_ball,?_⟩
  rw [closure_ball c hr.ne']
  exact hGζ

/-- For a source reaching the horizon, regular frequency dependence also
controls the spherical angular action up to an ordinary real boundary. -/
theorem kerrContourSource_horizon_graph_regular {M : ℝ} (hM : 0 < M) (m : ℤ)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) (hIm : ∀ ζ ∈ U, 0 < ζ.im)
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ζ ∈ K, ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    (hReg : K ×ˢ sphere c r ⊆ kerrModeRegular hM (m:ℝ))
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (K ×ˢ univ))
    (hJHol : ∀ x : ℝ, DifferentiableOn ℂ (J · x) U)
    {Y B : ℝ} (hSupport : ∀ ζ ∈ K, ∀ x > Y, J ζ x = 0) (hB : 0 ≤ B)
    (hWJ : ∀ ζ ∈ K, ∀ x, ‖(kerrAxisWeight M ζ.im x:ℂ) • J ζ x‖ ≤ B) (y : ℝ) :
    let W := fun ζ => kerrContourSource hM m c r ζ (J ζ) y
    (ContinuousOn W K ∧ DifferentiableOn ℂ W U) ∧
    ∃ A : ℂ → AngularCoefficients, ContinuousOn A K ∧
      ∀ ζ ∈ K, ∃ hDom : SphericalDomain m (W ζ), sphericalOperator m (W ζ) hDom = A ζ := by
  obtain ⟨hG,hHol⟩ := kerrModeResponse_horizon_frequency_regular hM m (isCompact_sphere c r) hK hU hUK hIm
    hReg hJ hJHol hSupport hB hWJ y
  have hV : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  exact ⟨angularContour_vector_regular m hV hr hK hU hUK hSep hUnit hG hHol,
    angularContour_vector_graph m hV hr hK hSep hUnit hG⟩

/-- Holomorphic frequency dependence persists for a source reaching the
horizon when its weighted norm is uniformly bounded on the frequency set. -/
theorem kerrContourSource_horizon_regular {M : ℝ} (hM : 0 < M) (m : ℤ)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) (hIm : ∀ ζ ∈ U, 0 < ζ.im)
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ζ ∈ K, ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    (hReg : K ×ˢ sphere c r ⊆ kerrModeRegular hM (m:ℝ))
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (K ×ˢ univ))
    (hJHol : ∀ x : ℝ, DifferentiableOn ℂ (J · x) U)
    {Y B : ℝ} (hSupport : ∀ ζ ∈ K, ∀ x > Y, J ζ x = 0) (hB : 0 ≤ B)
    (hWJ : ∀ ζ ∈ K, ∀ x, ‖(kerrAxisWeight M ζ.im x:ℂ) • J ζ x‖ ≤ B) (y : ℝ) :
    ContinuousOn (fun ζ => kerrContourSource hM m c r ζ (J ζ) y) K ∧
    DifferentiableOn ℂ (fun ζ => kerrContourSource hM m c r ζ (J ζ) y) U :=
  (kerrContourSource_horizon_graph_regular hM m hr hK hU hUK hIm hSep hUnit hReg
    hJ hJHol hSupport hB hWJ y).1


set_option maxHeartbeats 800000 in
/-- The graph norm of the local Kerr Green contour has a uniform exterior
envelope on compact regular frequency sets, including real frequencies. -/
theorem kerrContourSource_exterior_graph_bound {M : ℝ} (hM : 0 < M) (m : ℤ) (a : ℝ)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {K : Set ℂ} (hK : IsCompact K)
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ζ ∈ K, ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    (hReg : K ×ˢ sphere c r ⊆ kerrModeRegular hM (m:ℝ))
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (K ×ˢ univ))
    {Y B : ℝ} (hSupport : ∀ ζ ∈ K, ∀ x > Y, J ζ x = 0) (hB : 0 ≤ B)
    (hWJ : ∀ ζ ∈ K, ∀ x, ‖(kerrAxisWeight M ζ.im x:ℂ) • J ζ x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ K, ∀ y ≥ a,
      let W := kerrContourSource hM m c r ζ (J ζ) y
      ∃ hDom : SphericalDomain m W,
        ‖W‖+‖sphericalOperator m W hDom‖ ≤ C*Real.exp (-y/2) := by
  let P := K ×ˢ sphere c r
  let V := kerrModePotential M m
  let F := fun ζ ν => angularResolvent m (V ζ) ν
  let N := ‖c‖+r
  have hP : IsCompact P := hK.prod (isCompact_sphere c r)
  have hV : Differentiable ℂ V := kerrAngularPerturbation_hol M _
  have hF := angularResolvent_joint m hV hSep hUnit
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) hr
  have hNB (z : ℂ) (hz : z ∈ sphere c r) : ‖z‖ ≤ N := by
    have hd : ‖z-c‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hz
    calc
      ‖z‖ = ‖(z-c)+c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-c‖+‖c‖ := norm_add_le _ _
      _ = N := by rw [hd]; exact add_comm _ _
  obtain ⟨D,hD,hDbd⟩ := kerrModeResponse_compact_exterior_bound
    (J := fun p => J p.1) hM (m:ℝ) a hP hReg
    (fun _ hp => hSupport _ hp.1) hB (fun _ hp => hWJ _ hp.1)
  obtain ⟨R₀,hR₀⟩ := hP.exists_bound_of_continuousOn hF
  obtain ⟨P₀,hP₀⟩ := hK.exists_bound_of_continuousOn hV.continuous.continuousOn
  let R := max 0 R₀
  let Q := max 0 P₀
  refine ⟨r*(R*D+((N+Q)*(R*D)+D)),by positivity,?_⟩
  intro ζ hζ y hy
  let U := fun ν => kerrModeResponse hM (m:ℝ) (ζ,ν) (J ζ) y
  let L := fun ν => F ζ ν (U ν)
  let A := fun ν => ν • L ν - V ζ (L ν) - U ν
  obtain ⟨hGC,_⟩ := kerrModeResponse_horizon_frequency_regular hM m (U := ∅) (isCompact_sphere c r) hK
    isOpen_empty (empty_subset _) (fun _ h => h.elim) hReg hJ (fun _ _ h => h.elim)
    hSupport hB hWJ y
  obtain ⟨hDom,hAct⟩ := (angularContour_vector_graph_action m hV hr hK hSep hUnit
    (B := fun ω ν => kerrModeResponse hM (m:ℝ) (ω,ν) (J ω) y) hGC).2 ζ hζ
  change ∃ h : SphericalDomain m (normalizedCircle L c r),
    ‖normalizedCircle L c r‖+‖sphericalOperator m (normalizedCircle L c r) h‖ ≤ _
  have hAct' : sphericalOperator m (normalizedCircle L c r) hDom = normalizedCircle A c r := hAct
  refine ⟨hDom,?_⟩
  rw [hAct']
  have hUB (ν : ℂ) (hν : ν ∈ sphere c r) : ‖U ν‖ ≤ D*Real.exp (-y/2) :=
    hDbd (ζ,ν) ⟨hζ,hν⟩ y hy
  have hLB (ν : ℂ) (hν : ν ∈ sphere c r) : ‖L ν‖ ≤ (R*D)*Real.exp (-y/2) := by
    calc
      ‖L ν‖ ≤ ‖F ζ ν‖*‖U ν‖ := (F ζ ν).le_opNorm _
      _ ≤ R*(D*Real.exp (-y/2)) :=
        mul_le_mul ((hR₀ (ζ,ν) ⟨hζ,hν⟩).trans (le_max_right _ _)) (hUB ν hν) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hAB (ν : ℂ) (hν : ν ∈ sphere c r) :
      ‖A ν‖ ≤ ((N+Q)*(R*D)+D)*Real.exp (-y/2) := by
    have hVL : ‖V ζ (L ν)‖ ≤ Q*((R*D)*Real.exp (-y/2)) :=
      ((V ζ).le_opNorm _).trans
        (mul_le_mul ((hP₀ ζ hζ).trans (le_max_right _ _)) (hLB ν hν) (norm_nonneg _) (by positivity))
    have hNL : ‖ν • L ν‖ ≤ N*((R*D)*Real.exp (-y/2)) := by
      rw [norm_smul]
      exact mul_le_mul (hNB ν hν) (hLB ν hν) (norm_nonneg _) hN
    calc
      ‖A ν‖ ≤ ‖ν • L ν‖+‖V ζ (L ν)‖+‖U ν‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := (add_le_add (add_le_add hNL hVL) (hUB ν hν)).trans_eq (by ring)
  calc
    _ ≤ r*((R*D)*Real.exp (-y/2))+r*(((N+Q)*(R*D)+D)*Real.exp (-y/2)) :=
      add_le_add (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr hLB)
        (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr hAB)
    _ = _ := by ring

end
end ExtremalKerr.AngularSpectral
