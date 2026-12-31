import ExtremalKerr.StationaryMollifiedJetCauchy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Construction of the time-slice Hilbert limits for all spatial jets. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ContDiff BoundedContinuousFunction InnerProductSpace Topology Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E)

section FiniteCompacts

variable [IsFiniteMeasureOnCompacts μ]

/-- The canonical square-integrable representative of a continuous
compactly supported real spatial function. -/
def compactScalarLp2 (f : E → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) : Lp ℝ 2 μ :=
  (hf.memLp_of_hasCompactSupport hfc).toLp f

theorem compactScalarLp2_inner (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ⟪compactScalarLp2 μ f hf hfc,compactScalarLp2 μ g hg hgc⟫_ℝ = ∫ x, f x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hf.memLp_of_hasCompactSupport (μ := μ) (p := 2) hfc).coeFn_toLp,
    (hg.memLp_of_hasCompactSupport (μ := μ) (p := 2) hgc).coeFn_toLp] with x hx hy
  change ⟪(hf.memLp_of_hasCompactSupport (μ := μ) (p := 2) hfc).toLp f x,
    (hg.memLp_of_hasCompactSupport (μ := μ) (p := 2) hgc).toLp g x⟫_ℝ = f x*g x
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem compactScalarLp2_dist_sq (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (dist (compactScalarLp2 μ f hf hfc) (compactScalarLp2 μ g hg hgc))^2 =
      ∫ x, (f x-g x)^2 ∂μ := by
  have he : compactScalarLp2 μ f hf hfc - compactScalarLp2 μ g hg hgc =
      compactScalarLp2 μ (fun x => f x-g x) (hf.sub hg) (hfc.sub hgc) :=
    ((hf.memLp_of_hasCompactSupport hfc).toLp_sub (hg.memLp_of_hasCompactSupport hgc)).symm
  rw [dist_eq_norm,he,← real_inner_self_eq_norm_sq,compactScalarLp2_inner]
  simp only [pow_two]

/-- A uniformly supported compact trajectory that is continuous in
the supremum norm is continuous as a square-integrable state. -/
theorem continuous_compactScalarLp2_of_commonSupport
    {Q : Set E} (hQ : IsCompact Q) {f : ℝ → E →ᵇ ℝ} (hf : Continuous f)
    (hfc : ∀ t, HasCompactSupport (f t : E → ℝ)) (hz : ∀ t x, x ∉ Q → f t x = 0) :
    Continuous (fun t => compactScalarLp2 μ (f t) (f t).continuous (hfc t)) := by
  let G (t : ℝ) := compactScalarLp2 μ (f t) (f t).continuous (hfc t)
  let C := √(μ.real Q)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hD (s t : ℝ) : dist (G s) (G t) ≤ C*dist (f s) (f t) := by
    apply le_of_sq_le_sq _ (mul_nonneg hC dist_nonneg)
    change (dist (compactScalarLp2 μ (f s) (f s).continuous (hfc s))
      (compactScalarLp2 μ (f t) (f t).continuous (hfc t)))^2 ≤ _
    rw [compactScalarLp2_dist_sq,mul_pow,show C^2 = μ.real Q from Real.sq_sqrt measureReal_nonneg]
    have hZero (x : E) (hx : x ∉ Q) : (f s x - f t x)^2 = 0 := by simp [hz s x hx,hz t x hx]
    have hPt (x : E) : (f s x - f t x)^2 ≤ (dist (f s) (f t))^2 := by
      rw [dist_eq_norm]
      have h := pow_le_pow_left₀ (norm_nonneg _) ((f s-f t).norm_coe_le_norm x) 2
      simpa only [BoundedContinuousFunction.sub_apply,Real.norm_eq_abs,sq_abs] using h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
    change (∫ x in Q, (f s x-f t x)^2 ∂μ) ≤ μ.real Q • ((dist (f s) (f t))^2)
    rw [← setIntegral_const]
    have hInt : IntegrableOn (fun x => (f s x-f t x)^2) Q μ :=
      (((f s).continuous.sub (f t).continuous).pow 2).continuousOn.integrableOn_compact hQ
    exact setIntegral_mono_on hInt (integrableOn_const (hQ.measure_lt_top.ne)) hQ.measurableSet (fun x _ => hPt x)
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hC' : 0 < C+1 := by positivity
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε/(C+1)) (div_pos hε hC')
  refine ⟨δ,hδ,fun s hs => (hD s t).trans_lt ?_⟩
  calc
    _ ≤ (C+1)*dist (f s) (f t) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < (C+1)*(ε/(C+1)) := mul_lt_mul_of_pos_left (hNear hs) hC'
    _ = _ := by field_simp

variable {B : Type*} [NormedSpace ℝ E]

/-- The square-integrable representative of an iterated spatial
derivative of a smooth compactly supported spatial function. -/
def spatialJetLp2 (d : B → E) (w : List B) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) : Lp ℝ 2 μ :=
  compactScalarLp2 μ (iterDirectional d w f) (iterDirectional_smooth d w hf).continuous
    (iterDirectional_hasCompactSupport d w hfc)

theorem spatialJetLp2_dist_sq (d : B → E) (w : List B) (f g : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (dist (spatialJetLp2 μ d w f hf hfc) (spatialJetLp2 μ d w g hg hgc))^2 =
      ∫ x, (iterDirectional d w (fun y => f y-g y) x)^2 ∂μ := by
  unfold spatialJetLp2
  rw [compactScalarLp2_dist_sq,iterDirectional_sub d w hf hg]

/-- Uniform Cauchy estimates on every bounded future slab yield compatible limits on all slabs. -/
theorem uniform_limit_on_slabs {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Inhabited Y]
    (f : ℕ → ℝ → Y)
    (h : ∀ T ≥ 0, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      ∀ t ∈ Icc 0 T, dist (f m t) (f n t) ≤ ε) :
    ∃ v : ℝ → Y, ∀ T ≥ 0, TendstoUniformlyOn f v atTop (Icc 0 T) := by
  have hp (t : ℝ) : ∃ v : Y, 0 ≤ t → Tendsto (fun n => f n t) atTop (𝓝 v) := by
    by_cases ht : 0 ≤ t
    · have hc : CauchySeq (fun n => f n t) := Metric.cauchySeq_iff.mpr fun ε hε => by
        obtain ⟨N,hN⟩ := h t ht (ε/2) (half_pos hε)
        exact ⟨N,fun m hm n hn => (hN m n hm hn t ⟨ht,le_rfl⟩).trans_lt (by linarith)⟩
      obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨v,fun _ => hv⟩
    · exact ⟨default,fun h => (ht h).elim⟩
  choose v hv using hp
  refine ⟨v,fun T hT => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := h T hT (ε/2) (half_pos hε)
  refine eventually_atTop.2 ⟨N,fun m hm t ht => ?_⟩
  have hdist : Tendsto (fun n => dist (f n t) (f m t)) atTop (𝓝 (dist (v t) (f m t))) :=
    (hv t ht.1).dist tendsto_const_nhds
  exact (le_of_tendsto hdist (eventually_atTop.2 ⟨N,fun n hn => hN n m hn hm t ht⟩)).trans_lt (by linarith)

/-- A uniform squared-integral Cauchy estimate on every finite slab
defines a single Hilbert limit at each time, with convergence uniform
on each slab. -/
theorem exists_spatialJetLp2_limit {u : ℕ → ℝ → E → ℝ}
    (hu : ∀ n t, ContDiff ℝ ∞ (u n t)) (huc : ∀ n t, HasCompactSupport (u n t))
    (d : B → E) (w : List B)
    (h : ∀ T ≥ 0, ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      ∀ t ∈ Icc 0 T, (∫ x, (iterDirectional d w (fun y => u m t y-u n t y) x)^2 ∂μ) ≤ δ) :
    ∃ v : ℝ → Lp ℝ 2 μ, ∀ T ≥ 0,
      TendstoUniformlyOn (fun n t => spatialJetLp2 μ d w (u n t) (hu n t) (huc n t)) v atTop (Icc 0 T) := by
  let : Inhabited (Lp ℝ 2 μ) := ⟨0⟩
  apply uniform_limit_on_slabs
  intro T hT ε hε
  obtain ⟨N,hN⟩ := h T hT (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,fun m n hm hn t ht => le_of_sq_le_sq ?_ hε.le⟩
  rw [spatialJetLp2_dist_sq]
  exact hN m n hm hn t ht

end FiniteCompacts
section Convergence

variable {B : Type*} [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsAddHaarMeasure μ]

private theorem spatialJetLp2_integrationByParts
    (d : B → E) (w : List B) (a : B) {f ψ : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ⟪spatialJetLp2 μ d w f hf hfc,
      compactScalarLp2 μ (directional (d a) ψ) (directional_smooth hψ (d a)).continuous
        (hψc.fderiv_apply ℝ (d a))⟫_ℝ =
      -⟪spatialJetLp2 μ d (a::w) f hf hfc,compactScalarLp2 μ ψ hψ.continuous hψc⟫_ℝ := by
  let g := iterDirectional d w f
  have hg : ContDiff ℝ ∞ g := iterDirectional_smooth d w hf
  have hgc : HasCompactSupport g := iterDirectional_hasCompactSupport d w hfc
  have h₁ : Integrable (fun x => directional (d a) g x*ψ x) μ :=
    ((directional_smooth hg (d a)).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      hψc.mul_left
  have h₂ : Integrable (fun x => g x*directional (d a) ψ x) μ :=
    (hg.continuous.mul (directional_smooth hψ (d a)).continuous).integrable_of_hasCompactSupport
      hgc.mul_right
  have h₃ : Integrable (fun x => g x*ψ x) μ :=
    (hg.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hgc.mul_right
  unfold spatialJetLp2
  erw [compactScalarLp2_inner μ (iterDirectional d w f) (directional (d a) ψ),
    compactScalarLp2_inner μ (iterDirectional d (a::w) f) ψ]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun x _ => hg.differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)

/-- The derivative of each spatial Hilbert limit, in the sense of
testing against compact smooth functions, is the limit for the
corresponding differentiated word. -/
theorem spatialJetLp2_limit_weakDerivative {u : ℕ → ℝ → E → ℝ}
    (hu : ∀ n t, ContDiff ℝ ∞ (u n t)) (huc : ∀ n t, HasCompactSupport (u n t))
    (d : B → E) (v : List B → ℝ → Lp ℝ 2 μ)
    (hv : ∀ w T, 0 ≤ T →
      TendstoUniformlyOn (fun n t => spatialJetLp2 μ d w (u n t) (hu n t) (huc n t))
        (v w) atTop (Icc 0 T))
    (w : List B) (a : B) {t : ℝ} (ht : 0 ≤ t) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ⟪v w t,compactScalarLp2 μ (directional (d a) ψ)
      (directional_smooth hψ (d a)).continuous (hψc.fderiv_apply ℝ (d a))⟫_ℝ =
        -⟪v (a::w) t,compactScalarLp2 μ ψ hψ.continuous hψc⟫_ℝ := by
  have hl := ((hv w t ht).tendsto_at (right_mem_Icc.mpr ht)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := compactScalarLp2 μ (directional (d a) ψ)
      (directional_smooth hψ (d a)).continuous (hψc.fderiv_apply ℝ (d a))))
  have hr := (((hv (a::w) t ht).tendsto_at (right_mem_Icc.mpr ht)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := compactScalarLp2 μ ψ hψ.continuous hψc))).neg
  have he (n : ℕ) := spatialJetLp2_integrationByParts μ d w a (hu n t) (huc n t) hψ hψc
  simp_rw [he] at hl
  exact tendsto_nhds_unique hl hr

variable {I ι J : Type*} [Fintype B] [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Smooth compact data give one sequence of regularized trajectories
whose spatial jets all converge in the Hilbert norm, uniformly on each
finite time slab. The limiting values at time zero are the initial jets. -/
theorem ConstantOutside.exists_mollifiedSequence_jetLp2_limit
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (b : Module.Basis I ℝ E) (e : I → B) (he : ∀ a, d (e a) = b a)
    (a : J → B) (ha : ∀ j, d (a j) = c.direction j)
    (u₀ : ι → E →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : E → ℝ))
    {K : Set E} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    let r (n : ℕ) := ((n : ℝ)+1)⁻¹
    let Q := K ∪ (S + Metric.closedBall 0 1)
    let h₀c (i : ι) : HasCompactSupport (u₀ i : E → ℝ) :=
      hK.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by_contra fun hn => hx (hK₀ x hn i)) hK.isClosed)
    ∃ (k : ℕ → E → ℝ) (hk : ∀ n, ContDiff ℝ ∞ (k n))
      (hkc : ∀ n, HasCompactSupport (k n)) (u : ℕ → ℝ → ι → E →ᵇ ℝ)
      (hu : ∀ n t i, ContDiff ℝ ∞ (u n t i : E → ℝ))
      (huc : ∀ n t i, HasCompactSupport (u n t i : E → ℝ))
      (v : List B → ι → ℝ → Lp ℝ 2 μ),
      (∀ n, tsupport (k n) = Metric.closedBall 0 (r n) ∧
        (∀ x, k n (-x) = k n x) ∧ (∀ x, 0 ≤ k n x) ∧ (∫ x, k n x ∂μ) = 1) ∧
      (∀ n, u n 0 = u₀ ∧ ∀ t, HasDerivAt (u n) (c.mollifiedGenerator μ (hk n) (hkc n) hS hc (u n t)) t) ∧
      IsCompact Q ∧ (∀ n t x, x ∉ Q → ∀ i, u n t i x = 0) ∧
      (∀ w i T, 0 ≤ T → TendstoUniformlyOn
        (fun n t => spatialJetLp2 μ d w (u n t i : E → ℝ) (hu n t i) (huc n t i))
        (v w i) atTop (Icc 0 T)) ∧
      (∀ w i T, 0 ≤ T → ContinuousOn (v w i) (Icc 0 T)) ∧
      ∀ w i, v w i 0 = spatialJetLp2 μ d w (u₀ i) (hu₀ i) (h₀c i) := by
  let r (n : ℕ) := ((n : ℝ)+1)⁻¹
  obtain ⟨k,hk,hkc,u,hKernel,hU,hQ,hQ₀,hMass⟩ :=
    hc.exists_mollifiedSequence_massCauchy μ c hS d b e he a ha u₀ hu₀ hK hK₀
  have huc (n : ℕ) (t : ℝ) (i : ι) : HasCompactSupport (u n t i : E → ℝ) :=
    hQ.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun hn => hx (hQ₀ n t x hn i)) hQ.isClosed)
  have hnorm (n : ℕ) : (∫ x, ‖k n x‖ ∂μ) ≤ 1 := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg ((hKernel n).2.2.1 _)] using (hKernel n).2.2.2.le
  have hr : Tendsto r atTop (𝓝 (0 : ℝ)) := by
    have h' : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp h'
  have hMass' (T : ℝ) (hT : 0 ≤ T) (δ : ℝ) (hδ : 0 < δ) :
      ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ∀ t ∈ Icc 0 T,
        (∫ x, c.massDensity (fun y i => u m t i y-u n t i y) x ∂μ) ≤ δ := by
    obtain ⟨A,_,hA⟩ := hMass T hT
    have hLim : Tendsto (fun n => A*(r n)^2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (hr.pow 2).const_mul A
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hLim.eventually (gt_mem_nhds (half_pos hδ)))
    refine ⟨N,fun m n hm hn t ht => (hA m n t ht).trans ?_⟩
    change A*((r m)^2+(r n)^2) ≤ δ
    rw [mul_add]
    linarith only [hN m hm,hN n hn]
  have hCauchy (w : List B) (i : ι) (T : ℝ) (hT : 0 ≤ T) :=
    hc.mollifiedSequence_directionalCauchy μ c hS d a ha hk hkc
      (fun n => (hKernel n).2.1) hnorm (fun n => (hU n).1)
      (fun n => (hU n).2.1) (fun n => (hU n).2.2) hQ hQ₀ (hMass' T hT) w i
  choose v hv using fun (w : List B) (i : ι) =>
    exists_spatialJetLp2_limit μ (fun n t => (hU n).2.2 t i) (fun n t => huc n t i) d w (hCauchy w i)
  refine ⟨k,hk,hkc,u,fun n => (hU n).2.2,huc,v,hKernel,fun n => ⟨(hU n).1,(hU n).2.1⟩,
    hQ,hQ₀,hv,?_,?_⟩
  · intro w i T hT
    apply (hv w i T hT).continuousOn
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨p,dp,hp,hpEval,_⟩ := c.exists_mollifiedEvolution_jet μ (hk n) (hkc n) hS hc d w
      (hU n).2.1 ((hU n).2.2 0) (huc n 0)
    have hEval (t : ℝ) : (p t i : E → ℝ) = iterDirectional d w (u n t i : E → ℝ) :=
      funext (hpEval t i)
    have hpc (t : ℝ) : HasCompactSupport (p t i : E → ℝ) := by
      rw [hEval t]
      exact iterDirectional_hasCompactSupport d w (huc n t i)
    have hz (t : ℝ) (x : E) (hx : x ∉ K ∪ (S + Metric.closedBall 0 1)) : p t i x = 0 := by
      rw [hpEval]
      exact iterDirectional_zero_outside d w hQ.isClosed (fun y hy => hQ₀ n t y hy i) x hx
    have hCont : Continuous (fun t => p t i) :=
      (continuous_apply i).comp (continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt)
    have hLp := continuous_compactScalarLp2_of_commonSupport μ hQ hCont hpc hz
    have hEq (t : ℝ) :
        compactScalarLp2 μ (p t i) (p t i).continuous (hpc t) =
          spatialJetLp2 μ d w (u n t i : E → ℝ) ((hU n).2.2 t i) (huc n t i) := by
      unfold spatialJetLp2
      congr 1
      exact hEval t
    simpa only [hEq] using hLp.continuousOn (s := Icc 0 T)
  · intro w i
    have h := (hv w i 0 le_rfl).tendsto_at (by simp : (0 : ℝ) ∈ Icc 0 0)
    have he' (n : ℕ) : spatialJetLp2 μ d w (u n 0 i : E → ℝ) ((hU n).2.2 0 i) (huc n 0 i) =
        spatialJetLp2 μ d w (u₀ i : E → ℝ) (hu₀ i)
          (hK.of_isClosed_subset (isClosed_tsupport _)
            (closure_minimal (fun x hx => by_contra fun hn => hx (hK₀ x hn i)) hK.isClosed)) := by
      have hz : (u n 0 i : E → ℝ) = (u₀ i : E → ℝ) := by rw [(hU n).1]
      congr 1
    simp_rw [he'] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

end Convergence
end
end ExtremalKerr.StationarySymmetricSystem
