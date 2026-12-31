import ExtremalKerr.StationaryLp2System
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Passing from the shrinking-kernel evolution to the unregularized time equation in `L²`. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Matrix
open scoped ContDiff BoundedContinuousFunction Topology InnerProductSpace Pointwise

variable {E B I ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype B] [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [BorelSpace E] [DecidableEq ι] [Fintype J] [IsAddHaarMeasure μ] in
private theorem spatialJetMass_nonnegative (c : StationarySymmetricSystem E ι J)
    (d : B → E) (q : ℕ) (u : E → ι → ℝ) : 0 ≤ c.spatialJetMass μ d q u := by
  apply Finset.sum_nonneg
  intro w _
  apply integral_nonneg
  intro x
  let f := fun j => iterDirectional d w.1 (fun y => u y j) x
  change 0 ≤ matrixPair (c.mass x) f f
  by_cases hz : f = 0
  · simp [hz,matrixPair]
  · exact (c.mass_pos x f hz).le

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype J] in
private theorem integral_spatialJetSquares_le_of_massBound (c : StationarySymmetricSystem E ι J)
    (d : B → E) (q : ℕ) {u : E → ι → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i))
    (huc : ∀ i, HasCompactSupport (fun x => u x i)) {C : ℝ}
    (h : ∀ x, spatialJetSquares d q u x ≤ C *
      ∑ w : BoundedWords B q, c.massDensity (fun y i => iterDirectional d w.1 (fun z => u z i) y) x) :
    (∫ x, spatialJetSquares d q u x ∂μ) ≤ C*c.spatialJetMass μ d q u := by
  have hInt (w : BoundedWords B q) := c.massDensity_integrable μ
    (fun i => iterDirectional_smooth d w.1 (hu i)) (fun i => iterDirectional_hasCompactSupport d w.1 (huc i))
  have h' := integral_mono (integrable_spatialJetSquares μ d q u hu huc)
    ((integrable_finsetSum Finset.univ fun w _ => hInt w).const_mul C) h
  simpa only [integral_const_mul,integral_finsetSum _ (fun w _ => hInt w),spatialJetMass] using h'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] [Fintype J] in
private theorem zero_jet_eq_sum (d : B → E) (f : E → ι → ℝ) (x : E) :
    spatialJetSquares d 0 f x = ∑ i, (f x i)^2 := by
  let w₀ : BoundedWords B 0 := ⟨[],le_rfl⟩
  have huniv : (Finset.univ : Finset (BoundedWords B 0)) = {w₀} := by
    ext w
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Subtype.ext (List.length_eq_zero_iff.mp (Nat.le_zero.mp w.2))
  rw [spatialJetSquares,huniv,Finset.sum_singleton]
  rfl

/-- The mass-weighted limit has a time derivative for every positive time and
satisfies the integral equation starting at time zero. The derivative is
the original spatial operator acting on the limiting first spatial jets. -/
theorem ConstantOutside.mollifiedSequence_Lp2_timeEquation
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (b : Module.Basis I ℝ E) (e : I → B) (he : ∀ a, d (e a) = b a)
    (a : J → B) (ha : ∀ j, d (a j) = c.direction j)
    {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    {k : ℕ → E → ℝ} (hk : ∀ n, ContDiff ℝ ∞ (k n)) (hkc : ∀ n, HasCompactSupport (k n))
    (hrk : ∀ n, tsupport (k n) ⊆ Metric.closedBall 0 (r n))
    (hEven : ∀ n x, k n (-x) = k n x) (hPos : ∀ n x, 0 ≤ k n x)
    (hNorm : ∀ n, (∫ x, k n x ∂μ) = 1)
    {u : ℕ → ℝ → ι → E →ᵇ ℝ} (u₀ : ι → E →ᵇ ℝ) (hInit : ∀ n, u n 0 = u₀)
    (hD : ∀ n t, HasDerivAt (u n) (c.mollifiedGenerator μ (hk n) (hkc n) hS hc (u n t)) t)
    (hu : ∀ n t i, ContDiff ℝ ∞ (u n t i : E → ℝ))
    (huc : ∀ n t i, HasCompactSupport (u n t i : E → ℝ))
    {Q : Set E} (hQ : IsCompact Q) (hz : ∀ n t x, x ∉ Q → ∀ i, u n t i x = 0)
    (v : List B → ι → ℝ → Lp ℝ 2 μ)
    (hv : ∀ w i T, 0 ≤ T → TendstoUniformlyOn
      (fun n t => spatialJetLp2 μ d w (u n t i) (hu n t i) (huc n t i))
      (v w i) atTop (Icc 0 T)) :
    let V (t : ℝ) (i : ι) := c.massLp2 μ hS hc (fun j => v [] j t) i
    let P (t : ℝ) (i : ι) := c.spatialActionLp2 μ hS hc a (fun w j => v w j t) i
    (∀ i t, 0 < t → HasDerivAt (fun s => V s i) (P t i) t) ∧
    (∀ i T, 0 ≤ T → ContinuousOn (fun t => P t i) (Icc 0 T)) ∧
    ∀ i t, 0 ≤ t → V t i - V 0 i = ∫ s in 0..t, P s i := by
  let G (n : ℕ) := c.mollifiedGenerator μ (hk n) (hkc n) hS hc
  let jet (n : ℕ) (t : ℝ) (w : List B) (i : ι) := spatialJetLp2 μ d w (u n t i) (hu n t i) (huc n t i)
  let L : (ι → E →ᵇ ℝ) →L[ℝ] (ι → Lp ℝ 2 μ) :=
    ContinuousLinearMap.pi fun i =>
      (lp2Cutoff μ hQ.measurableSet hQ.measure_lt_top.ne).comp (ContinuousLinearMap.proj i)
  let M := (c.massLp2 μ hS hc).comp L
  let U (n : ℕ) (t : ℝ) (i : ι) := M (u n t) i
  let R (n : ℕ) (t : ℝ) (i : ι) := M (G n (u n t)) i
  let W (n : ℕ) (t : ℝ) (i : ι) := c.spatialActionLp2 μ hS hc a (jet n t) i
  let V (t : ℝ) (i : ι) := c.massLp2 μ hS hc (fun j => v [] j t) i
  let P (t : ℝ) (i : ι) := c.spatialActionLp2 μ hS hc a (fun w j => v w j t) i
  have hTime (n : ℕ) (t : ℝ) (i : ι) : HasDerivAt (fun s => U n s i) (R n t i) t :=
    ((ContinuousLinearMap.proj i).comp M).hasFDerivAt.comp_hasDerivAt t (hD n t)
  have hCont (n : ℕ) : Continuous (u n) :=
    (show Differentiable ℝ (u n) from fun t => (hD n t).differentiableAt).continuous
  have hContR (n : ℕ) (i : ι) : Continuous (fun t => R n t i) :=
    ((ContinuousLinearMap.proj i).comp M).continuous.comp ((G n).continuous.comp (hCont n))
  have hEq (n : ℕ) (t : ℝ) : L (u n t) = jet n t [] := by
    funext i
    apply Lp.ext
    exact (lp2Cutoff_coeFn_of_zero_outside μ hQ.measurableSet hQ.measure_lt_top.ne (u n t i)
      (fun x hx => hz n t x hx i)).trans (spatialJetLp2_coeFn μ d [] (hu n t i) (huc n t i)).symm
  have hU (i : ι) (T : ℝ) (hT : 0 ≤ T) :
      TendstoUniformlyOn (fun n t => U n t i) (fun t => V t i) atTop (Icc 0 T) := by
    have h : TendstoUniformlyOn (fun n t => c.massLp2 μ hS hc (jet n t []) i)
        (fun t => V t i) atTop (Icc 0 T) := by
      unfold V massLp2
      exact lp2Matrix_tendstoUniformlyOn μ _ (fun j => hv [] j T hT) i
    refine h.congr (Eventually.of_forall fun n t _ => ?_)
    change c.massLp2 μ hS hc (jet n t []) i = U n t i
    exact congrArg (fun f => c.massLp2 μ hS hc f i) (hEq n t).symm
  have hW (i : ι) (T : ℝ) (hT : 0 ≤ T) :
      TendstoUniformlyOn (fun n t => W n t i) (fun t => P t i) atTop (Icc 0 T) :=
    spatialActionLp2_tendstoUniformlyOn μ c hS hc a (fun w j => hv w j T hT) i
  have hgQ (n : ℕ) (t : ℝ) (j : ι) (x : E) (hx : x ∉ Q) : G n (u n t) j x = 0 := by
    let ev := (BoundedContinuousFunction.evalCLM ℝ x).comp
      (ContinuousLinearMap.proj j : (ι → E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ))
    have h := ev.hasFDerivAt.comp_hasDerivAt t (hD n t)
    change HasDerivAt (fun s => u n s j x) (G n (u n t) j x) t at h
    rw [show (fun s => u n s j x) = fun _ => 0 from funext fun s => hz n s x hx j] at h
    exact h.unique (hasDerivAt_const t 0)
  let err (n : ℕ) (t : ℝ) (x : E) (i : ι) :=
    (c.mass x *ᵥ fun j => G n (u n t) j x) i -
      c.unitMassSystem.normalizedSpatialAction (fun y j => u n t j y) x i
  have hErr (n : ℕ) (t : ℝ) (i : ι) : ⇑(R n t i - W n t i) =ᵐ[μ] fun x => err n t x i := by
    have hR := c.massLp2_coeFn μ hS hc (L (G n (u n t))) i
    have hL (j : ι) : ⇑(L (G n (u n t)) j) =ᵐ[μ] fun x => G n (u n t) j x :=
      lp2Cutoff_coeFn_of_zero_outside μ hQ.measurableSet hQ.measure_lt_top.ne
        (G n (u n t) j) (fun x hx => hgQ n t j x hx)
    have hW' := c.spatialActionLp2_jet_coeFn μ hS hc d a ha (fun j => u n t j) (hu n t) (huc n t) i
    filter_upwards [Lp.coeFn_sub (R n t i) (W n t i), hR, ae_all_iff.mpr hL, hW']
      with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply]
    change (c.massLp2 μ hS hc (L (G n (u n t))) i) x - W n t i x = _
    rw [h₂,h₄]
    simp only [err,h₃]
  obtain ⟨C,hC,hCons⟩ := hc.mollifiedGenerator_massConsistency μ c hS d b e he a ha 0
  obtain ⟨A,hA,hEnergy⟩ := hc.mollifiedEvolution_jetEnergy μ c hS d a ha 2
  obtain ⟨D,hD₁,hCoercive⟩ := hc.spatialJetSquares_le_mass (B := B) c hS
  let m := c.spatialJetMass μ d 2 (fun x j => u₀ j x)
  have hm : 0 ≤ m := spatialJetMass_nonnegative μ c d 2 _
  have hBound (i : ι) (T : ℝ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖R n t i - W n t i‖^2 ≤ (C*D*Real.exp (A*T)*m)*(r n)^2 := by
    let X (x : E) (j : ι) := u n t j x
    have hProp := hCons (hk n) (hkc n) (hPos n) (hNorm n) (hr₀ n) (hrk n) (u n t) (hu n t) (huc n t)
    change (∫ x, spatialJetSquares d 0 (err n t) x ∂μ) ≤ C*(r n)^2*(∫ x, spatialJetSquares d 2 X x ∂μ)
      at hProp
    have hν : (∫ x, ‖(R n t i - W n t i) x‖^2 ∂μ) ≤ ∫ x, spatialJetSquares d 0 (err n t) x ∂μ := by
      have hInt : Integrable (fun x => spatialJetSquares d 0 (err n t) x) μ := by
        simp only [zero_jet_eq_sum]
        refine integrable_finsetSum _ (fun j _ => ?_)
        let y := R n t j - W n t j
        refine (L2.integrable_inner (𝕜 := ℝ) y y).congr ?_
        filter_upwards [hErr n t j] with x hx
        rw [Real.inner_apply,show y x = err n t x j from hx,pow_two]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hInt ?_
      filter_upwards [hErr n t i] with x hx
      change ‖(R n t i - W n t i) x‖^2 ≤ _
      rw [hx,Real.norm_eq_abs,sq_abs]
      rw [zero_jet_eq_sum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (err n t x j)) (Finset.mem_univ i)
    have hE := integral_spatialJetSquares_le_of_massBound μ c d 2 (hu n t) (huc n t) (hCoercive d 2 X)
    have hnorm : (∫ x, ‖k n x‖ ∂μ) ≤ 1 := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hPos n _)] using (hNorm n).le
    have hE' := hEnergy (hk n) (hkc n) (hEven n) hnorm (hD n) (hu n) hQ (hz n) t ht.1
    have hMt : c.spatialJetMass μ d 2 X ≤ Real.exp (A*T)*m := by
      rw [hInit n] at hE'
      exact hE'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 hA)) hm)
    have hn2 : ‖R n t i - W n t i‖^2 = ∫ x, ‖(R n t i - W n t i) x‖^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x =>
        real_inner_self_eq_norm_sq ((R n t i - W n t i) x))
    rw [hn2]
    exact (hν.trans (hProp.trans (mul_le_mul_of_nonneg_left
      (hE.trans (mul_le_mul_of_nonneg_left hMt (zero_le_one.trans hD₁)))
      (mul_nonneg hC (sq_nonneg _))))).trans_eq (by ring)
  have hR (i : ι) (T : ℝ) (hT : 0 ≤ T) :
      TendstoUniformlyOn (fun n t => R n t i) (fun t => P t i) atTop (Icc 0 T) := by
    have hZero : TendstoUniformlyOn (fun n t => R n t i - W n t i) (fun _ => 0) atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hSmall : Tendsto (fun n => (C*D*Real.exp (A*T)*m)*(r n)^2) atTop (𝓝 0) := by
        simpa using (hr.pow 2).const_mul (C*D*Real.exp (A*T)*m)
      filter_upwards [hSmall.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn t ht
      rw [dist_zero_left]
      have hh := (hBound i T n t ht).trans_lt hn
      exact lt_of_not_ge fun h => hh.not_ge (pow_le_pow_left₀ hε.le h 2)
    have hF : ((fun n t => R n t i - W n t i) + (fun n t => W n t i)) = (fun n t => R n t i) :=
      funext fun n => funext fun t => sub_add_cancel _ _
    have hf : ((fun _ : ℝ => (0 : Lp ℝ 2 μ)) + (fun t => P t i)) = (fun t => P t i) :=
      funext fun t => zero_add _
    simpa only [hF,hf] using hZero.add (hW i T hT)
  have hDiff (i : ι) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => V s i) (P t i) t := by
    have hSub : Ioo 0 (t+1) ⊆ Icc 0 (t+1) := Ioo_subset_Icc_self
    have hT : 0 ≤ t+1 := by linarith
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ((hR i (t+1) hT).mono hSub)
      (Eventually.of_forall fun n s _ => hTime n s i)
      (fun s hs => (hU i (t+1) hT).tendsto_at (hSub hs)) ⟨ht,by linarith⟩
  have hContP (i : ι) (T : ℝ) (hT : 0 ≤ T) : ContinuousOn (fun t => P t i) (Icc 0 T) :=
    (hR i T hT).continuousOn (Eventually.of_forall fun n => (hContR n i).continuousOn).frequently
  refine ⟨hDiff,hContP,fun i t ht => ?_⟩
  have hContV := (hU i t ht).continuousOn
    (Eventually.of_forall fun n => (continuous_iff_continuousAt.mpr fun s => (hTime n s i).continuousAt).continuousOn).frequently
  have hInt : IntervalIntegrable (fun s => P s i) volume 0 t :=
    (by simpa only [uIcc_of_le ht] using hContP i t ht : ContinuousOn (fun s => P s i) (uIcc 0 t)).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hContV
    (fun s hs => hDiff i s hs.1) hInt).symm

/-- Compact smooth data give an all-future square-integrable evolution for the
cutoff system, including its initial values, spatial weak derivatives and
the time equation with the original mass and spatial coefficients. -/
theorem ConstantOutside.exists_Lp2_evolution
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (b : Module.Basis I ℝ E) (e : I → B) (he : ∀ a, d (e a) = b a)
    (a : J → B) (ha : ∀ j, d (a j) = c.direction j)
    (u₀ : ι → E →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : E → ℝ))
    {K : Set E} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    let h₀c (i : ι) : HasCompactSupport (u₀ i : E → ℝ) :=
      hK.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by_contra fun hn => hx (hK₀ x hn i)) hK.isClosed)
    ∃ v : List B → ι → ℝ → Lp ℝ 2 μ,
      let V (t : ℝ) (i : ι) := c.massLp2 μ hS hc (fun j => v [] j t) i
      let P (t : ℝ) (i : ι) := c.spatialActionLp2 μ hS hc a (fun w j => v w j t) i
      (∀ w i, v w i 0 = spatialJetLp2 μ d w (u₀ i) (hu₀ i) (h₀c i)) ∧
      (∀ w i T, 0 ≤ T → ContinuousOn (v w i) (Icc 0 T)) ∧
      (∀ w j i t, 0 ≤ t → ∀ (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ),
        ⟪v w i t,compactScalarLp2 μ (directional (d j) ψ)
          (directional_smooth hψ (d j)).continuous (hψc.fderiv_apply ℝ (d j))⟫_ℝ =
          -⟪v (j::w) i t,compactScalarLp2 μ ψ hψ.continuous hψc⟫_ℝ) ∧
      (∀ i t, 0 < t → HasDerivAt (fun s => V s i) (P t i) t) ∧
      (∀ i T, 0 ≤ T → ContinuousOn (fun t => P t i) (Icc 0 T)) ∧
      ∀ i t, 0 ≤ t → V t i - V 0 i = ∫ s in 0..t, P s i := by
  obtain ⟨k,hk,hkc,u,hu,huc,v,hKernel,hU,hQ,hQ₀,hv,hvCont,hv₀⟩ :=
    hc.exists_mollifiedSequence_jetLp2_limit μ c hS d b e he a ha u₀ hu₀ hK hK₀
  let r (n : ℕ) := ((n : ℝ)+1)⁻¹
  have hr : Tendsto r atTop (𝓝 (0 : ℝ)) := by
    have h' : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp h'
  have hTime := hc.mollifiedSequence_Lp2_timeEquation μ c hS d b e he a ha
    (r := r) (fun n => by unfold r; positivity) hr hk hkc
    (fun n => (hKernel n).1.le) (fun n => (hKernel n).2.1)
    (fun n => (hKernel n).2.2.1) (fun n => (hKernel n).2.2.2) u₀ (fun n => (hU n).1)
    (fun n => (hU n).2) hu huc hQ hQ₀ v hv
  refine ⟨v,hv₀,hvCont,?_,hTime⟩
  intro w j i t ht ψ hψ hψc
  exact spatialJetLp2_limit_weakDerivative μ (fun n s => hu n s i) (fun n s => huc n s i)
    d (fun q => v q i) (fun q T => hv q i T) w j ht hψ hψc

end
end ExtremalKerr.StationarySymmetricSystem
