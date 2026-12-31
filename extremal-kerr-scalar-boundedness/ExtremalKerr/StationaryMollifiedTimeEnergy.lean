import ExtremalKerr.StationaryMollifiedEnergy
import ExtremalKerr.FiniteMassEvolution

/-! The energy estimate for the constructed regularized evolution. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [Fintype J] in
/-- The integrated mass energy of a differentiable curve of compact
states is absolutely continuous, with derivative given by the integrated
quadratic power. -/
theorem compactMassEnergy_timeData (c : StationarySymmetricSystem E ι J)
    {Q : Set E} (hQ : IsCompact Q) {u du : ℝ → ι → E →ᵇ ℝ}
    (hD : ∀ t, HasDerivAt u (du t) t) (hdu : Continuous du)
    (hQ₀ : ∀ t x, x ∉ Q → ∀ i, u t i x = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    let en (s : ℝ) := ∫ x, c.massDensity (fun y i => u s i y) x ∂μ
    let rate (s : ℝ) := ∫ x, 2*matrixPair (c.mass x) (fun i => u s i x) (fun i => du s i x) ∂μ
    AbsolutelyContinuousOnInterval en 0 T ∧
      (∀ᵐ s, s ∈ Icc 0 T → HasDerivAt en (rate s) s) := by
  let t := T
  have ht : 0 ≤ t := hT
  let U (z : ℝ × E) (i : ι) := u z.1 i z.2
  let W (z : ℝ × E) (i : ι) := du z.1 i z.2
  let e (z : ℝ × E) := matrixPair (c.mass z.2) (U z) (U z)
  let p (z : ℝ × E) := 2*matrixPair (c.mass z.2) (U z) (W z)
  have hu : Continuous u := (show Differentiable ℝ u from fun t => (hD t).differentiableAt).continuous
  have hU (i : ι) : Continuous (fun z => U z i) :=
    continuous_eval.comp (((continuous_apply i).comp (hu.comp continuous_fst)).prodMk continuous_snd)
  have hW (i : ι) : Continuous (fun z => W z i) :=
    continuous_eval.comp (((continuous_apply i).comp (hdu.comp continuous_fst)).prodMk continuous_snd)
  have hMass (i j : ι) : Continuous (fun z : ℝ × E => c.mass z.2 i j) :=
    (c.mass_smooth i j).continuous.comp continuous_snd
  have hE : Continuous e := matrixPair_continuous hMass hU hU
  have hP : Continuous p := (matrixPair_continuous hMass hU hW).const_mul 2
  have hzE (s : ℝ) (x : E) (hx : x ∉ Q) : e (s,x) = 0 := by simp [e,U,hQ₀ s x hx,matrixPair]
  have hzP (s : ℝ) (x : E) (hx : x ∉ Q) : p (s,x) = 0 := by simp [p,U,hQ₀ s x hx,matrixPair]
  have hEi : Integrable (fun x => e (0,x)) μ := by
    apply (hE.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    exact hQ.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun hn => hx (hzE 0 x hn)) hQ.isClosed)
  have hd (s : ℝ) (x : E) : HasDerivAt (fun t => e (t,x)) (p (s,x)) s := by
    have hs (i : ι) : HasDerivAt (fun t => U (t,x) i) (W (s,x) i) s := by
      let ev := (BoundedContinuousFunction.evalCLM ℝ x).comp
        (ContinuousLinearMap.proj i : (ι → E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ))
      exact ev.hasFDerivAt.comp_hasDerivAt s (hD s)
    have hM : (c.mass x).IsSymm := by ext i j; exact c.mass_symm x j i
    simpa only [e,p,massMatrixEnergy,matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
      using hasDerivAt_massMatrixEnergy hM (hasDerivAt_pi.mpr hs)
  have hPi : Integrable p ((volume.restrict (Ioc 0 t)).prod μ) := by
    have hs : Function.support p ⊆ univ ×ˢ Q := by
      intro z hz
      exact ⟨mem_univ _,by_contra fun hn => hz (hzP z.1 z.2 hn)⟩
    apply (integrableOn_iff_integrable_of_support_subset hs).mp
    have hIc : IntegrableOn p (Icc (0 : ℝ) t ×ˢ Q) (volume.prod μ) :=
      hP.continuousOn.integrableOn_compact (isCompact_Icc.prod hQ)
    change Integrable p (((volume.restrict (Ioc 0 t)).prod μ).restrict (univ ×ˢ Q))
    rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.prod_restrict]
    exact hIc.mono_set (Set.prod_mono (fun _ hs => ⟨hs.1.le,hs.2⟩) Subset.rfl)
  have hpoint (s : ℝ) (_ : s ∈ Icc 0 t) : ∀ᵐ x ∂μ, e (s,x) = e (0,x)+∫ q in 0..s, p (q,x) := by
    refine .of_forall fun x => ?_
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a x)
      ((hP.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s)
    linarith only [h]
  obtain ⟨_,hAC,hDer⟩ := spatialIntegral_timePrimitive μ ht hEi hPi hpoint
  exact ⟨hAC,hDer⟩

/-- The regularized evolution from smooth compact data has a
zeroth-order mass energy estimate independent of the even kernel
when its integral norm is at most one. -/
theorem ConstantOutside.exists_mollifiedEvolution_energy
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k),
      (∀ x, k (-x) = k x) → (∫ x, ‖k x‖ ∂μ) ≤ 1 →
      ∀ (u₀ : ι → E →ᵇ ℝ), (∀ i, ContDiff ℝ ∞ (u₀ i : E → ℝ)) →
      ∀ K : Set E, IsCompact K → (∀ x ∉ K, ∀ i, u₀ i x = 0) →
      ∃ u : ℝ → ι → E →ᵇ ℝ, u 0 = u₀ ∧
        (∀ t, HasDerivAt u (c.mollifiedGenerator μ hk hkc hS hc (u t)) t) ∧
        (∀ t i, ContDiff ℝ ∞ (u t i : E → ℝ)) ∧
        ∀ t ≥ 0,
          (∫ x, c.massDensity (fun y i => u t i y) x ∂μ) ≤
            Real.exp (A*t)*(∫ x, c.massDensity (fun y i => u₀ i y) x ∂μ) := by
  obtain ⟨A,hA,hSpatial⟩ := hc.mollifiedSpatialEnergy μ c hS
  refine ⟨2*A,mul_nonneg (by norm_num) hA,?_⟩
  intro k hk hkc he hNorm u₀ hu₀ K hK hK₀
  obtain ⟨u,hInit,hD⟩ := c.exists_mollifiedEvolution μ hk hkc hS hc u₀
  obtain ⟨Q,hQ,hSmooth,hQ₀⟩ := c.mollifiedEvolution_smooth_support μ hk hkc hS hc hD hK
    (by simpa only [hInit] using hK₀) (by simpa only [hInit] using hu₀)
  refine ⟨u,hInit,hD,hSmooth,?_⟩
  let G := c.mollifiedGenerator μ hk hkc hS hc
  intro t ht
  have hCont : Continuous u := (show Differentiable ℝ u from fun s => (hD s).differentiableAt).continuous
  obtain ⟨hAC,hDer⟩ := c.compactMassEnergy_timeData μ hQ hD (G.continuous.comp hCont) hQ₀ ht
  let en (s : ℝ) := ∫ x, c.massDensity (fun y i => u s i y) x ∂μ
  let p (z : ℝ × E) := 2*matrixPair (c.mass z.2) (fun i => u z.1 i z.2) (fun i => G (u z.1) i z.2)
  have hEnergy (s : ℝ) : (∫ x, p (s,x) ∂μ) ≤ (2*A)*en s := by
    have hs (i : ι) : HasCompactSupport (u s i : E → ℝ) :=
      hQ.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by_contra fun hn => hx (hQ₀ s x hn i)) hQ.isClosed)
    have hB := hSpatial hk hkc he hNorm (u s) hs
    change (∫ x, 2*matrixPair (c.mass x) (fun i => u s i x) (fun i => G (u s) i x) ∂μ) ≤ (2*A)*en s
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have hFinal := energy_le_exp_integral_of_ae_deriv_le (C := 2*A) ht (mul_nonneg (by norm_num) hA)
    hAC (intervalIntegrable_const (c := (0 : ℝ))) (by
      filter_upwards [hDer] with s hds hs
      refine ⟨le_rfl,?_⟩
      rw [(hds hs).deriv,add_zero]
      exact hEnergy s)
    (right_mem_Icc.mpr ht)
  simpa only [en,hInit,intervalIntegral.integral_zero,add_zero] using hFinal

end
end ExtremalKerr.StationarySymmetricSystem
