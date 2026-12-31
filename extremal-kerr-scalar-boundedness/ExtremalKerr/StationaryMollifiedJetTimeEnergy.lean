import ExtremalKerr.StationaryMollifiedJetSpatialEnergy
import ExtremalKerr.StationaryMollifiedTimeEnergy
import ExtremalKerr.StationarySystemTimeEnergy

/-! Uniform finite-time energy bounds for the full regularized jet. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff BoundedContinuousFunction Pointwise

variable {E B ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- The energy through an arbitrary finite spatial order is bounded by
its initial value times an exponential. The exponent is independent
of the kernel when it is even and has integral norm at most one. -/
theorem ConstantOutside.mollifiedEvolution_jetEnergy
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (a : J → B) (ha : ∀ j, d (a j) = c.direction j) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k),
        (∀ x, k (-x) = k x) → (∫ x, ‖k x‖ ∂μ) ≤ 1 →
        ∀ {u : ℝ → ι → E →ᵇ ℝ},
          (∀ t, HasDerivAt u (c.mollifiedGenerator μ hk hkc hS hc (u t)) t) →
          (∀ t i, ContDiff ℝ ∞ (u t i : E → ℝ)) →
          ∀ {Q : Set E}, IsCompact Q → (∀ t x, x ∉ Q → ∀ i, u t i x = 0) →
          ∀ t ≥ 0, c.spatialJetMass μ d n (fun y i => u t i y) ≤
            Real.exp (A*t)*c.spatialJetMass μ d n (fun y i => u 0 i y) := by
  obtain ⟨A,hA,hSpatial⟩ := hc.mollifiedJetSpatialEnergy μ c hS d a ha n
  refine ⟨A,hA,?_⟩
  intro k hk hkc he hn u hD hSmooth Q hQ hQ₀ t ht
  have hu : Continuous u := (show Differentiable ℝ u from fun t => (hD t).differentiableAt).continuous
  have huc (s : ℝ) (i : ι) : HasCompactSupport (u s i : E → ℝ) :=
    hQ.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun hn => hx (hQ₀ s x hn i)) hQ.isClosed)
  choose v dv hVd hV hDV using fun w : BoundedWords B n =>
    c.exists_mollifiedEvolution_jet μ hk hkc hS hc d w.1 hD (hSmooth 0) (huc 0)
  choose G hG using fun w : BoundedWords B n =>
    c.exists_mollifiedGenerator_jetOperator μ hk hkc hS hc d w.1
  have hDVcont (w : BoundedWords B n) : Continuous (dv w) := by
    have heq : dv w = fun s => G w (u s) := by
      funext s i
      ext x
      rw [hDV w s i x,hG w (u s) x i]
    rw [heq]
    exact (G w).continuous.comp hu
  have hVQ (w : BoundedWords B n) (s : ℝ) (x : E) (hx : x ∉ Q) (i : ι) :
      v w s i x = 0 := by
    rw [hV w s i x]
    exact iterDirectional_zero_outside d w.1 hQ.isClosed (fun y hy => hQ₀ s y hy i) x hx
  let en (w : BoundedWords B n) (s : ℝ) := ∫ x, c.massDensity (fun y i => v w s i y) x ∂μ
  let rate (w : BoundedWords B n) (s : ℝ) :=
    ∫ x, 2*matrixPair (c.mass x) (fun i => v w s i x) (fun i => dv w s i x) ∂μ
  have hTime (w : BoundedWords B n) := c.compactMassEnergy_timeData μ hQ (hVd w) (hDVcont w) (hVQ w) ht
  have hAC : AbsolutelyContinuousOnInterval (fun s => ∑ w, en w s) 0 t :=
    ac_finset_sum Finset.univ fun w _ => (hTime w).1
  have hd : ∀ᵐ s, ∀ w, s ∈ Icc 0 t → HasDerivAt (en w) (rate w s) s :=
    ae_all_iff.mpr fun w => (hTime w).2
  have hEn (s : ℝ) : (∑ w, en w s) = c.spatialJetMass μ d n (fun y i => u s i y) := by
    simp only [en,spatialJetMass,massDensity,matrixPair,hV]
  have hRates (s : ℝ) : (∑ w, rate w s) ≤ A*(∑ w, en w s) := by
    have h := hSpatial hk hkc he hn (u s) (hSmooth s) (huc s)
    simpa only [rate,hV,hDV,hEn] using h
  have hFinal := energy_le_exp_integral_of_ae_deriv_le (C := A) ht hA hAC
    (intervalIntegrable_const (c := (0 : ℝ))) (by
      filter_upwards [hd] with s hs hs'
      have hder : HasDerivAt (fun s => ∑ w, en w s) (∑ w, rate w s) s :=
        HasDerivAt.fun_sum fun w _ => hs w hs'
      exact ⟨le_rfl,by rw [hder.deriv,add_zero]; exact hRates s⟩)
    (right_mem_Icc.mpr ht)
  simpa only [hEn,intervalIntegral.integral_zero,add_zero] using hFinal

/-- The support of a regularized trajectory is contained in the union
of the initial support and the sum of the coefficient and kernel supports. -/
theorem mollifiedEvolution_zero_outside (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    {u : ℝ → ι → E →ᵇ ℝ} (hu : ∀ t, HasDerivAt u (c.mollifiedGenerator μ hk hkc hS hc (u t)) t)
    {K : Set E} (hK₀ : ∀ x ∉ K, ∀ i, u 0 i x = 0)
    (t : ℝ) (x : E) (hx : x ∉ K ∪ (S + tsupport k)) (i : ι) : u t i x = 0 := by
  let ev := (BoundedContinuousFunction.evalCLM ℝ x).comp
    (ContinuousLinearMap.proj i : (ι → E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ))
  have h (s : ℝ) : HasDerivAt (fun t => u t i x) 0 s := by
    have hc' := ev.hasFDerivAt.comp_hasDerivAt s (hu s)
    change HasDerivAt (fun t => u t i x) (c.mollifiedGenerator μ hk hkc hS hc (u s) i x) s at hc'
    rwa [c.mollifiedGenerator_zero_outside μ hk hkc hS hc (u s) x (fun hz => hx (Or.inr hz)) i] at hc'
  exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0).trans
    (hK₀ x (fun hz => hx (Or.inl hz)) i)

/-- Regularized trajectories from smooth compact initial data have
uniform mass bounds through any specified spatial order. -/
theorem ConstantOutside.exists_mollifiedEvolution_jetEnergy
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (a : J → B) (ha : ∀ j, d (a j) = c.direction j) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k),
        (∀ x, k (-x) = k x) → (∫ x, ‖k x‖ ∂μ) ≤ 1 →
        ∀ (u₀ : ι → E →ᵇ ℝ), (∀ i, ContDiff ℝ ∞ (u₀ i : E → ℝ)) →
          ∀ {K : Set E}, IsCompact K → (∀ x ∉ K, ∀ i, u₀ i x = 0) →
          ∃ u : ℝ → ι → E →ᵇ ℝ,
            u 0 = u₀ ∧
            (∀ t, HasDerivAt u (c.mollifiedGenerator μ hk hkc hS hc (u t)) t) ∧
            (∀ t i, ContDiff ℝ ∞ (u t i : E → ℝ)) ∧
            (∀ t x, x ∉ K ∪ (S + tsupport k) → ∀ i, u t i x = 0) ∧
            ∀ t ≥ 0, c.spatialJetMass μ d n (fun y i => u t i y) ≤
              Real.exp (A*t)*c.spatialJetMass μ d n (fun y i => u₀ i y) := by
  obtain ⟨A,hA,hEnergy⟩ := hc.mollifiedEvolution_jetEnergy μ c hS d a ha n
  refine ⟨A,hA,?_⟩
  intro k hk hkc he hn u₀ hSmooth₀ K hK hK₀
  obtain ⟨u,hInit,hD⟩ := c.exists_mollifiedEvolution μ hk hkc hS hc u₀
  obtain ⟨Q,hQ,hSmooth,hQ₀⟩ := c.mollifiedEvolution_smooth_support μ hk hkc hS hc hD hK
    (by simpa only [hInit] using hK₀) (by simpa only [hInit] using hSmooth₀)
  refine ⟨u,hInit,hD,hSmooth,?_,?_⟩
  · exact c.mollifiedEvolution_zero_outside μ hS hc hk hkc hD (by simpa only [hInit] using hK₀)
  · simpa only [hInit] using hEnergy hk hkc he hn hD hSmooth hQ hQ₀

end
end ExtremalKerr.StationarySymmetricSystem
