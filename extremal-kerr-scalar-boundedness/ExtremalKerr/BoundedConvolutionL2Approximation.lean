import ExtremalKerr.BoundedConvolutionJets
import Mathlib.MeasureTheory.Integral.Prod

/-! Quantitative approximation by compact normalized kernels in spatial
squared integral norm. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff BoundedContinuousFunction

private theorem integral_sq_le_weighted_integral_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {k f : X → ℝ} (h₀ : ∀ z, 0 ≤ k z) (h₁ : (∫ z, k z ∂μ) = 1)
    (hk : Integrable k μ) (hf : Integrable (fun z => k z*f z) μ)
    (hf₂ : Integrable (fun z => k z*(f z)^2) μ) :
    (∫ z, k z*f z ∂μ)^2 ≤ ∫ z, k z*(f z)^2 ∂μ := by
  let m := ∫ z, k z*f z ∂μ
  have hEq (z : X) : k z*(f z-m)^2 =
      (k z*(f z)^2-2*m*(k z*f z))+m^2*k z := by ring
  have hh : 0 ≤ ∫ z, k z*(f z-m)^2 ∂μ := integral_nonneg fun z => mul_nonneg (h₀ z) (sq_nonneg _)
  simp_rw [hEq] at hh
  have hi₁ : (∫ z, k z*(f z)^2 - 2*m*(k z*f z) ∂μ) =
      (∫ z, k z*(f z)^2 ∂μ) - ∫ z, 2*m*(k z*f z) ∂μ :=
    integral_sub hf₂ (hf.const_mul (2*m))
  have hi₂ : (∫ z, k z*(f z)^2 - 2*m*(k z*f z) + m^2*k z ∂μ) =
      (∫ z, k z*(f z)^2 - 2*m*(k z*f z) ∂μ) + ∫ z, m^2*k z ∂μ :=
    integral_add (hf₂.sub (hf.const_mul (2*m))) (hk.const_mul (m^2))
  rw [hi₂,hi₁,integral_const_mul (2*m),integral_const_mul (m^2),h₁] at hh
  change 0 ≤ (∫ z, k z*(f z)^2 ∂μ) - 2*m*m + m^2*1 at hh
  nlinarith only [hh]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

local instance : IsNegInvariant μ := vectorHaar_isNegInvariant μ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_sq_of_compact {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun x => (g x)^2) μ :=
  (hg.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two,Pi.mul_apply] using hgc.mul_right (f' := g))

set_option maxHeartbeats 800000 in
/-- Translation by `a` costs at most its length times the squared
integral norm of the spatial derivative, with both sides squared. -/
theorem integral_sq_translation_sub_le {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (a : E) :
    (∫ x, (u (x+a)-u x)^2 ∂μ) ≤ ‖a‖^2 * ∫ x, ‖fderiv ℝ u x‖^2 ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let q (x : E) := ‖fderiv ℝ u x‖^2
  let Q (s : ℝ) (x : E) := q (x+s • a)
  have hq : Continuous q := (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hqi : Integrable q μ := integrable_sq_of_compact μ
    (hu.continuous_fderiv one_ne_zero).norm (huc.fderiv ℝ).norm
  have hQ : Continuous (fun z : ℝ × E => Q z.1 z.2) :=
    hq.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hν : (∫ _ : ℝ, (1 : ℝ) ∂ν) = 1 := by simp [ν]
  have hI : Integrable (fun z : ℝ × E => Q z.1 z.2) (ν.prod μ) := by
    apply (integrable_prod_iff hQ.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun s => hqi.comp_add_right (s • a),?_⟩
    have hEq (s : ℝ) : (∫ x, ‖Q s x‖ ∂μ) = ∫ x, q x ∂μ := by
      have he (x : E) : ‖Q s x‖ = q (x+s • a) := abs_of_nonneg (sq_nonneg _)
      simp_rw [he]
      exact integral_add_right_eq_self (μ := μ) q (s • a)
    exact (integrable_const _).congr (.of_forall fun s => (hEq s).symm)
  have hPt (x : E) :
      (u (x+a)-u x)^2 ≤ ‖a‖^2 * ∫ s, Q s x ∂ν := by
    let f (s : ℝ) := fderiv ℝ u (x+s • a) a
    have hf : Continuous f :=
      ((hu.continuous_fderiv one_ne_zero).comp (continuous_const.add
        (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hfI : Integrable f ν := hf.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      (fun _ ht => ⟨ht.1.le,ht.2⟩)
    have hfI₂ : Integrable (fun s => (f s)^2) ν := (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
      |>.mono_set (fun _ ht => ⟨ht.1.le,ht.2⟩)
    have hft : (∫ s, f s ∂ν) = u (x+a)-u x := by
      have hd (s : ℝ) : HasDerivAt (fun t : ℝ => u (x+t • a)) (f s) s := by
        have hs : HasDerivAt (fun t : ℝ => x+t • a) a s := by
          simpa only [id,zero_add,one_smul] using
            (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const a)
        exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hs
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simpa only [one_smul,zero_smul,add_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hf.intervalIntegrable 0 1)
    have hbound (s : ℝ) : (f s)^2 ≤ ‖a‖^2*Q s x := by
      have h := pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ u (x+s • a)).le_opNorm a) 2
      rw [mul_pow,Real.norm_eq_abs,sq_abs,mul_comm] at h
      exact h
    rw [← hft]
    have hfC : (∫ s, f s ∂ν)^2 ≤ ∫ s, (f s)^2 ∂ν := by
      simpa only [one_mul] using
        integral_sq_le_weighted_integral_sq ν (k := fun _ => 1) (f := f) (fun _ => zero_le_one) hν
          (integrable_const _) (by simpa only [one_mul] using hfI) (by simpa only [one_mul] using hfI₂)
    rw [← integral_const_mul]
    apply hfC.trans (integral_mono hfI₂ _ hbound)
    have hQc : Continuous (fun s : ℝ => Q s x) :=
      hq.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact ((hQc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (fun _ ht => ⟨ht.1.le,ht.2⟩)).const_mul _
  have ht : HasCompactSupport (fun x => u (x+a)-u x) := (huc.comp_homeomorph (Homeomorph.addRight a)).sub huc
  have hti := integrable_sq_of_compact μ (hu.continuous.comp (continuous_id.add continuous_const) |>.sub hu.continuous) ht
  have hI' := hI.integral_prod_right
  have hh := integral_mono hti (hI'.const_mul (‖a‖^2)) hPt
  rw [integral_const_mul,← integral_prod_symm _ hI,integral_prod _ hI] at hh
  have hEq (s : ℝ) : (∫ x, Q s x ∂μ) = ∫ x, q x ∂μ := integral_add_right_eq_self (μ := μ) q (s • a)
  simp_rw [hEq] at hh
  have hConst : (∫ _ : ℝ, (∫ x, q x ∂μ) ∂ν) = ∫ x, q x ∂μ := by
    simpa only [one_mul,hν] using
      (integral_mul_const (μ := ν) (∫ x, q x ∂μ) (fun _ => (1 : ℝ)))
  rwa [hConst] at hh

/-- A nonnegative normalized kernel supported in a ball of radius
`ε` approximates the identity in squared integral norm, with error
at most `ε²` times the corresponding spatial derivative integral. -/
theorem boundedConvolution_integral_sq_sub_le {k : E → ℝ}
    (hk : Continuous k) (hkc : HasCompactSupport k) (hk₀ : ∀ z, 0 ≤ k z)
    (hk₁ : (∫ z, k z ∂μ) = 1) {ε : ℝ} (_hε : 0 ≤ ε)
    (hkr : tsupport k ⊆ Metric.closedBall 0 ε)
    (u : E →ᵇ ℝ) (hu : ContDiff ℝ 1 (u : E → ℝ)) (huc : HasCompactSupport (u : E → ℝ)) :
    (∫ x, (boundedConvolution μ hk hkc u x-u x)^2 ∂μ) ≤ ε^2 * ∫ x, ‖fderiv ℝ (u : E → ℝ) x‖^2 ∂μ := by
  let q (x : E) := ‖fderiv ℝ (u : E → ℝ) x‖^2
  let Q (z x : E) := k z*(u (x-z)-u x)^2
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport hkc
  have hQ : Continuous (fun zx : E × E => Q zx.1 zx.2) :=
    (hk.comp continuous_fst).mul (((u.continuous.comp (continuous_snd.sub continuous_fst)).sub
      (u.continuous.comp continuous_snd)).pow 2)
  have htr (z : E) : (∫ x, (u (x-z)-u x)^2 ∂μ) ≤ ‖z‖^2 * ∫ x, q x ∂μ := by
    simpa only [sub_eq_add_neg,norm_neg,q] using integral_sq_translation_sub_le μ hu huc (-z)
  have hQi (z : E) : Integrable (Q z) μ := by
    have hs : HasCompactSupport (fun x => u (x-z)-u x) := by
      have h := (huc.comp_homeomorph (Homeomorph.addRight (-z))).sub huc
      change HasCompactSupport (fun x => u (x + -z)-u x) at h
      simpa only [← sub_eq_add_neg] using h
    have hc : Continuous (fun x => u (x-z)-u x) :=
      (u.continuous.comp (continuous_id.sub continuous_const)).sub u.continuous
    exact (integrable_sq_of_compact μ hc hs).const_mul _
  have hI : Integrable (fun zx : E × E => Q zx.1 zx.2) (μ.prod μ) := by
    apply (integrable_prod_iff hQ.aestronglyMeasurable).mpr
    refine ⟨.of_forall hQi,?_⟩
    have hBound : Integrable (fun z => k z*(‖z‖^2*(∫ x, q x ∂μ))) μ :=
      (hk.mul ((continuous_norm.pow 2).mul continuous_const)).integrable_of_hasCompactSupport hkc.mul_right
    apply hBound.mono' (hQ.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    refine .of_forall fun z => ?_
    have hnon (x : E) : 0 ≤ Q z x := mul_nonneg (hk₀ z) (sq_nonneg _)
    have he (x : E) : ‖Q z x‖ = Q z x := abs_of_nonneg (hnon x)
    change ‖(∫ x, ‖Q z x‖ ∂μ)‖ ≤ _
    simp_rw [he]
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hnon)]
    change (∫ x, k z*(u (x-z)-u x)^2 ∂μ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (htr z) (hk₀ z)
  have hAvg (x : E) : boundedConvolution μ hk hkc u x-u x = ∫ z, k z*(u (x-z)-u x) ∂μ := by
    have hLaw : (∫ y, u y*k (x-y) ∂μ) = ∫ z, k z*u (x-z) ∂μ := by
      have h := integral_sub_left_eq_self (fun y => u y*k (x-y)) μ x
      simpa only [sub_sub_cancel,mul_comm] using h.symm
    have hfu : Integrable (fun z => k z*u (x-z)) μ :=
      (hk.mul (u.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hkc.mul_right
    simp_rw [mul_sub]
    rw [integral_sub hfu (hki.mul_const (u x)),integral_mul_const,hk₁,one_mul,boundedConvolution_apply,hLaw]
  have hPt (x : E) : (boundedConvolution μ hk hkc u x-u x)^2 ≤ ∫ z, Q z x ∂μ := by
    have hc : Continuous (fun z => u (x-z)-u x) :=
      (u.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
    have h1 : Integrable (fun z => k z*(u (x-z)-u x)) μ :=
      (hk.mul hc).integrable_of_hasCompactSupport hkc.mul_right
    have h2 : Integrable (fun z => k z*(u (x-z)-u x)^2) μ :=
      (hk.mul (hc.pow 2)).integrable_of_hasCompactSupport hkc.mul_right
    rw [hAvg x]
    exact integral_sq_le_weighted_integral_sq μ hk₀ hk₁ hki h1 h2
  have hE := integrable_sq_of_compact μ ((boundedConvolution μ hk hkc u).continuous.sub u.continuous)
    ((boundedConvolution_hasCompactSupport μ hk hkc u huc).sub huc)
  have hh := integral_mono hE hI.integral_prod_right hPt
  rw [← integral_prod_symm _ hI,integral_prod _ hI] at hh
  refine hh.trans ?_
  have hcmp (z : E) : (∫ x, Q z x ∂μ) ≤ k z*(ε^2*(∫ x, q x ∂μ)) := by
    by_cases hz : z ∈ tsupport k
    · unfold Q
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((htr z).trans ?_) (hk₀ z)
      have hr : ‖z‖ ≤ ε := by simpa only [Metric.mem_closedBall,dist_zero_right] using hkr hz
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2)
        (integral_nonneg fun _ => sq_nonneg _)
    · simp [Q,image_eq_zero_of_notMem_tsupport hz]
  have hb := integral_mono hI.integral_prod_left (hki.mul_const _) hcmp
  rwa [integral_mul_const,hk₁,one_mul] at hb

end
end ExtremalKerr
