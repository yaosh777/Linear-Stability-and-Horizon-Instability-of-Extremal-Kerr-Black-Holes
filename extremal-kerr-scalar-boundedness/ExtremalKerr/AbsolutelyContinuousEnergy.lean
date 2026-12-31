import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Prod

/-! The integrating-factor estimate for absolutely continuous
energies with integrable forcing. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- An almost-everywhere energy inequality bounds the energy by its
initial value and the time integral of the forcing. -/
theorem energy_le_exp_integral_of_ae_deriv_le {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {energy source : ℝ → ℝ} (hE : AbsolutelyContinuousOnInterval energy 0 T)
    (hS : IntervalIntegrable source volume 0 T)
    (h : ∀ᵐ s, s ∈ Icc 0 T → 0 ≤ source s ∧ deriv energy s ≤ C*energy s+source s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy t ≤ Real.exp (C*t)*(energy 0+∫ s in 0..t, source s) := by
  let q (s : ℝ) := Real.exp (-C*s)
  let W (s : ℝ) := q s*energy s
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have hE' := hE.mono hsub
  have hqD (s : ℝ) : HasDerivAt q (q s*(-C)) s :=
    by simpa only [q,mul_one] using ((hasDerivAt_id' s).const_mul (-C)).exp
  have hqc : ContDiff ℝ 1 q := by
    unfold q
    fun_prop
  obtain ⟨L,hL⟩ := hqc.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) t) isCompact_Icc
  have hq : AbsolutelyContinuousOnInterval q 0 t := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rwa [uIcc_of_le ht.1]
  have hW : AbsolutelyContinuousOnInterval W 0 t := hq.fun_mul hE'
  have hh : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv W s ≤ source s := by
    filter_upwards [ae_restrict_of_ae h,ae_restrict_of_ae hE'.ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc] with s hs hdiff hs'
    have hst : s ∈ Icc 0 T := ⟨hs'.1,hs'.2.trans ht.2⟩
    have hd := (hqD s).mul ((hdiff (Icc_subset_uIcc hs')).hasDerivAt)
    have he : deriv W s = q s*(deriv energy s-C*energy s) := by
      rw [show deriv W s = _ from hd.deriv]
      ring
    rw [he]
    have hqpos : 0 ≤ q s := (Real.exp_pos _).le
    have hqle : q s ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hC hs'.1))
    exact (mul_le_mul_of_nonneg_left (by linarith only [(hs hst).2]) hqpos).trans
      (mul_le_of_le_one_left (hs hst).1 hqle)
  have hInt := intervalIntegral.integral_mono_ae_restrict ht.1 hW.intervalIntegrable_deriv
    (hS.mono_set hsub) hh
  rw [hW.integral_deriv_eq_sub] at hInt
  have hW₀ : W 0 = energy 0 := by simp [W,q]
  have hWt : W t = energy t/Real.exp (C*t) := by
    dsimp only [W,q]
    rw [neg_mul,Real.exp_neg,div_eq_mul_inv,mul_comm]
  rw [hW₀,hWt,sub_le_iff_le_add] at hInt
  simpa only [mul_comm,add_comm] using (div_le_iff₀ (Real.exp_pos _)).mp hInt

/-- A pointwise time-primitive identity with a product-integrable
density yields an absolutely continuous integrated energy with
that density as its almost-everywhere time derivative. -/
theorem spatialIntegral_timePrimitive {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {T : ℝ} (hT : 0 ≤ T) {e g : ℝ × X → ℝ}
    (he₀ : Integrable (fun x => e (0,x)) μ)
    (hg : Integrable g ((volume.restrict (Ioc 0 T)).prod μ))
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, e (t,x) = e (0,x)+∫ s in 0..t, g (s,x)) :
    let en (t : ℝ) := ∫ x, e (t,x) ∂μ
    let rate (t : ℝ) := ∫ x, g (t,x) ∂μ
    (∀ t ∈ Icc 0 T, Integrable (fun x => e (t,x)) μ) ∧
      AbsolutelyContinuousOnInterval en 0 T ∧
      (∀ᵐ t, t ∈ Icc 0 T → HasDerivAt en (rate t) t) := by
  let en (t : ℝ) := ∫ x, e (t,x) ∂μ
  let rate (t : ℝ) := ∫ x, g (t,x) ∂μ
  let p (t : ℝ) := en 0+∫ s in 0..t, rate s
  have hr : IntervalIntegrable rate volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hg.integral_prod_left
  have hprod (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable g ((volume.restrict (Ioc 0 t)).prod μ) :=
    hg.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  have hInt (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x => ∫ s in 0..t, g (s,x)) μ := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    exact (hprod t ht).integral_prod_right
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) : en t = p t := by
    have he := integral_congr_ae (h t ht)
    rw [integral_add he₀ (hInt t ht)] at he
    change en t = _ at he
    simp_rw [intervalIntegral.integral_of_le ht.1] at he
    rw [← integral_prod_symm _ (hprod t ht),integral_prod _ (hprod t ht)] at he
    simpa only [p,intervalIntegral.integral_of_le ht.1] using he
  have hconst : AbsolutelyContinuousOnInterval (fun _ => en 0) 0 T :=
    (LipschitzWith.const (en 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hp : AbsolutelyContinuousOnInterval p 0 T :=
    hconst.add (hr.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine ⟨fun t ht => (he₀.add (hInt t ht)).congr ((h t ht).mono fun _ hx => hx.symm),hp.congr ?_,?_⟩
  · intro t ht
    rw [uIcc_of_le hT] at ht
    exact (hEq t ht).symm
  · have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff,measure_singleton]
    have hT' : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff,measure_singleton]
    filter_upwards [hr.ae_hasDerivAt_integral,h0,hT'] with t ht ht₀ htT hmem
    have htab : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
    have hd : HasDerivAt p (rate t) t :=
      (ht htab 0 left_mem_uIcc).const_add (en 0)
    apply hd.congr_of_eventuallyEq
    exact Filter.mem_of_superset (Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm ht₀))
      (lt_of_le_of_ne hmem.2 htT)) fun s hs => hEq s hs

end
end ExtremalKerr
