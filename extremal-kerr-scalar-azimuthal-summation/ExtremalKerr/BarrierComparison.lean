import ExtremalKerr.BarrierAmplitude
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! One-sided estimates for the modulus of a unit-flux solution in a forbidden interval. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

theorem forbidden_bounds {q w v : ℝ → ℂ} (hf : Solves q w v)
    (hq : ∀ y, (q y).im = 0) (hJ : |current 1 (w 0) (v 0)| = 1)
    {a b H : ℝ} (hH : 0 < H)
    (hV : ∀ y ∈ Icc a b, (q y).re ≤ 0) (hE : ‖v a‖ ≤ H) :
    ∀ y ∈ Icc a b, H⁻¹ ≤ amplitude w y ∧ -H ≤ amplitudeSlope w v y := by
  let u := amplitude w
  let d := amplitudeSlope w v
  let energy := fun y => d y ^ 2 + (u y ^ 2)⁻¹
  have hu y : 0 < u y := (unit_flux_amplitude hf hq hJ y).1
  have hU y : HasDerivAt u (d y) y := (unit_flux_amplitude hf hq hJ y).2.1
  have hD y : HasDerivAt d (-(q y).re*u y+(u y^3)⁻¹) y :=
    (unit_flux_amplitude hf hq hJ y).2.2
  have hEn y : HasDerivAt energy (-2*(q y).re*u y*d y) y :=
    unit_flux_barrier_energy hf hq hJ y
  have hmono : MonotoneOn d (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (hD y).continuousAt.continuousWithinAt)
      (fun y _ => (hD y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hq' := hV y (interior_subset hy)
    rw [(hD y).deriv]
    positivity [neg_nonneg.mpr hq', hu y]
  have henA : energy a ≤ H^2 := by
    change d a ^ 2 + (u a ^ 2)⁻¹ ≤ H^2
    rw [unit_flux_energy_eq hf hq hJ]
    exact pow_le_pow_left₀ (norm_nonneg _) hE 2
  have of_energy (y : ℝ) (h : energy y ≤ H^2) : H⁻¹ ≤ u y ∧ -H ≤ d y := by
    have hp : 0 ≤ (u y ^ 2)⁻¹ := by positivity
    have hd : (d y)^2 ≤ H^2 := by dsimp [energy] at h; linarith
    have hr : ((u y)⁻¹)^2 ≤ H^2 := by
      rw [inv_pow]
      dsimp [energy] at h
      linarith [sq_nonneg (d y)]
    have hi : (u y)⁻¹ ≤ H :=
      (le_abs_self _).trans ((sq_le_sq.mp hr).trans_eq (abs_of_pos hH))
    exact ⟨(inv_le_comm₀ hH (hu y)).mpr hi,
      by have hh := sq_le_sq.mp hd; rw [abs_of_pos hH] at hh; exact (abs_le.mp hh).1⟩
  have of_decreasing {y : ℝ} (hy : y ∈ Icc a b) (hd : d y ≤ 0) :
      H⁻¹ ≤ u y ∧ -H ≤ d y := by
    have hanti : AntitoneOn energy (Icc a y) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ => (hEn t).continuousAt.continuousWithinAt)
        (fun t _ => (hEn t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Icc a y := interior_subset ht
      have ht'' : t ∈ Icc a b := ⟨ht'.1,ht'.2.trans hy.2⟩
      have hq' := hV t ht''
      have hd' := (hmono ht'' hy ht'.2).trans hd
      rw [(hEn t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (hu t).le) hd'
    exact of_energy y ((hanti (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1) hy.1).trans henA)
  intro y hy
  by_cases hyD : d y ≤ 0
  · exact of_decreasing hy hyD
  have hyD' : 0 ≤ d y := (lt_of_not_ge hyD).le
  obtain ⟨t,ht,hdt,hut⟩ : ∃ t ∈ Icc a y, 0 ≤ d t ∧ H⁻¹ ≤ u t := by
    by_cases haD : 0 ≤ d a
    · exact ⟨a,left_mem_Icc.mpr hy.1,haD,(of_energy a henA).1⟩
    have hzero : 0 ∈ Icc (d a) (d y) := ⟨(lt_of_not_ge haD).le,hyD'⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hy.1
      (fun x _ => (hD x).continuousAt.continuousWithinAt) hzero
    exact ⟨t,ht,he.ge,(of_decreasing ⟨ht.1,ht.2.trans hy.2⟩ he.le).1⟩
  have hUm : MonotoneOn u (Icc t y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hU x).continuousAt.continuousWithinAt)
      (fun x _ => (hU x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : x ∈ Icc t y := interior_subset hx
    rw [(hU x).deriv]
    exact hdt.trans (hmono ⟨ht.1,ht.2.trans hy.2⟩
      ⟨ht.1.trans hx'.1,hx'.2.trans hy.2⟩ hx'.1)
  exact ⟨hut.trans (hUm (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2),
    (neg_nonpos.mpr hH.le).trans hyD'⟩

/-- Comparing with both hyperbolic solutions controls the amplitude and logarithmic slope. -/
theorem hyperbolic_comparison {u d f : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hk : 0 < k) (hD0 : 0 ≤ d a)
    (hU : ∀ y, HasDerivAt u (d y) y) (hD : ∀ y, HasDerivAt d (f y) y)
    (hV : ∀ y ∈ Icc a b, k^2*u y ≤ f y) :
    u a * Real.cosh (k*(b-a)) ≤ u b ∧
      k*u b*Real.sinh (k*(b-a)) ≤ d b*Real.cosh (k*(b-a)) := by
  let L := fun y => k*(b-y)
  let R := fun y => k*(y-a)
  let B := fun y => d y*Real.sinh (L y)+k*u y*Real.cosh (L y)
  let A := fun y => d y*Real.cosh (R y)-k*u y*Real.sinh (R y)
  have hL y : HasDerivAt L (-k) y := by
    simpa [L,Pi.sub_apply] using ((hasDerivAt_const y b).sub (hasDerivAt_id y)).const_mul k
  have hR y : HasDerivAt R k y := by
    simpa [R] using ((hasDerivAt_id y).sub_const a).const_mul k
  have hB y : HasDerivAt B ((f y-k^2*u y)*Real.sinh (L y)) y := by
    have h := ((hD y).mul ((Real.hasDerivAt_sinh (L y)).comp y (hL y))).add
      (((hU y).const_mul k).mul ((Real.hasDerivAt_cosh (L y)).comp y (hL y)))
    apply h.congr_deriv
    simp only [Function.comp_apply]
    ring
  have hA y : HasDerivAt A ((f y-k^2*u y)*Real.cosh (R y)) y := by
    have h := ((hD y).mul ((Real.hasDerivAt_cosh (R y)).comp y (hR y))).sub
      (((hU y).const_mul k).mul ((Real.hasDerivAt_sinh (R y)).comp y (hR y)))
    apply h.congr_deriv
    simp only [Function.comp_apply]
    ring
  have hBm : MonotoneOn B (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (hB y).continuousAt.continuousWithinAt)
      (fun y _ => (hB y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : y ∈ Icc a b := interior_subset hy
    rw [(hB y).deriv]
    exact mul_nonneg (sub_nonneg.mpr (hV y hy'))
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr hy'.2)))
  have hAm : MonotoneOn A (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (hA y).continuousAt.continuousWithinAt)
      (fun y _ => (hA y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(hA y).deriv]
    exact mul_nonneg (sub_nonneg.mpr (hV y (interior_subset hy))) (Real.cosh_pos _).le
  have hBb := hBm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hAa := hAm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [B,L,sub_self,mul_zero,Real.sinh_zero,Real.cosh_zero,mul_one,zero_add] at hBb
  simp only [A,R,sub_self,mul_zero,Real.sinh_zero,Real.cosh_zero,mul_one,sub_zero] at hAa
  have hterm := mul_nonneg hD0 (Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr hab)))
  constructor
  · apply (mul_le_mul_iff_right₀ hk).mp
    linarith
  · linarith

end
end ExtremalKerr.Radial.Entire
