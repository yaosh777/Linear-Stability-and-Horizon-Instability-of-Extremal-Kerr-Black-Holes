import ExtremalKerr.BarrierComparison

/-! Exponential growth and the inward slope at the center of a real barrier. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

theorem forbidden_growth {q w v : ℝ → ℂ} (hf : Solves q w v)
    (hq : ∀ y, (q y).im = 0) (hJ : |current 1 (w 0) (v 0)| = 1)
    {a s b H μ : ℝ} (has : a ≤ s) (hwidth : 1/6 ≤ b-s) (hH : 0 < H)
    (hμ : 12 ≤ μ) (hcontrol : 48*H^2 ≤ μ^2) (hstart : ‖v a‖ ≤ H)
    (hV : ∀ y ∈ Icc a b, (q y).re ≤ 0)
    (hcore : ∀ y ∈ Icc s b, (q y).re ≤ -(μ/2)^2) :
    H⁻¹/2*Real.exp (μ/24) ≤ amplitude w b ∧
      μ/6*amplitude w b ≤ amplitudeSlope w v b := by
  let u := amplitude w
  let d := amplitudeSlope w v
  let f := fun y => -(q y).re*u y+(u y^3)⁻¹
  let k := μ/2
  let t := s+1/12
  have hk : 0 < k := by dsimp [k]; linarith
  have hst : s ≤ t := by dsimp [t]; linarith
  have htb : t ≤ b := by dsimp [t]; linarith
  have hu y := (unit_flux_amplitude hf hq hJ y).1
  have hU y : HasDerivAt u (d y) y := (unit_flux_amplitude hf hq hJ y).2.1
  have hD y : HasDerivAt d (f y) y := (unit_flux_amplitude hf hq hJ y).2.2
  have hor := forbidden_bounds hf hq hJ hH hV hstart
  have hcore' (y : ℝ) (hy : y ∈ Icc s b) : k^2*u y ≤ f y := by
    have hout := mul_le_mul_of_nonneg_right (show k^2 ≤ -(q y).re by
      dsimp [k]; linarith [hcore y hy]) (hu y).le
    exact hout.trans (le_add_of_nonneg_right (by positivity [hu y]))
  have haux y : HasDerivAt (fun z => d z - k^2*H⁻¹*z) (f y-k^2*H⁻¹) y := by
    convert (hD y).sub ((hasDerivAt_id y).const_mul (k^2*H⁻¹)) using 1
    · rfl
    · ring
  have hm : MonotoneOn (fun z => d z - k^2 * H⁻¹ * z) (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (haux y).continuousAt.continuousWithinAt)
      (fun y _ => (haux y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : y ∈ Icc s t := interior_subset hy
    rw [(haux y).deriv,sub_nonneg]
    exact (mul_le_mul_of_nonneg_left (hor y ⟨has.trans hy'.1,hy'.2.trans htb⟩).1
      (sq_nonneg k)).trans (hcore' y ⟨hy'.1,hy'.2.trans htb⟩)
  have hdt : 0 ≤ d t := by
    have hg := hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
    have hgain : H ≤ k^2*H⁻¹/12 := by
      apply (le_div_iff₀ (by norm_num : 0 < (12:ℝ))).mpr
      apply (mul_le_mul_iff_right₀ hH).mp
      rw [mul_left_comm H (k^2),mul_inv_cancel₀ hH.ne',mul_one]
      dsimp [k]
      nlinarith
    have hds := (hor s ⟨has,hst.trans htb⟩).2
    dsimp [t] at hg ⊢
    linarith
  let x := k*(b-t)
  have hx : μ/24 ≤ x := by
    dsimp [x,k,t]
    nlinarith [mul_nonneg (show 0 ≤ μ by linarith) (show 0 ≤ b-s-1/6 by linarith)]
  have hx' : 1/2 ≤ x := by linarith
  have ⟨hcu,hcd⟩ := hyperbolic_comparison htb hk hdt hU hD
    (fun y hy => hcore' y ⟨hst.trans hy.1,hy.2⟩)
  have hcosh : Real.exp (μ/24)/2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    have hle := Real.exp_le_exp.mpr hx
    linarith [Real.exp_pos (-x)]
  have hratio : Real.cosh x ≤ 3*Real.sinh x := by
    have he : 2 ≤ Real.exp (2*x) := by linarith [Real.add_one_le_exp (2*x)]
    have hprod := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-x))
    rw [← Real.exp_add,show 2*x + -x = x by ring] at hprod
    rw [Real.cosh_eq,Real.sinh_eq]
    linarith
  constructor
  · have hp := mul_le_mul (hor t ⟨has.trans hst,htb⟩).1 hcosh
      (by positivity : 0 ≤ Real.exp (μ/24)/2) (hu t).le
    change _ ≤ u b
    convert hp.trans hcu using 1
    ring
  · have hp := mul_le_mul_of_nonneg_left hratio (mul_nonneg hk.le (hu b).le)
    have hp' : k*u b*Real.cosh x ≤ 3*(d b*Real.cosh x) := calc
      _ ≤ k*u b*(3*Real.sinh x) := hp
      _ = 3*(k*u b*Real.sinh x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcd (by norm_num)
    change μ/6*u b ≤ d b
    apply (mul_le_mul_iff_right₀ (Real.cosh_pos x)).mp
    dsimp [k] at hp'
    linarith

end
end ExtremalKerr.Radial.Entire
