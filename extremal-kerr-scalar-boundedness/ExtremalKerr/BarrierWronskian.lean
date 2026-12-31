import ExtremalKerr.BarrierGrowth
import ExtremalKerr.Wronskian

/-! The exponential Wronskian estimate from bounds at the two turning points. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set Complex
open scoped ComplexConjugate

theorem sols_reflected {q w v : ℝ → ℂ} (hf : Solves q w v) :
    Solves (fun y => q (-y)) (fun y => w (-y)) (fun y => -v (-y)) := by
  constructor <;> intro y
  · convert (hf.first (-y)).scomp y ((hasDerivAt_id y).neg) using 1
    · rfl
    · simp
  · convert ((hf.second (-y)).scomp y ((hasDerivAt_id y).neg)).neg using 1
    · rfl
    · simp

theorem wronskian_of_inward_slopes {a da b db : ℂ} {k : ℝ}
    (ha : 0 < ‖a‖) (hb : 0 < ‖b‖)
    (hL : k*‖a‖ ≤ (conj a*da).re / ‖a‖)
    (hR : k*‖b‖ ≤ -(conj b*db).re / ‖b‖) :
    2*k*‖a‖*‖b‖ ≤ ‖wr a da b db‖ := by
  have hL' := (le_div_iff₀ ha).mp hL
  have hR' := (le_div_iff₀ hb).mp hR
  have hW := Complex.abs_im_le_norm (-I * conj a * conj b * wr a da b db)
  have hle := (le_abs_self _).trans hW
  rw [determinant_current, norm_mul,norm_mul,norm_mul,norm_neg,norm_I,one_mul,
    norm_conj,norm_conj] at hle
  have hc (w v : ℂ) : current (-I) w v = -(conj w*v).re := by
    rw [current,mul_assoc]
    simp only [mul_im,neg_re,neg_im,I_re,I_im,neg_zero,zero_mul,neg_one_mul,zero_add]
  rw [hc,hc] at hle
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  calc
    _ = ‖a‖^2*(k*‖b‖*‖b‖) + ‖b‖^2*(k*‖a‖*‖a‖) := by ring
    _ ≤ ‖a‖^2* (-(conj b*db).re) + ‖b‖^2*(conj a*da).re :=
      add_le_add (mul_le_mul_of_nonneg_left hR' (sq_nonneg ‖a‖))
        (mul_le_mul_of_nonneg_left hL' (sq_nonneg ‖b‖))
    _ ≤ _ := by linarith only [hle]

theorem barrier_wronskian {q wL vL wR vR : ℝ → ℂ} (hL : Solves q wL vL)
    (hR : Solves q wR vR) (hq : ∀ y, (q y).im = 0)
    (hJL : |current 1 (wL 0) (vL 0)| = 1) (hJR : |current 1 (wR 0) (vR 0)| = 1)
    {aL sL z sR aR H μ : ℝ} (hHL : ‖vL aL‖ ≤ H) (hHR : ‖vR aR‖ ≤ H)
    (hH : 0 < H) (hμ : 12 ≤ μ) (hcontrol : 48*H^2 ≤ μ^2)
    (hLs : aL ≤ sL) (hRs : sR ≤ aR) (hwL : 1/6 ≤ z-sL) (hwR : 1/6 ≤ sR-z)
    (hV : ∀ y ∈ Icc aL aR, (q y).re ≤ 0)
    (hC : ∀ y ∈ Icc sL sR, (q y).re ≤ -(μ/2)^2) (y : ℝ) :
    μ/(12*H^2)*Real.exp (μ/12) ≤ ‖wr (wL y) (vL y) (wR y) (vR y)‖ := by
  obtain ⟨huL,hdL⟩ := forbidden_growth hL hq hJL hLs hwL hH hμ hcontrol hHL
    (fun x hx => hV x ⟨hx.1, by have := hx.2; linarith⟩)
    (fun x hx => hC x ⟨hx.1, by have := hx.2; linarith⟩)
  have hj : |current 1 (wR (-0)) (-vR (-0))| = 1 := by
    simpa only [neg_zero,current,mul_neg,Complex.neg_im,abs_neg] using hJR
  obtain ⟨huR,hdR⟩ := forbidden_growth (sols_reflected hR) (fun x => hq (-x)) hj
    (a := -aR) (s := -sR) (b := -z) (neg_le_neg hRs) (by linarith : 1/6 ≤ -z - -sR)
    hH hμ hcontrol (by simpa using hHR)
    (fun x hx => hV (-x) ⟨by have := hx.2; linarith,by have := hx.1; linarith⟩)
    (fun x hx => hC (-x) ⟨by have := hx.2; linarith,by have := hx.1; linarith⟩)
  simp only [amplitude,neg_neg] at huL huR
  simp only [amplitudeSlope,amplitude,neg_neg,mul_neg,Complex.neg_re,neg_div] at hdL hdR
  have hnL : 0 < ‖wL z‖ := (unit_flux_amplitude hL hq hJL z).1
  have hnR : 0 < ‖wR z‖ := (unit_flux_amplitude hR hq hJR z).1
  have hW := wronskian_of_inward_slopes hnL hnR hdL (by simp only [neg_div]; exact hdR)
  rw [wronskian_constant hL hR y z]
  have hexp : 0 ≤ H⁻¹/2*Real.exp (μ/24) := by positivity
  have hbound := mul_le_mul_of_nonneg_left (mul_le_mul huL huR hexp hnL.le)
    (show 0 ≤ 2*(μ/6) by linarith)
  have htotal := hbound.trans (by convert hW using 1; ring)
  rw [show μ/12 = μ/24+μ/24 by ring,Real.exp_add]
  convert htotal using 1
  field_simp [hH.ne']
  ring

end
end ExtremalKerr.Radial.Entire
