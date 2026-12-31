import ExtremalKerr.KerrModePair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The geometry and height of the common complex radial ray. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex

def height (ζ κ : ℂ) := Real.sin (meanAngle ζ κ)

theorem height_phase (ζ κ : ℂ) : (Radial.phase (meanAngle ζ κ)).im = height ζ κ := by
  rw [Radial.phase,exp_ofReal_mul_I_im,height]

theorem height_pos {ζ κ : ℂ} (h₀ : 0 < meanAngle ζ κ) (hπ : meanAngle ζ κ < Real.pi) :
    0 < height ζ κ := Real.sin_pos_of_pos_of_lt_pi h₀ hπ

theorem height_le_one (ζ κ : ℂ) : height ζ κ ≤ 1 := Real.sin_le_one _

theorem angle_right (ζ κ : ℂ) : ζ.arg+1*angle ζ κ = meanAngle ζ κ := by
  unfold angle meanAngle
  ring

theorem angle_left (ζ κ : ℂ) : κ.arg+(-1)*angle ζ κ = meanAngle ζ κ := by
  unfold angle meanAngle
  ring

theorem arg_sin_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ Real.sin z.arg :=
  Real.sin_nonneg_of_nonneg_of_le_pi (arg_nonneg_iff.mpr hz) (arg_le_pi _)

theorem sin_sum (ζ κ : ℂ) :
    Real.sin ζ.arg+Real.sin κ.arg = 2*height ζ κ*Real.cos (angle ζ κ) := by
  unfold height meanAngle angle
  rw [Real.sin_add_sin,show (ζ.arg-κ.arg)/2 = -((κ.arg-ζ.arg)/2) by ring,Real.cos_neg]

theorem im_arg_sin (ζ : ℂ) : ζ.im = ‖ζ‖*Real.sin ζ.arg := by
  have h := congrArg Complex.im (polar ζ).symm
  simpa only [Radial.phase,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,exp_ofReal_mul_I_im] using h

theorem im_le_height {ζ κ : ℂ} (hκ : 0 ≤ κ.im) (hh : 0 ≤ height ζ κ) :
    ζ.im ≤ (2*‖ζ‖)*height ζ κ := by
  rw [im_arg_sin]
  calc
    _ ≤ ‖ζ‖*(Real.sin ζ.arg+Real.sin κ.arg) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (arg_sin_nonneg hκ)) (norm_nonneg _)
    _ ≤ ‖ζ‖*(2*height ζ κ) := by
      rw [sin_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)) (norm_nonneg _)
    _ = _ := by ring

theorem mean_cos_bound {ζ κ : ℂ} (hζ : 0 ≤ ζ.im) (hκ : 0 ≤ κ.im) :
    |Real.cos (meanAngle ζ κ)| ≤ Real.cos (angle ζ κ) := by
  have ha := arg_nonneg_iff.mpr hζ
  have hb := arg_nonneg_iff.mpr hκ
  have haπ := arg_le_pi ζ
  have hbπ := arg_le_pi κ
  have hp : meanAngle ζ κ ≤ Real.pi := by unfold meanAngle; linarith
  have hp' : 0 ≤ meanAngle ζ κ := by unfold meanAngle; positivity
  have h₁ : |angle ζ κ| ≤ meanAngle ζ κ := by
    apply abs_le.mpr
    unfold meanAngle angle
    constructor <;> linarith
  have h₂ : |angle ζ κ| ≤ Real.pi-meanAngle ζ κ := by
    apply abs_le.mpr
    unfold meanAngle angle
    constructor <;> linarith
  rw [← Real.cos_abs (angle ζ κ),abs_le]
  constructor
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : Real.pi-meanAngle ζ κ ≤ Real.pi) h₂
    rw [Real.cos_pi_sub] at h
    linarith
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hp h₁

theorem small_angle_cos {ζ κ : ℂ} (hζ : 0 ≤ ζ.im) (hκ : 0 ≤ κ.im)
    (hc : Real.cos (angle ζ κ) < 1/4) :
    (1/2:ℝ) ≤ height ζ κ ∧ Real.cos (2*meanAngle ζ κ) ≤ -(7/8:ℝ) := by
  have h := mean_cos_bound hζ hκ
  have hC := h.trans hc.le
  have hSq : Real.cos (meanAngle ζ κ)^2 ≤ (1/4:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hC 2
  have h₀ : 0 ≤ height ζ κ := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · unfold meanAngle
      linarith [arg_nonneg_iff.mpr hζ,arg_nonneg_iff.mpr hκ]
    · unfold meanAngle
      linarith [arg_le_pi ζ,arg_le_pi κ]
  have hOne := Real.sin_sq_add_cos_sq (meanAngle ζ κ)
  change height ζ κ ^ 2 + _ = _ at hOne
  constructor
  · by_contra hn
    have hneg := lt_of_not_ge hn
    nlinarith [pow_le_pow_left₀ h₀ hneg.le 2]
  · rw [Real.cos_two_mul]
    linarith

end
end ExtremalKerr.Radial.Entire
