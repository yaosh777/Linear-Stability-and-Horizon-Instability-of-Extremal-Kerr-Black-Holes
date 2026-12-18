import ExtremalKerr.LogWeights
import ExtremalKerr.Kernel

/-!
# Uniform majorization at both frequency thresholds

The estimates retain the exact exponent 5/2. The majorant on the real
line is independent of the height and includes both summands at m = 0.
-/

namespace ExtremalKerr
noncomputable section
open Real MeasureTheory

def profile (u : ℝ) : ℝ :=
  u ^ (-1/2 : ℝ) * (1 + logPlusInv u + logPlusInv u) ^ 2

theorem threshold_le {s u d e : ℝ} (hs : 1 ≤ s) (hu : 0 < u)
    (hd : s*u ≤ d) (he : s*u ≤ e) :
    threshold d e ≤ 2 * s ^ (-1/2 : ℝ) * profile u := by
  have hp := one_pos.trans_le hs
  have hsu : u ≤ s*u := le_mul_of_one_le_left hu.le hs
  have h1 := Real.rpow_le_rpow_of_nonpos (hu.trans_le hsu) hd
    (by norm_num : (-1/2 : ℝ) ≤ 0)
  have h2 := Real.rpow_le_rpow_of_nonpos (hu.trans_le hsu) he
    (by norm_num : (-1/2 : ℝ) ≤ 0)
  have h3 := logPlusInv_anti hu (hsu.trans hd)
  have h4 := logPlusInv_anti hu (hsu.trans he)
  have h5 (x : ℝ) : 0 ≤ logPlusInv x := le_max_left _ _
  unfold threshold profile
  apply le_trans (mul_le_mul (add_le_add h1 h2)
    (pow_le_pow_left₀ (by linarith [h5 d, h5 e])
      (add_le_add (add_le_add le_rfl h3) h4) 2) (sq_nonneg _) (by positivity))
  rw [Real.mul_rpow hp.le hu.le]
  exact le_of_eq (by ring)

theorem profile_kernel {w v : ℝ} (hw : 0 < |w|) (hv : 1 ≤ v)
    (hwv : |w| ≤ v) :
    v ^ (-3/4 : ℝ) * profile |w| ≤ 256 * kernel w := by
  have hvp := one_pos.trans_le hv
  rcases le_or_gt |w| 1 with h|h
  · rw [kernel_near hw h]
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num : (-3/4 : ℝ) ≤ 0)
    apply le_trans (mul_le_of_le_one_left (by unfold profile; positivity) h1)
    unfold profile
    apply le_trans (mul_le_mul_of_nonneg_left (logPlusInv_small hw h) (by positivity))
    rw [mul_left_comm, ← Real.rpow_add hw, show (-1/2 : ℝ) + -1/4 = -3/4 by norm_num]
  · rw [kernel_far h, profile, logPlusInv,
      max_eq_left (neg_nonpos.mpr (Real.log_nonneg h.le))]
    simp only [add_zero, one_pow, mul_one]
    apply le_trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hw hwv (by norm_num : (-3/4 : ℝ) ≤ 0)) (by positivity))
    rw [← Real.rpow_add hw, show (-3/4 : ℝ) + -1/2 = -5/4 by norm_num]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

def responseWeight (m : ℤ) (T d e : ℝ) : ℝ :=
  (√(scale m))⁻¹ * freqFactor T * threshold d e

def weightCost := 512 * logCost
theorem weightCost_nonneg : 0 ≤ weightCost := mul_nonneg (by norm_num) logCost_pos.le

theorem one_center (m : ℤ) {c ω T d e : ℝ} (hω : ω ≠ c)
    (hs : scale m ≤ T) (ht : |ω-c| ≤ T)
    (hd : |ω-c| ≤ d) (he : |ω-c| ≤ e) :
    responseWeight m T d e ≤ weightCost * late m * bump (scale m) c ω := by
  let s := scale m
  let w := (ω-c)/s
  let v := T/s
  have hs1 : 1 ≤ s := one_le_scale m
  have hp : 0 < s := scale_pos m
  have htpos := hp.trans_le hs
  have hA : s * |w| = |ω-c| := by
    rw [show w = (ω-c)/s by rfl, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  have hB : s*v = T := mul_div_cancel₀ _ hp.ne'
  have hw : 0 < |w| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hω) hp.ne')
  have hv : 1 ≤ v := (one_le_div hp).mpr hs
  have hwv : |w| ≤ v := by
    rw [← mul_le_mul_iff_right₀ hp, hA, hB]
    exact ht
  have hT := scaled_freqFactor hs1 hv
  rw [hB] at hT
  have hq := threshold_le hs1 hw (hA.le.trans hd) (hA.le.trans he)
  have hf : 0 ≤ freqFactor s := by
    have hL := Real.log_nonneg (by linarith : 1 ≤ 2+s)
    unfold freqFactor
    positivity
  have hd' := (abs_pos.mpr (sub_ne_zero.mpr hω)).trans_le hd
  have he' := (abs_pos.mpr (sub_ne_zero.mpr hω)).trans_le he
  have hc := logCost_pos
  have hroot : (√s)⁻¹ * s ^ (-1/2 : ℝ) = 1/s := by
    rw [show (-1/2 : ℝ) = -(1/2) by norm_num, Real.rpow_neg hp.le,
      ← Real.sqrt_eq_rpow, ← mul_inv, Real.mul_self_sqrt hp.le, one_div]
  change (√s)⁻¹ * freqFactor T * threshold d e ≤ 512*logCost * freqFactor s * (kernel w/s)
  calc
    _ ≤ (√s)⁻¹ * (logCost * freqFactor s * v ^ (-3/4 : ℝ)) *
        (2 * s ^ (-1/2 : ℝ) * profile |w|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hT (by positivity)) hq
        (by unfold threshold; positivity) (by positivity)
    _ = 2 * logCost * freqFactor s * ((√s)⁻¹ * s ^ (-1/2 : ℝ)) *
        (v ^ (-3/4 : ℝ) * profile |w|) := by ring
    _ ≤ 2 * logCost * freqFactor s * (1/s) * (256 * kernel w) := by
      rw [hroot]
      exact mul_le_mul_of_nonneg_left (profile_kernel hw hv hwv) (by positivity)
    _ = _ := by ring

end
end ExtremalKerr

