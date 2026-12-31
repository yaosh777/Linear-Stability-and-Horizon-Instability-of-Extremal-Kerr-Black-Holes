import ExtremalKerr.ModeWeights

/-! Explicit logarithmic estimates for the two-threshold response. -/

namespace ExtremalKerr
noncomputable section
open Real

def logPlusInv (d : ℝ) : ℝ := max 0 (-log d)

def threshold (d e : ℝ) : ℝ :=
  (d ^ (-1/2 : ℝ) + e ^ (-1/2 : ℝ)) * (1 + logPlusInv d + logPlusInv e) ^ 2

def freqFactor (T : ℝ) : ℝ := log (2+T) ^ (5/2 : ℝ) / T
def logCost : ℝ := (21 : ℝ) ^ (5/2 : ℝ)

theorem logCost_pos : 0 < logCost := by unfold logCost; positivity

theorem scaled_log {s v : ℝ} (hs : 1 ≤ s) (hv : 1 ≤ v) :
    log (2+s*v) ≤ 21 * log (2+s) * v ^ (1/10 : ℝ) := by
  have hp : 0 < s := one_pos.trans_le hs
  have hq : 0 < v := one_pos.trans_le hv
  have ha := Real.log_le_log (by positivity : 0 < 2+s*v)
    (show 2+s*v ≤ (2+s)*v by nlinarith)
  rw [Real.log_mul (by positivity : 2+s ≠ 0) hq.ne'] at ha
  have hb := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq (1/10))
  rw [Real.log_rpow hq] at hb
  have hc : 1/2 ≤ log (2+s) := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2+s))
    have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at he ⊢
    linarith
  have hd := Real.one_le_rpow hv (by norm_num : (0:ℝ) ≤ 1/10)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd)]

theorem scaled_freqFactor {s v : ℝ} (hs : 1 ≤ s) (hv : 1 ≤ v) :
    freqFactor (s*v) ≤ logCost * freqFactor s * v ^ (-3/4 : ℝ) := by
  have hp : 0 < s := one_pos.trans_le hs
  have hq : 0 < v := one_pos.trans_le hv
  have hz := Real.log_nonneg (show 1 ≤ 2+s*v by nlinarith)
  have hL := Real.log_nonneg (show 1 ≤ 2+s by linarith)
  have hk := Real.rpow_le_rpow hz (scaled_log hs hv) (by norm_num : (0:ℝ) ≤ 5/2)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) hL, ← Real.rpow_mul hq.le] at hk
  have hvp : v ^ ((1/10 : ℝ)*(5/2)) = v ^ (-3/4 : ℝ) * v := by
    rw [← Real.rpow_add_one hq.ne', show (1/10 : ℝ)*(5/2) = -3/4 + 1 by norm_num]
  rw [hvp] at hk
  unfold freqFactor logCost
  exact (div_le_div_of_nonneg_right hk (by positivity : 0 ≤ s*v)).trans_eq (by
    field_simp)

theorem logPlusInv_anti {u d : ℝ} (hu : 0 < u) (hd : u ≤ d) :
    logPlusInv d ≤ logPlusInv u :=
  max_le_max le_rfl (neg_le_neg (log_le_log hu hd))

theorem logPlusInv_small {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    (1 + logPlusInv u + logPlusInv u) ^ 2 ≤ 256 * u ^ (-1/4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-1/8))
  rw [Real.log_rpow hu] at h
  rw [logPlusInv, max_eq_right (neg_nonneg.mpr (Real.log_nonpos hu.le hu'))]
  have hL := Real.log_nonpos hu.le hu'
  apply le_trans (pow_le_pow_left₀ (by linarith)
    (show 1 + -log u + -log u ≤ 16 * u ^ (-1/8 : ℝ) by linarith) 2)
  rw [mul_pow, ← Real.rpow_mul_natCast hu.le]
  norm_num

end
end ExtremalKerr

