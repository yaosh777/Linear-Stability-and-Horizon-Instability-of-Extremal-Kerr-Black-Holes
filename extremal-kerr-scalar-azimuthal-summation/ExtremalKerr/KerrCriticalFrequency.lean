import ExtremalKerr.KerrRay
import ExtremalKerr.CriticalHalfDisk

/-! Quantitative comparison with distance to an isolated Kerr threshold. -/

namespace ExtremalKerr
noncomputable section
open Complex Projection

private theorem shift_distance_ge {c d R : ℝ} {z : ℂ}
    (hR : c ≠ d → 2*R ≤ |c-d|) (hz : ‖z‖ ≤ R) :
    ‖z‖ ≤ ‖((c:ℂ)+z)-(d:ℂ)‖ := by
  by_cases h : c = d
  · subst d
    rw [add_sub_cancel_left]
  have ht : |c-d| ≤ ‖((c:ℂ)+z)-(d:ℂ)‖+‖z‖ := by
    calc
      |c-d| = ‖((c:ℂ)+z)-(d:ℂ)+(-z)‖ := by
        rw [show ((c:ℂ)+z)-(d:ℂ)+(-z) = ((c-d:ℝ):ℂ) by push_cast; ring,
          Complex.norm_real,Real.norm_eq_abs]
      _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_neg])
  linarith [hR h]

/-- In a disk separating the two Kerr thresholds, each endpoint frequency
is bounded below by a multiple of the distance to the disk's center.
The estimate also covers a coincident threshold. -/
theorem translatedCriticalProduct_lower {M R c d : ℝ} (hM : 0 < M) (m : ℤ) {z : ℂ}
    (hc : (c = 0 ∧ d = (m:ℝ)/(2*M)) ∨ (d = 0 ∧ c = (m:ℝ)/(2*M)))
    (hR : c ≠ d → 2*R ≤ |c-d|) (hz : ‖z‖ ≤ R) :
    (M*‖z‖)^2 ≤ ‖(c:ℂ)+z‖*‖Radial.kappa M (m:ℝ) ((c:ℂ)+z)‖ := by
  let e := (m:ℝ)/(2*M)
  have hm : ‖z‖ ≤ ‖(c:ℂ)+z‖ ∧ ‖z‖ ≤ ‖((c:ℂ)+z)-(e:ℂ)‖ := by
    rcases hc with ⟨hc,hd⟩|⟨hd,hc⟩
    · refine ⟨by simp [hc],?_⟩
      exact shift_distance_ge (by simpa only [e,← hd] using hR) hz
    · have h : ‖z‖ ≤ ‖((c:ℂ)+z)-(d:ℂ)‖ := shift_distance_ge hR hz
      exact ⟨by simpa only [hd,ofReal_zero,sub_zero] using h, by simp [e,hc]⟩
  have he : Radial.kappa M (m:ℝ) ((c:ℂ)+z) =
      (2*(M:ℂ)^2)*(((c:ℂ)+z)-(e:ℂ)) := by
    unfold Radial.kappa e
    push_cast
    field_simp [show (M:ℂ) ≠ 0 from ofReal_ne_zero.mpr hM.ne']
  rw [he,norm_mul,norm_mul,norm_pow,norm_ofNat,Complex.norm_of_nonneg hM.le]
  calc
    _ ≤ ‖z‖ * (2*M^2*‖z‖) := by nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg ‖z‖)]
    _ ≤ _ := mul_le_mul hm.1 (mul_le_mul_of_nonneg_left hm.2 (by positivity)) (by positivity) (norm_nonneg _)

theorem criticalLog_of_endpoint_lower {M R t s : ℝ}
    (hM : 0 < M) (ht : 0 < t) (htR : t ≤ R) (hprod : (M*t)^2 ≤ s) :
    1+Real.log (1+(Real.sqrt s)⁻¹) ≤
      (1+(Real.log (R+M⁻¹)-Real.log R))*criticalLog R t := by
  have hr := ht.trans_le htR
  have hs := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq (mul_pos hM ht).le] at hs
  have hi : (Real.sqrt s)⁻¹ ≤ M⁻¹/t := by
    rw [div_eq_mul_inv,← mul_inv]
    exact inv_anti₀ (mul_pos hM ht) hs
  have hb : 1+(Real.sqrt s)⁻¹ ≤ (R+M⁻¹)/t := by
    calc
      _ ≤ 1+M⁻¹/t := by linarith
      _ = (t+M⁻¹)/t := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add htR le_rfl) ht.le
  have h := Real.log_le_log (show 0 < 1+(Real.sqrt s)⁻¹ by positivity) hb
  have hv : 0 < R+M⁻¹ := by positivity
  rw [Real.log_div hv.ne' ht.ne'] at h
  have hL := criticalLog_one ht htR
  have hD : 0 ≤ Real.log (R+M⁻¹)-Real.log R :=
    sub_nonneg.mpr (Real.log_le_log hr (le_add_of_nonneg_right (inv_nonneg.mpr hM.le)))
  calc
    _ ≤ criticalLog R t+(Real.log (R+M⁻¹)-Real.log R) := by unfold criticalLog; linarith
    _ ≤ _ := by nlinarith [mul_nonneg hD (sub_nonneg.mpr hL)]

theorem criticalLog_le_ratio {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    criticalLog R t ≤ R/t := by
  have h := Real.log_le_sub_one_of_pos (div_pos hR ht)
  rw [Real.log_div hR.ne' ht.ne'] at h
  unfold criticalLog
  linarith

end
end ExtremalKerr
