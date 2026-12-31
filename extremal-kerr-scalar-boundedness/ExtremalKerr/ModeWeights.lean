import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Azimuthal weights in the absolute inversion argument

The late-time weight is exactly log(2+m*)^(5/2)/m* from the paper,
including the mode m=0. The short-time estimate uses 1/m* instead.
-/

namespace ExtremalKerr
noncomputable section
open Real

def scale (m : ℤ) : ℝ := 1 + |(m : ℝ)|
def late (m : ℤ) : ℝ := (log (2 + scale m)) ^ (5 / 2 : ℝ) / scale m
def early (m : ℤ) : ℝ := 1 / scale m

theorem one_le_scale (m : ℤ) : 1 ≤ scale m := le_add_of_nonneg_right (abs_nonneg _)
theorem scale_pos (m : ℤ) : 0 < scale m := lt_of_lt_of_le one_pos (one_le_scale m)
theorem early_nonneg (m : ℤ) : 0 ≤ early m := (one_div_pos.mpr (scale_pos m)).le
theorem late_nonneg (m : ℤ) : 0 ≤ late m := by
  have hl := Real.log_nonneg (show 1 ≤ 2 + scale m by linarith [one_le_scale m])
  exact div_nonneg (Real.rpow_nonneg hl _) (scale_pos m).le

theorem scale_sq_le (m : ℤ) : scale m ^ 2 ≤ 2 * (1 + (m : ℝ)^2) := by
  unfold scale
  nlinarith [sq_nonneg (1 - |(m : ℝ)|), sq_abs (m : ℝ)]

theorem scale_series {p : ℝ} (hp : 1 < p) :
    Summable (fun m : ℤ => 1 / scale m ^ p) := by
  have hn : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) := by
    convert (Real.summable_one_div_nat_add_rpow 1 p).mpr hp using 1
    funext n
    rw [abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  apply Summable.of_nat_of_neg
  · simpa [scale, add_comm] using hn
  · simpa [scale, add_comm] using hn

theorem early_sq_summable : Summable (fun m : ℤ => early m ^ 2) := by
  simpa [early, div_pow] using (scale_series (p := 2) (by norm_num))

theorem log_power_bound {x : ℝ} (hx : 1 ≤ x) :
    Real.log (2+x) ≤ 10 * x ^ (1/10 : ℝ) := by
  have hp : 0 < x := lt_of_lt_of_le one_pos hx
  have ha := Real.log_le_log (by positivity : 0 < 2+x) (show 2+x ≤ 3*x by linarith)
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hp.ne'] at ha
  have hb := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1/10))
  rw [Real.log_rpow hp] at hb
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem late_sq_bound (m : ℤ) :
    late m ^ 2 ≤ 10^5 * (1 / scale m ^ (3/2 : ℝ)) := by
  have hp := scale_pos m
  have hl := Real.log_nonneg (show 1 ≤ 2 + scale m by linarith [one_le_scale m])
  have he : ((log (2 + scale m)) ^ (5/2 : ℝ)) ^ 2 = log (2 + scale m) ^ 5 := by
    rw [← Real.rpow_mul_natCast hl, ← Real.rpow_natCast _ 5]
    norm_num
  have hx : (scale m ^ (1/10 : ℝ)) ^ 5 / scale m ^ 2 =
      1 / scale m ^ (3/2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub_natCast hp.ne',
      show (1/10:ℝ) * (↑(5:ℕ):ℝ) - (↑(2:ℕ):ℝ) = -(3/2) by norm_num,
      Real.rpow_neg hp.le, one_div]
  unfold late
  rw [div_pow, he]
  calc
    _ ≤ (10 * scale m ^ (1/10 : ℝ)) ^ 5 / scale m ^ 2 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hl (log_power_bound (one_le_scale m)) 5) (sq_nonneg _)
    _ = _ := by rw [mul_pow, mul_div_assoc, hx]

theorem late_sq_summable : Summable (fun m : ℤ => late m ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) late_sq_bound
    ((scale_series (p := 3/2) (by norm_num)).mul_left (10^5))

/-- A version of ℓ² control which cannot hold vacuously through a divergent tsum. -/
def SquareBudget (f : ℤ → ℝ) (E : ℝ) : Prop :=
  0 ≤ E ∧ (∀ m, 0 ≤ f m) ∧ ∀ s : Finset ℤ, ∑ m ∈ s, f m ^ 2 ≤ E ^ 2

def l2size (w : ℤ → ℝ) : ℝ := √(∑' m, w m ^ 2)

/-- Cauchy-Schwarz at finite truncations followed by unconditional summation. -/
theorem weighted_sum {w f : ℤ → ℝ} {E : ℝ}
    (hw : ∀ m, 0 ≤ w m) (hs : Summable (fun m => w m ^ 2))
    (hf : SquareBudget f E) :
    Summable (fun m => w m * f m) ∧
    (∑' m, w m * f m) ≤ l2size w * E := by
  have hb (s : Finset ℤ) : ∑ m ∈ s, w m * f m ≤ l2size w * E := by
    have h1 := s.sum_mul_sq_le_sq_mul_sq w f
    have h2 := hs.sum_le_tsum s (fun i _ => sq_nonneg (w i))
    have h3 := mul_le_mul h2 (hf.2.2 s)
      (Finset.sum_nonneg (fun m _ => sq_nonneg _)) (tsum_nonneg (fun m => sq_nonneg _))
    have h4 := Real.le_sqrt_of_sq_le (h1.trans h3)
    rwa [Real.sqrt_mul (tsum_nonneg (fun i => sq_nonneg (w i))), Real.sqrt_sq hf.1] at h4
  have h := summable_of_sum_le (f := fun m => w m * f m)
    (fun m => mul_nonneg (hw m) (hf.2.1 m)) hb
  exact ⟨h, h.tsum_le_of_sum_le hb⟩

end
end ExtremalKerr

