import ExtremalKerr.EndpointNormalForm
import ExtremalKerr.PrincipalWeights

/-!
# Estimates on the straight outward integration path

In the coordinate w = −ikz the leading outgoing exponential is e^(−w).
Translation by a nonnegative real number remains in the right
half-plane and increases the modulus.
-/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex

def region (s : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ s ≤ ‖z‖}
def shift (z : ℂ) (t : ℝ) := z + (t:ℂ)

variable {z k b c lam : ℂ} {s t : ℝ}

theorem shift_re (z : ℂ) (t : ℝ) : (shift z t).re = z.re+t := by simp [shift]

theorem shift_lower (hz : 0 ≤ z.re) (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖shift z t‖ ∧ t ≤ ‖shift z t‖ := by
  simpa only [shift,add_comm z _ ,and_comm] using Projection.shifted hz ht

theorem shift_sum (hz : 0 ≤ z.re) (ht : 0 ≤ t) : ‖z‖+t ≤ 2*‖shift z t‖ := by
  obtain ⟨h₁,h₂⟩ := shift_lower hz ht
  linarith

theorem shift_mem (hz : z ∈ region s) (ht : 0 ≤ t) : shift z t ∈ region s :=
  ⟨by rw [shift_re]; exact add_nonneg hz.1 ht, hz.2.trans (shift_lower hz.1 ht).1⟩

theorem rot_eq (hk : k ≠ 0) : k/(-I*k) = I := by
  apply (div_eq_iff (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk)).2
  linear_combination k * Complex.I_sq

theorem rotate_potential (hk : k ≠ 0) (hz : z ≠ 0) :
    potential k b c lam z = (-I*k)^2 * potential I b (c*(-I*k)) lam ((-I*k)*z) := by
  have hμ : -I*k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk
  unfold potential
  calc
    _ = ((-I*k) * (I + b/((-I*k)*z) + (c*(-I*k))/(((-I*k)*z)^2)))^2 - lam/z^2 := by
      congr 1
      congr 1
      field_simp
      linear_combination z^2 * k * Complex.I_sq
    _ = _ := by field_simp

def ratio (b z : ℂ) (t : ℝ) :=
  Complex.exp (-(2*t:ℝ) + 2*I*b*(Complex.log (shift z t) - Complex.log z))
def ratioBound (b : ℂ) := Real.exp (4*Real.pi*|b.re|)

theorem ratio_estimate_with_log_growth {a : ℝ} (hb : -a ≤ b.im)
    (hz : 0 ≤ z.re) (hn : z ≠ 0) (ht : 0 ≤ t) :
    ‖ratio b z t‖ ≤ ratioBound b*Real.exp (-2*t)*
      Real.exp (2*a*(Real.log ‖shift z t‖-Real.log ‖z‖)) := by
  have hp := norm_pos_iff.mpr hn
  have hlog : 0 ≤ Real.log ‖shift z t‖ - Real.log ‖z‖ :=
    sub_nonneg.mpr (Real.log_le_log hp (shift_lower hz ht).1)
  have ha : |(shift z t).arg - z.arg| ≤ 2*Real.pi := by
    calc
      _ ≤ |(shift z t).arg| + |z.arg| := abs_sub _ _
      _ ≤ _ := by linarith [abs_arg_le_pi (shift z t),abs_arg_le_pi z]
  have h₁ : -(b.re * ((shift z t).arg - z.arg)) ≤ |b.re| * (2*Real.pi) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right hb hlog
  rw [ratio,Complex.norm_exp,ratioBound,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [add_re,mul_re,mul_im,I_re,I_im,neg_re,ofReal_re,sub_re,sub_im,log_re,log_im]
  norm_num
  linarith

theorem ratio_estimate (hb : 0 ≤ b.im) (hz : 0 ≤ z.re) (hn : z ≠ 0) (ht : 0 ≤ t) :
    ‖ratio b z t‖ ≤ ratioBound b * Real.exp (-2*t) := by
  simpa only [neg_zero,mul_zero,zero_mul,Real.exp_zero,mul_one] using
    ratio_estimate_with_log_growth (a := 0) (by rwa [neg_zero]) hz hn ht

/-- A negative Coulomb damping as low as `-1` uses up at most two
inverse-radius powers. The full kernel retains its exponential majorant. -/
theorem ratio_div_sq_estimate (hb : -1 ≤ b.im) (hz : 0 ≤ z.re) (hn : z ≠ 0) (ht : 0 ≤ t) :
    ‖ratio b z t‖/‖shift z t‖^2 ≤ ratioBound b*Real.exp (-2*t)/‖z‖^2 := by
  have hz₀ := norm_pos_iff.mpr hn
  have hw₀ := hz₀.trans_le (shift_lower hz ht).1
  have h := ratio_estimate_with_log_growth (a := 1) hb hz hn ht
  have hExp : Real.exp (2*(Real.log ‖shift z t‖-Real.log ‖z‖)) =
      (‖shift z t‖/‖z‖)^2 := by
    rw [two_mul,Real.exp_add,Real.exp_sub,Real.exp_log hw₀,Real.exp_log hz₀,pow_two]
  rw [mul_one,hExp] at h
  calc
    _ ≤ (ratioBound b*Real.exp (-2*t)*(‖shift z t‖/‖z‖)^2)/‖shift z t‖^2 :=
      div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by field_simp [hw₀.ne',hz₀.ne']

def residualBound (k b c lam : ℂ) := ‖2*k*c-lam-I*b‖ + ‖2*b*c‖ + ‖c^2‖

theorem residual_estimate (hz : 1 ≤ ‖z‖) :
    ‖residual k b c lam z‖ ≤ residualBound k b c lam / ‖z‖^2 := by
  have hp : 0 < ‖z‖ := one_pos.trans_le hz
  have hpow (j : ℕ) (hj : 2 ≤ j) : ‖z‖^2 ≤ ‖z‖^j :=
    pow_le_pow_right₀ hz hj
  have hdiv (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (hj : 2 ≤ j) :
      a/‖z‖^j ≤ a/‖z‖^2 :=
    div_le_div_of_nonneg_left ha (pow_pos hp _) (hpow j hj)
  unfold residual residualBound
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_div,norm_pow z]
  rw [add_div,add_div]
  exact add_le_add (add_le_add le_rfl (hdiv _ (norm_nonneg _) 3 (by decide))) (hdiv _ (by positivity) 4 (by decide))

/-- The two inverse-radius powers of the residual offset the growth
of the Coulomb factor, leaving exponential decay in the translation. -/
theorem ratio_residual_estimate (hb : -1 ≤ b.im) (hz : 0 ≤ z.re) (hzn : 1 ≤ ‖z‖)
    (ht : 0 ≤ t) :
    ‖ratio b z t*residual I b c lam (shift z t)‖ ≤
      (ratioBound b*residualBound I b c lam/‖z‖^2)*Real.exp (-2*t) := by
  have hV := residual_estimate (k := I) (b := b) (c := c) (lam := lam)
    (hzn.trans (shift_lower hz ht).1)
  have hQ := ratio_div_sq_estimate hb hz (norm_pos_iff.mp (one_pos.trans_le hzn)) ht
  have hR : 0 ≤ residualBound I b c lam := by unfold residualBound; positivity
  rw [norm_mul]
  calc
    _ ≤ ‖ratio b z t‖*(residualBound I b c lam/‖shift z t‖^2) :=
      mul_le_mul_of_nonneg_left hV (norm_nonneg _)
    _ = (‖ratio b z t‖/‖shift z t‖^2)*residualBound I b c lam := by ring
    _ ≤ (ratioBound b*Real.exp (-2*t)/‖z‖^2)*residualBound I b c lam :=
      mul_le_mul_of_nonneg_right hQ hR
    _ = _ := by ring

end
end ExtremalKerr.Radial.Endpoint
