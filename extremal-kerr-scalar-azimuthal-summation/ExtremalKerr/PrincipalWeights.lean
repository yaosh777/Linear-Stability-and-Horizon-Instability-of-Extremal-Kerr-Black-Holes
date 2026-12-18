import ExtremalKerr.Boundary
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Principal branches at the two scalar thresholds

For q = −i(z−c), the closed upper half-plane becomes Re q ≥ 0.
The two square-root terms lie in the same sector, so their sum does
not cancel.  All estimates include the case of coincident centers.
-/

namespace ExtremalKerr.Projection
noncomputable section
open Complex
open scoped Real

def rootTerm (q : ℂ) := q ^ ((-1/2 : ℝ) : ℂ)
def logTerm (q : ℂ) := Complex.log (1 + q⁻¹)

variable {q : ℂ}

theorem shifted (hq : 0 ≤ q.re) {a : ℝ} (ha : 0 ≤ a) :
    a ≤ ‖(a:ℂ) + q‖ ∧ ‖q‖ ≤ ‖(a:ℂ) + q‖ := by
  constructor
  · apply le_trans _ (Complex.re_le_norm _)
    simp only [add_re,ofReal_re]
    exact le_add_of_nonneg_right hq
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,normSq_apply,add_re,ofReal_re,add_im,ofReal_im]
    nlinarith

theorem right_slit (hq : 0 ≤ q.re) (hne : q ≠ 0) : q ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hq.eq_or_lt with he|he
  · exact Or.inr fun hi => hne (Complex.ext he.symm hi)
  · exact Or.inl he

theorem inv_right (hq : 0 ≤ q.re) : 0 ≤ q⁻¹.re := by
  rw [inv_re]
  exact div_nonneg hq (normSq_nonneg q)

theorem root_real (hq : 0 ≤ q.re) (hne : q ≠ 0) :
    ‖q‖ ^ (-1/2 : ℝ) ≤ 2*(rootTerm q).re := by
  have hc : 1/2 ≤ Real.cos ((Complex.log q * ((-1/2:ℝ):ℂ)).im) := by
    rw [mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,log_im,
      ← Real.cos_abs, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul]
    norm_num
    linarith [abs_arg_le_pi_div_two_iff.mpr hq,Real.pi_pos]
  rw [← norm_cpow_real,rootTerm,cpow_def_of_ne_zero hne,Complex.norm_exp,Complex.exp_re]
  nlinarith [mul_nonneg (Real.exp_pos (Complex.log q * ((-1/2:ℝ):ℂ)).re).le
    (sub_nonneg.mpr hc)]

theorem log_norm_upper (hq : 1 ≤ ‖q‖) :
    ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [log_re,log_im,abs_of_nonneg (Real.log_nonneg hq)]
  exact add_le_add le_rfl (abs_arg_le_pi _)

theorem log_comparison (hq : 0 ≤ q.re) (hne : q ≠ 0) :
    logPlusInv ‖q‖ ≤ (logTerm q).re ∧
    ‖logTerm q‖ ≤ logPlusInv ‖q‖ + 1 + Real.pi := by
  have hp := norm_pos_iff.mpr hne
  have hs := shifted (inv_right hq) (by norm_num : (0:ℝ) ≤ 1)
  rw [ofReal_one, norm_inv] at hs
  unfold logTerm
  constructor
  · rw [log_re,logPlusInv]
    apply max_le (Real.log_nonneg hs.1)
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) hs.2
  · apply (log_norm_upper hs.1).trans
    apply add_le_add _ le_rfl
    have ht := norm_add_le (1:ℂ) q⁻¹
    rw [norm_one,norm_inv] at ht
    have hl : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    rcases le_total 1 ‖q‖⁻¹ with ha|ha
    · have hb := Real.log_le_log (one_pos.trans_le hs.1)
        (show ‖1+q⁻¹‖ ≤ 2*‖q‖⁻¹ by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_inv] at hb
      exact hb.trans (by unfold logPlusInv; linarith [le_max_right 0 (-Real.log ‖q‖)])
    · have hb := Real.log_le_log (one_pos.trans_le hs.1)
        (show ‖1+q⁻¹‖ ≤ 2 by linarith)
      exact (hb.trans hl).trans (le_add_of_nonneg_left (le_max_left _ _))

theorem root_diff (hq : 0 ≤ q.re) (hne : q ≠ 0) :
    DifferentiableAt ℂ rootTerm q :=
  (differentiableAt_id (𝕜 := ℂ) (x := q)).cpow_const (right_slit hq hne)

theorem log_diff (hq : 0 ≤ q.re) (hne : q ≠ 0) :
    DifferentiableAt ℂ logTerm q := by
  have h : DifferentiableAt ℂ (fun w : ℂ => 1 + w⁻¹) q := by fun_prop (disch := assumption)
  apply h.clog
  apply mem_slitPlane_iff.mpr
  exact Or.inl (by simp only [add_re,one_re]; linarith [inv_right hq])

end
end ExtremalKerr.Projection
