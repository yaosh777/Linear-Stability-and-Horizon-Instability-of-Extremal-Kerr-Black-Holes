import ExtremalKerr.Current
import Mathlib.Analysis.Real.Sqrt

/-! Quantitative separation of two radial solutions by opposite currents. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex
open scoped ComplexConjugate

theorem determinant_current (γ f df g dg : ℂ) :
    (γ * conj f * conj g * wr f df g dg).im =
      ‖f‖^2 * current γ g dg - ‖g‖^2 * current γ f df := by
  have he : γ * conj f * conj g * wr f df g dg =
      ↑(normSq f) * (γ * conj g * dg) - ↑(normSq g) * (γ * conj f * df) := by
    rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self, wr]
    ring
  rw [he]
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    normSq_eq_norm_sq, current]

theorem wronskian_lower {γ f df g dg : ℂ} (hγ : ‖γ‖ = 1)
    (hf : current γ f df < 0) (hg : 0 < current γ g dg) :
    2 * Real.sqrt (-current γ f df * current γ g dg) ≤ ‖wr f df g dg‖ := by
  have hfn : f ≠ 0 := by intro h; simp [h,current] at hf
  have hgn : g ≠ 0 := by intro h; simp [h,current] at hg
  have ha := Real.sq_sqrt (neg_nonneg.mpr hf.le)
  have hb := Real.sq_sqrt hg.le
  have hc := Complex.abs_im_le_norm (γ * conj f * conj g * wr f df g dg)
  have hh := (le_abs_self _).trans hc
  rw [determinant_current, norm_mul, norm_mul, norm_mul, hγ, one_mul, norm_conj, norm_conj] at hh
  apply (mul_le_mul_iff_right₀ (mul_pos (norm_pos_iff.mpr hfn) (norm_pos_iff.mpr hgn))).mp
  rw [Real.sqrt_mul (neg_nonneg.mpr hf.le)]
  refine le_trans ?_ hh
  have hs := sq_nonneg (‖f‖ * Real.sqrt (current γ g dg) -
    ‖g‖ * Real.sqrt (-current γ f df))
  rw [sub_sq, mul_pow, mul_pow, ha, hb] at hs
  linarith

end
end ExtremalKerr.Radial

