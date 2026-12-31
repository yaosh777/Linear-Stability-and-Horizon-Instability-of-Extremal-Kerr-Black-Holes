import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Complex.Basic

/-! Norm estimates for finite orthogonal sums with mode-dependent multipliers. -/

namespace ExtremalKerr.AngularSpectral
open scoped BigOperators ComplexConjugate InnerProductSpace

theorem orthonormal_sum_norm_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : ι → E} (he : Orthonormal ℂ e) (a : ι → ℂ) :
    ‖∑ i, a i • e i‖^2 = ∑ i, ‖a i‖^2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E]
  simp only [inner_sum,inner_smul_right,he.inner_left_fintype,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.mul_conj]
  change Complex.normSq (a i) = _
  exact Complex.normSq_eq_norm_sq _

theorem orthonormal_sum_norm_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : ι → E} (he : Orthonormal ℂ e) {a : ι → ℂ} {B : ℝ} (hB : 0 ≤ B) (u : E)
    (ha : ∀ i, ‖a i‖ ≤ B*‖⟪e i,u⟫_ℂ‖) :
    ‖∑ i, a i • e i‖ ≤ B*‖u‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (mul_nonneg hB (norm_nonneg _))
  rw [orthonormal_sum_norm_sq he,mul_pow]
  calc
    _ ≤ ∑ i, B^2*‖⟪e i,u⟫_ℂ‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _
    _ = B^2*∑ i, ‖⟪e i,u⟫_ℂ‖^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.sum_inner_products_le u) (sq_nonneg _)

end ExtremalKerr.AngularSpectral
