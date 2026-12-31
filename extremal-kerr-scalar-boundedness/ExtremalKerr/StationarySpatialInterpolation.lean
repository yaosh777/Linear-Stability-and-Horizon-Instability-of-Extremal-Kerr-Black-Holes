import ExtremalKerr.StationaryMollifiedJetBounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Interpolation between compact spatial derivatives in squared integral norm. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- One constant spatial derivative is controlled in squared integral
norm by the geometric mean of the squared norms at orders zero and two. -/
theorem integral_sq_directional_interpolation {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (a : E) :
    (∫ x, (directional a f x)^2 ∂μ)^2 ≤
      (∫ x, (f x)^2 ∂μ) * ∫ x, (directional a (directional a f) x)^2 ∂μ := by
  let g := directional a f
  let h := directional a g
  have hg : ContDiff ℝ ∞ g := directional_smooth hf a
  have hh : ContDiff ℝ ∞ h := directional_smooth hg a
  have hgc : HasCompactSupport g := hfc.fderiv_apply ℝ a
  have hhc : HasCompactSupport h := hgc.fderiv_apply ℝ a
  have hi₁ : Integrable (fun x => f x*h x) μ :=
    (hf.continuous.mul hh.continuous).integrable_of_hasCompactSupport hfc.mul_right
  have hi₂ : Integrable (fun x => g x*g x) μ :=
    (hg.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_right
  have hi₃ : Integrable (fun x => f x*g x) μ :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₂ hi₁ hi₃
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  have he : (∫ x, (g x)^2 ∂μ) = -(∫ x, f x*h x ∂μ) := by
    change (∫ x, f x*h x ∂μ) = -(∫ x, g x*g x ∂μ) at hIBP
    simp_rw [pow_two]
    linarith only [hIBP]
  have hf₂ : MemLp (fun x => |f x|) (ENNReal.ofReal 2) μ := hf.continuous.abs.memLp_of_hasCompactSupport hfc.abs
  have hh₂ : MemLp (fun x => |h x|) (ENNReal.ofReal 2) μ := hh.continuous.abs.memLp_of_hasCompactSupport hhc.abs
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall fun x => abs_nonneg (f x)) (.of_forall fun x => abs_nonneg (h x)) hf₂ hh₂
  have hBound : (∫ x, (g x)^2 ∂μ) ≤ Real.sqrt (∫ x, (f x)^2 ∂μ)*Real.sqrt (∫ x, (h x)^2 ∂μ) := by
    rw [he]
    calc
      _ ≤ ‖∫ x, f x*h x ∂μ‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
      _ ≤ ∫ x, ‖f x*h x‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, |f x| * |h x| ∂μ := by simp only [Real.norm_eq_abs,abs_mul]
      _ ≤ _ := by simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using hCS
  have ht := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hBound 2
  rwa [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at ht

/-- A uniform squared-integral Cauchy estimate for the values, together
with uniform derivative bounds, yields the same Cauchy property for
each finite word of derivatives. -/
theorem uniformDirectionalCauchy_of_valueCauchy (d : B → E) (u : ℕ → ℝ → E → ℝ)
    {T : ℝ} (hu : ∀ m t, ContDiff ℝ ∞ (u m t))
    (huc : ∀ m t, HasCompactSupport (u m t))
    (hBound : ∀ w : List B, ∃ A : ℝ, 0 ≤ A ∧ ∀ m n t, t ∈ Icc 0 T →
      (∫ x, (iterDirectional d w (fun y => u m t y-u n t y) x)^2 ∂μ) ≤ A)
    (h₀ : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ∀ t ∈ Icc 0 T,
      (∫ x, (u m t x-u n t x)^2 ∂μ) ≤ δ)
    (w : List B) :
    ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ∀ t ∈ Icc 0 T,
      (∫ x, (iterDirectional d w (fun y => u m t y-u n t y) x)^2 ∂μ) ≤ δ := by
  induction w with
  | nil => exact h₀
  | cons b w ih =>
      intro δ hδ
      obtain ⟨A,hA,hBound₂⟩ := hBound (b::b::w)
      have hA₁ : 0 < A+1 := by positivity
      obtain ⟨N,hN⟩ := ih (δ^2/(A+1)) (div_pos (sq_pos_of_pos hδ) hA₁)
      refine ⟨N,fun m n hm hn t ht => ?_⟩
      let f : E → ℝ := iterDirectional d w (fun y => u m t y-u n t y)
      have hf : ContDiff ℝ ∞ f := iterDirectional_smooth d w ((hu m t).sub (hu n t))
      have hfc : HasCompactSupport f := iterDirectional_hasCompactSupport d w ((huc m t).sub (huc n t))
      apply le_of_sq_le_sq _ hδ.le
      change (∫ x, (directional (d b) f x)^2 ∂μ)^2 ≤ δ^2
      calc
        _ ≤ (∫ x, (f x)^2 ∂μ) * ∫ x, (directional (d b) (directional (d b) f) x)^2 ∂μ :=
          integral_sq_directional_interpolation μ hf hfc (d b)
        _ ≤ (δ^2/(A+1))*A := mul_le_mul (hN m n hm hn t ht) (hBound₂ m n t ht)
          (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ ≤ (δ^2/(A+1))*(A+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = _ := div_mul_cancel₀ _ hA₁.ne'

end
end ExtremalKerr.StationarySymmetricSystem
