import ExtremalKerr.BoundedConvolution
import ExtremalKerr.KernelL2
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The energy bound and adjoint identity for compact spatial states. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped BoundedContinuousFunction ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]
  {k : E → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)

/-- Even nonnegative kernels of integral one exist at every positive
support radius. -/
theorem exists_even_mollifier (ε : ℝ) (hε : 0 < ε) :
    ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
      tsupport k = Metric.closedBall 0 ε ∧ (∀ x, k (-x) = k x) ∧
      (∀ x, 0 ≤ k x) ∧ (∫ x, ‖k x‖ ∂μ) = 1 := by
  let φ : ContDiffBump (0 : E) := ⟨ε/2, ε, by linarith, by linarith⟩
  refine ⟨φ.normed μ,φ.contDiff_normed,φ.hasCompactSupport_normed,φ.tsupport_normed_eq,
    φ.normed_neg,φ.nonneg_normed,?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _),φ.integral_normed]

local instance : IsNegInvariant μ := vectorHaar_isNegInvariant μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsAddHaarMeasure μ] in
private theorem lintegral_enorm_sq_eq {f : E → ℝ} (hf : Integrable (fun x => (f x)^2) μ) :
    (∫⁻ x, ‖f x‖ₑ^2 ∂μ) = ENNReal.ofReal (∫ x, (f x)^2 ∂μ) := by
  simp_rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
  exact (ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun x => sq_nonneg (f x))).symm

/-- On compactly supported states the squared spatial energy grows
by at most the square of the integral norm of the kernel. -/
theorem boundedConvolution_integral_sq_le (u : E →ᵇ ℝ) (hu : HasCompactSupport (u : E → ℝ)) :
    (∫ x, (boundedConvolution μ hk hkc u x)^2 ∂μ) ≤
      (∫ y, ‖k y‖ ∂μ)^2*(∫ x, (u x)^2 ∂μ) := by
  let v := boundedConvolution μ hk hkc u
  have hv : HasCompactSupport (v : E → ℝ) := boundedConvolution_hasCompactSupport μ hk hkc u hu
  have hi₁ := (v.continuous.pow 2).integrable_of_hasCompactSupport (μ := μ) (by simpa only [pow_two,Pi.mul_apply] using hv.mul_right (f' := (v : E → ℝ)))
  have hi₂ := (u.continuous.pow 2).integrable_of_hasCompactSupport (μ := μ) (by simpa only [pow_two,Pi.mul_apply] using hu.mul_right (f' := (u : E → ℝ)))
  have hb := hk.norm.integrable_of_hasCompactSupport hkc.norm (μ := μ)
  have h := kernel_lintegral_sq_le μ
    (K := fun z : E × E => u z.2*k (z.1-z.2))
    (b := fun x => ‖k x‖ₑ) (u := fun x => ‖u x‖ₑ) hk.measurable.enorm u.continuous.measurable.enorm
    (fun x y => by rw [enorm_mul,mul_comm])
  change (∫⁻ x, ‖v x‖ₑ^2 ∂μ) ≤ (∫⁻ x, ‖k x‖ₑ ∂μ)^2 * (∫⁻ x, ‖u x‖ₑ^2 ∂μ) at h
  have hk₁ : (∫⁻ x, ‖k x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖k x‖ ∂μ) := by
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal hb (.of_forall fun _ => norm_nonneg _)).symm
  rw [lintegral_enorm_sq_eq μ hi₁,lintegral_enorm_sq_eq μ hi₂,hk₁,
    ← ENNReal.ofReal_pow (integral_nonneg fun _ => norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))).mp h

/-- An even kernel is self-adjoint in the spatial integral pairing. -/
theorem boundedConvolution_integral_swap (he : ∀ x, k (-x) = k x)
    (u v : E →ᵇ ℝ) (hu : HasCompactSupport (u : E → ℝ)) (hv : HasCompactSupport (v : E → ℝ)) :
    (∫ x, u x*boundedConvolution μ hk hkc v x ∂μ) =
      ∫ x, boundedConvolution μ hk hkc u x*v x ∂μ := by
  let K (z : E × E) := u z.1*(v z.2*k (z.1-z.2))
  have hK : Continuous K := (u.continuous.comp continuous_fst).mul
    ((v.continuous.comp continuous_snd).mul (hk.comp (continuous_fst.sub continuous_snd)))
  have hS : IsCompact (tsupport (u : E → ℝ) ×ˢ tsupport (v : E → ℝ)) := hu.prod hv
  have hsupp : HasCompactSupport K := hS.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun z hz => by
      by_contra hn
      have ho : z.1 ∉ tsupport (u : E → ℝ) ∨ z.2 ∉ tsupport (v : E → ℝ) := by
        simpa only [mem_prod,not_and_or] using hn
      rcases ho with h | h
      · exact hz (by simp [K,image_eq_zero_of_notMem_tsupport h])
      · exact hz (by simp [K,image_eq_zero_of_notMem_tsupport h]))
      hS.isClosed)
  have hi := hK.integrable_of_hasCompactSupport hsupp (μ := μ.prod μ)
  have hsym (x y : E) : k (x-y) = k (y-x) := by rw [← neg_sub y x,he]
  calc
    _ = ∫ x, ∫ y, K (x,y) ∂μ ∂μ := by simp only [K,boundedConvolution_apply,integral_const_mul]
    _ = ∫ y, ∫ x, K (x,y) ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      have hpoint (x y : E) : K (x,y) = (u x*k (y-x))*v y := by simp only [K,hsym x y]; ring
      simp only [hpoint,boundedConvolution_apply,integral_mul_const]

end
end ExtremalKerr
