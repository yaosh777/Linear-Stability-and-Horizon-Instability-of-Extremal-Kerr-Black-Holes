import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Convolution by a fixed compact kernel as an operator on bounded
continuous functions. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- Haar measure on a finite-dimensional real vector space is
invariant under negation. -/
theorem vectorHaar_isNegInvariant : IsNegInvariant μ := ⟨by
  change Measure.map (fun x : E => -x) μ = μ
  have h := map_addHaar_smul μ (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))
  simpa only [neg_one_smul,abs_inv,abs_pow,abs_neg,abs_one,one_pow,inv_one,
    ENNReal.ofReal_one,one_smul] using h⟩

local instance : IsNegInvariant μ := vectorHaar_isNegInvariant μ

variable {k : E → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)

include hk hkc in
private theorem bounded_convolution_le (u : E →ᵇ ℝ) (x : E) :
    ‖((u : E → ℝ) ⋆[mul ℝ ℝ, μ] k) x‖ ≤ (∫ y, ‖k y‖ ∂μ)*‖u‖ := by
  have hi : Integrable (fun y => ‖k (x-y)‖) μ :=
    (hk.norm.integrable_of_hasCompactSupport hkc.norm).comp_sub_left x
  rw [convolution_mul]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ y, ‖k (x-y)‖*‖u‖ ∂μ := by
      have he := hkc.convolutionExists_right (mul ℝ ℝ) (u.continuous.locallyIntegrable (μ := μ)) hk x
      apply integral_mono he.norm (hi.mul_const _)
      intro y
      change ‖u y*k (x-y)‖ ≤ ‖k (x-y)‖*‖u‖
      rw [norm_mul,mul_comm ‖u y‖]
      exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const,integral_sub_left_eq_self (fun y => ‖k y‖) μ x]

/-- Convolution, with the function as the first factor and the
regularizing kernel as the second. Its norm is at most the kernel's
integral norm. -/
def boundedConvolution : (E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ) := by
  let F (u : E →ᵇ ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup
    ((u : E → ℝ) ⋆[mul ℝ ℝ, μ] k)
    (hkc.continuous_convolution_right (mul ℝ ℝ) u.continuous.locallyIntegrable hk)
    ((∫ y, ‖k y‖ ∂μ)*‖u‖) (bounded_convolution_le μ hk hkc u)
  let A : (E →ᵇ ℝ) →ₗ[ℝ] (E →ᵇ ℝ) :=
    { toFun := F
      map_add' := fun u v => by
        ext x
        exact (hkc.convolutionExists_right (mul ℝ ℝ) (u.continuous.locallyIntegrable (μ := μ)) hk x).add_distrib
          (hkc.convolutionExists_right (mul ℝ ℝ) v.continuous.locallyIntegrable hk x)
      map_smul' := fun b u => by
        ext x
        exact congrFun (smul_convolution (L := mul ℝ ℝ) (μ := μ) (f := (u : E → ℝ)) (g := k) (y := b)) x }
  apply A.mkContinuous (∫ y, ‖k y‖ ∂μ)
  intro u
  exact (BoundedContinuousFunction.norm_le (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (norm_nonneg u))).mpr (bounded_convolution_le μ hk hkc u)

theorem boundedConvolution_apply (u : E →ᵇ ℝ) (x : E) :
    boundedConvolution μ hk hkc u x = ∫ y, u y*k (x-y) ∂μ := rfl

theorem boundedConvolution_norm_le (u : E →ᵇ ℝ) :
    ‖boundedConvolution μ hk hkc u‖ ≤ (∫ y, ‖k y‖ ∂μ)*‖u‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (norm_nonneg u))).mpr (bounded_convolution_le μ hk hkc u)

theorem boundedConvolution_smooth {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (u : E →ᵇ ℝ) : ContDiff ℝ ∞ (fun x => boundedConvolution μ hk.continuous hkc u x) :=
  hkc.contDiff_convolution_right (mul ℝ ℝ) u.continuous.locallyIntegrable hk

theorem boundedConvolution_hasCompactSupport (u : E →ᵇ ℝ) (hu : HasCompactSupport (u : E → ℝ)) :
    HasCompactSupport (fun x => boundedConvolution μ hk hkc u x) :=
  hu.convolution (mul ℝ ℝ) hkc

/-- A fixed-direction derivative of a regularized function is
convolution with the directional derivative of the kernel. -/
theorem fderiv_boundedConvolution {k : E → ℝ} (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (u : E →ᵇ ℝ) (d x : E) :
    fderiv ℝ (fun z => boundedConvolution μ hk.continuous hkc u z) x d =
      ∫ y, u y * fderiv ℝ k (x-y) d ∂μ := by
  let L := mul ℝ ℝ
  let p : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ d
  have hu := u.continuous.locallyIntegrable (μ := μ)
  have hd := hkc.hasFDerivAt_convolution_right L hu hk x
  have hi := (hkc.fderiv ℝ).convolutionExists_right (L.precompR E)
    hu (hk.continuous_fderiv one_ne_zero) x
  change fderiv ℝ ((u : E → ℝ) ⋆[L, μ] k) x d = _
  rw [hd.fderiv]
  change p (∫ y, L.precompR E (u y) (fderiv ℝ k (x-y)) ∂μ) = _
  rw [← p.integral_comp_comm hi]
  rfl

end
end ExtremalKerr
