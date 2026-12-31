import ExtremalKerr.BoundedConvolution
import ExtremalKerr.StationarySystemHigherCommute

/-! Spatial derivatives of convolution with a smooth compact kernel. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution ContDiff BoundedContinuousFunction

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial differentiation preserves compact support. -/
theorem iterDirectional_hasCompactSupport (d : B → E) (w : List B)
    {f : E → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (iterDirectional d w f) := by
  induction w with
  | nil => exact hf
  | cons b w ih => exact ih.fderiv_apply ℝ (d b)

omit [NormedSpace ℝ E] in
/-- A continuous compactly supported scalar function as a bounded
continuous function, with its original pointwise values. -/
def compactBoundedFunction {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) : E →ᵇ ℝ := by
  let hB := hfc.isCompact.bddAbove_image (f := fun x => ‖f x‖) hf.norm.continuousOn
  exact BoundedContinuousFunction.ofNormedAddCommGroup f hf (max 0 hB.choose) fun x => by
    by_cases hx : x ∈ tsupport f
    · exact (hB.choose_spec ⟨x,hx,rfl⟩).trans (le_max_right ..)
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Package a derivative of a smooth compact state as a bounded
continuous function. -/
def boundedSpatialJet (d : B → E) (w : List B) (u : E →ᵇ ℝ)
    (hu : ContDiff ℝ ∞ (u : E → ℝ)) (huc : HasCompactSupport (u : E → ℝ)) : E →ᵇ ℝ :=
  compactBoundedFunction (iterDirectional_smooth d w hu).continuous (iterDirectional_hasCompactSupport d w huc)

@[simp]
theorem boundedSpatialJet_apply (d : B → E) (w : List B) (u : E →ᵇ ℝ)
    (hu : ContDiff ℝ ∞ (u : E → ℝ)) (huc : HasCompactSupport (u : E → ℝ)) (x : E) :
    boundedSpatialJet d w u hu huc x = iterDirectional d w (u : E → ℝ) x := rfl

section Haar

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]
  {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)

local instance : IsNegInvariant μ := vectorHaar_isNegInvariant μ

/-- For a smooth compact input, a derivative of the convolution
can be placed on the input instead of on the smoothing kernel. -/
theorem directional_boundedConvolution_input (u : E →ᵇ ℝ)
    (hu : ContDiff ℝ ∞ (u : E → ℝ)) (huc : HasCompactSupport (u : E → ℝ)) (a x : E) :
    directional a (fun y => boundedConvolution μ hk.continuous hkc u y) x =
      ∫ y, directional a (u : E → ℝ) y * k (x-y) ∂μ := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let p : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
  have hloc := hk.continuous.locallyIntegrable (μ := μ)
  have hu₁ : ContDiff ℝ 1 (u : E → ℝ) := hu.of_le (by simp)
  have hd := huc.hasFDerivAt_convolution_left L hu₁ hloc x
  have hi := (huc.fderiv ℝ).convolutionExists_left (L.precompL E)
    (hu₁.continuous_fderiv one_ne_zero) hloc x
  change fderiv ℝ ((u : E → ℝ) ⋆[L, μ] k) x a = _
  rw [hd.fderiv]
  change p (∫ y, L.precompL E (fderiv ℝ (u : E → ℝ) y) (k (x-y)) ∂μ) = _
  rw [← p.integral_comp_comm hi]
  rfl

/-- All iterated derivatives can be placed on the compact kernel.
This form supplies a bounded operator at each fixed smoothing scale. -/
theorem iterDirectional_boundedConvolution_kernel (d : B → E) (w : List B) (u : E →ᵇ ℝ) (x : E) :
    iterDirectional d w (fun y => boundedConvolution μ hk.continuous hkc u y) x =
      boundedConvolution μ (iterDirectional_smooth d w hk).continuous
        (iterDirectional_hasCompactSupport d w hkc) u x := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
      change directional (d b) (iterDirectional d w (fun y => boundedConvolution μ hk.continuous hkc u y)) x = _
      rw [funext ih]
      exact fderiv_boundedConvolution μ ((iterDirectional_smooth d w hk).of_le (by simp))
        (iterDirectional_hasCompactSupport d w hkc) u (d b) x

/-- All iterated derivatives can instead be placed on the compact
input. With this representation the convolution energy bound uses
only the integral norm of the original kernel. -/
theorem iterDirectional_boundedConvolution_input (d : B → E) (w : List B) (u : E →ᵇ ℝ)
    (hu : ContDiff ℝ ∞ (u : E → ℝ)) (huc : HasCompactSupport (u : E → ℝ)) (x : E) :
    iterDirectional d w (fun y => boundedConvolution μ hk.continuous hkc u y) x =
      boundedConvolution μ hk.continuous hkc (boundedSpatialJet d w u hu huc) x := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
      change directional (d b) (iterDirectional d w (fun y => boundedConvolution μ hk.continuous hkc u y)) x = _
      rw [funext ih]
      exact directional_boundedConvolution_input μ hk hkc (boundedSpatialJet d w u hu huc)
        (iterDirectional_smooth d w hu) (iterDirectional_hasCompactSupport d w huc) (d b) x

end Haar
end
end ExtremalKerr.StationarySymmetricSystem
