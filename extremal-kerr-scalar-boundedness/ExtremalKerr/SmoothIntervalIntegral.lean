import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Smooth parameter integrals on a fixed compact interval. -/

namespace ExtremalKerr
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in the first argument of a function of a vector and an
integration variable. -/
def parametricFDeriv (f : E × ℝ → F) (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [ProperSpace E] in
private theorem parametricFDeriv_smooth {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (parametricFDeriv f) := by
  unfold parametricFDeriv
  exact (hf.fderiv_right (by simp)).clm_comp contDiff_const

/-- The Fréchet derivative of a smooth compact-interval integral is the
integral of the parameter derivative. -/
theorem hasFDerivAt_parametric_intervalIntegral {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (x : E) :
    HasFDerivAt (fun y => ∫ t in a..b, f (y,t))
      (∫ t in a..b, parametricFDeriv f (x,t)) x := by
  have hg := (parametricFDeriv_smooth hf).continuous
  have hs : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds _ zero_lt_one
  have hf₀ (y : E) : Continuous (fun t => f (y,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hg₀ (y : E) : Continuous (fun t => parametricFDeriv f (y,t)) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have hK := (isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => f (y,t)) (F' := fun y t => parametricFDeriv f (y,t))
    (bound := fun _ => C) hs
  · exact Eventually.of_forall fun y => (hf₀ y).aestronglyMeasurable
  · exact (hf₀ x).intervalIntegrable _ _
  · exact (hg₀ x).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy =>
      hC (y,t) ⟨Metric.ball_subset_closedBall hy,uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ y _ => ?_
    have hsect : HasFDerivAt (fun z : E => (z,t)) (ContinuousLinearMap.inl ℝ E ℝ) y := by
      have he : ContinuousLinearMap.inl ℝ E ℝ =
          (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) := by
        ext z <;> rfl
      rw [he]
      exact (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact ((hf.differentiable (by simp) (y,t)).hasFDerivAt.comp y hsect)

/-- Integration in the second variable over a bounded interval preserves
smoothness in the parameter. -/
theorem contDiff_parametric_intervalIntegral {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b, f (y,t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    have hd : Differentiable ℝ (fun y => ∫ t in a..b, f (y,t)) :=
      fun x => (hasFDerivAt_parametric_intervalIntegral hf a b x).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    have hd (x : E) := hasFDerivAt_parametric_intervalIntegral hf a b x
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt,?_,?_⟩
    · simp
    · have he : fderiv ℝ (fun y => ∫ t in a..b, f (y,t)) =
          fun x => ∫ t in a..b, parametricFDeriv f (x,t) :=
        funext fun x => (hd x).fderiv
      rw [he]
      exact ih (parametricFDeriv_smooth hf)

end
end ExtremalKerr
