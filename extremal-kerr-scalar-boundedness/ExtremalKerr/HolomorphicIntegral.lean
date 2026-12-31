import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Holomorphy of a dominated parameter integral

A uniform bound on the integrand controls its derivative on a smaller
ball by Cauchy's estimate. Measurability of the derivative follows
from a sequence of difference quotients.
-/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set Filter MeasureTheory Metric
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : ℂ → X → E} {B : X → ℝ} {U : Set ℂ}

theorem derivative_measurable {z : ℂ}
    (hm : ∀ w, AEStronglyMeasurable (F w) μ)
    (hd : ∀ᵐ a ∂μ, DifferentiableAt ℂ (F · a) z) :
    AEStronglyMeasurable (fun a => deriv (F · a) z) μ := by
  let seq (n : ℕ) := z + (1/((n:ℂ)+1))
  have hz : Tendsto seq atTop (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall ?_⟩
    · simpa only [seq,add_zero] using
        tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    · intro n
      exact add_ne_left.mpr (one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a => slope (F · a) z (seq n))
  · intro n
    exact ((hm (seq n)).sub (hm z)).const_smul ((seq n-z)⁻¹)
  · filter_upwards [hd] with a ha
    exact ha.hasDerivAt.tendsto_slope.comp hz

theorem differentiable_integral (hU : IsOpen U)
    (hm : ∀ w, AEStronglyMeasurable (F w) μ)
    (hB : Integrable B μ)
    (hF : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) U ∧ ∀ w ∈ U, ‖F w a‖ ≤ B a) :
    DifferentiableOn ℂ (fun w => ∫ a, F w a ∂μ) U := by
  intro z hz
  have hn := hU.mem_nhds hz
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp hn
  let r := R/3
  have hr : 0 < r := by unfold r; positivity
  have hc (w : ℂ) (hw : w ∈ ball z r) : closedBall w r ⊆ U := by
    intro v hv
    apply hRU
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hv
    linarith [dist_triangle v w z,show 3*r = R by unfold r; ring]
  have hsub : ball z r ⊆ U := fun w hw => hc w hw (mem_closedBall_self hr.le)
  have hz' : ∀ᵐ a ∂μ, DifferentiableAt ℂ (F · a) z :=
    hF.mono fun a ha => ha.1.differentiableAt (hU.mem_nhds hz)
  have hdiff : ∀ᵐ a ∂μ, ∀ w ∈ ball z r, HasDerivAt (F · a) (deriv (F · a) w) w :=
    hF.mono fun a ha w hw => (ha.1.differentiableAt (hU.mem_nhds (hsub hw))).hasDerivAt
  have hbound : ∀ᵐ a ∂μ, ∀ w ∈ ball z r, ‖deriv (F · a) w‖ ≤ B a / r := by
    filter_upwards [hF] with a ha w hw
    rw [← cderiv_eq_deriv hU ha.1 hr (hc w hw)]
    exact norm_cderiv_le hr (fun v hv => ha.2 v (hc w hw (sphere_subset_closedBall hv)))
  have hi := hB.mono' (hm z) (hF.mono fun a ha => ha.2 z hz)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z hr) (Eventually.of_forall hm) hi (derivative_measurable hm hz')
    hbound (hB.div_const r) hdiff).2.differentiableAt.differentiableWithinAt

end
end ExtremalKerr.Radial.Endpoint
