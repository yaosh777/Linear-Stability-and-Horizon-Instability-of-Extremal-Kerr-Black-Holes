import ExtremalKerr.TemporalTransform
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Commuting a spatial derivative with the real exponentially damped integral. -/

namespace ExtremalKerr
noncomputable section
open Real MeasureTheory Filter Set Topology

def majorTime (B γ s : ℝ) :=
  (Ioi (0:ℝ)).indicator (fun t => B * exp ((γ-s)*t))

theorem majorTime_int {B γ s : ℝ} (hs : γ < s) : Integrable (majorTime B γ s) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).const_mul B)

theorem ExponentialOrder.dom {B γ s : ℝ} {f : ℝ → ℂ}
    (hf : ExponentialOrder f B γ 0) (t : ℝ) : ‖damp s f t‖ ≤ majorTime B γ s t := by
  unfold majorTime
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht),damp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (hf.future t ht) (exp_pos _).le).trans
    rw [mul_left_comm, ← Real.exp_add,show -s*t+γ*t = (γ-s)*t by ring]
  · rw [indicator_of_notMem (by exact ht : t ∉ Ioi 0),damp,hf.past t (not_lt.mp ht),
      mul_zero,norm_zero]

/-- A common local rate and constant for the derivative. Its spatial
neighborhood may be arbitrarily small and may depend on the point. -/
def ControlledDerivative (s x : ℝ) (u v : ℝ → ℝ → ℂ) : Prop :=
  ∃ B γ : ℝ, γ < s ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U,
    Continuous (u y) ∧ ExponentialOrder (v y) B γ 0 ∧
      ∀ t, HasDerivAt (fun w => u w t) (v y t) y

theorem ControlledDerivative.transform {s x : ℝ} {u v : ℝ → ℝ → ℂ}
    (h : ControlledDerivative s x u v) (hi : Integrable (damp s (u x))) :
    Integrable (damp s (v x)) ∧
    HasDerivAt (fun y => moment s (u y)) (moment s (v x)) x := by
  obtain ⟨B,γ,hγ,U,hU,h⟩ := h
  have hf : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (damp s (u y)) volume := by
    filter_upwards [hU] with y hy
    have hu := (h y hy).1
    exact (show Continuous (damp s (u y)) by unfold damp; fun_prop).aestronglyMeasurable
  have hv := ((h x (mem_of_mem_nhds hU)).2.1.integrable hγ).aestronglyMeasurable
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y => damp s (u y)) (F' := fun y => damp s (v y)) (bound := majorTime B γ s)
    hU hf hi hv (ae_of_all _ fun t y hy => (h y hy).2.1.dom t)
    (majorTime_int hγ) (ae_of_all _ fun t y hy =>
      ((h y hy).2.2 t).const_mul (exp (-s*t):ℂ))

end
end ExtremalKerr

