import ExtremalKerr.SpatialMoments
import ExtremalKerr.SourceMoment

/-!
# A direct stationary solution from spatial growth bounds

Choose the lower damping parameter once, uniformly in position. At all
larger parameters the temporal flux identity gives the forced stationary
equation. Neither separate time-derivative integrability nor extra
second mixed angular derivatives are required.
-/

namespace ExtremalKerr
noncomputable section
open Set Real Filter
attribute [local instance] positivePeriod

variable {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}

theorem SpatialEstimates.states (h : SpatialEstimates M χ F)
    (hf : Joint F) (hc : Switch χ b) (hχ : Differentiable ℝ χ)
    (hχ' : Differentiable ℝ (deriv χ)) (hw : Chart.Homogeneous M F)
    (hj : Chart.SourceComponents M χ F J) (he : EnergyInequality E γ)
    (hsl : SliceEstimate M R₀ v F E) :
    ∀ᶠ s : ℝ in atTop, Chart.StationaryState M s J
      (Chart.transformed s (Chart.cut χ (Chart.lift F))) (directRing s χ F) := by
  obtain ⟨k,hk,h₀⟩ := (h.moments.and (eventually_ge_atTop (0:ℝ))).exists
  filter_upwards [h.moments,eventually_gt_atTop k,eventually_ge_atTop (γ+v+1)] with s hs hks hγ
  obtain ⟨hb,ha⟩ := hsl.end_control he hf hc hγ
  have hγ' : γ < s := by linarith [hsl.speed]
  refine ⟨fun r hr θ ht a => (hs r hr θ ht a).2,?_,?_,hb,ha⟩
  · intro r hr θ ht a
    exact hj.stationary hw hc hχ hχ' hr ht a h₀ hks
      (hk r hr θ ht a).1 (hs r hr θ ht a).1
  · intro r hr θ ht a
    exact Chart.directRing_apply (switchedRing_int hf hc
      (he.growth hsl.control) hγ' hr ht) a

end
end ExtremalKerr

