import ExtremalKerr.FluxLaplace
import ExtremalKerr.Forcing

/-!
# Integrability of the switched source

The zeroth source component agrees with the commutator at positive
times. It vanishes after the switch and no value at time zero affects
the integral. Thus it has a moment at every real damping parameter.
-/

namespace ExtremalKerr.Chart
noncomputable section
open Real Set Filter Topology MeasureTheory
attribute [local instance] positivePeriod

variable {M b r θ : ℝ} {χ : ℝ → ℂ} {F : Field} {J : Fin 7 → Field}

theorem SourceComponents.moment (h : SourceComponents M χ F J) (hf : Homogeneous M F)
    (hc : Switch χ b) (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ (deriv χ))
    (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a s : ℝ) :
    HasMoment s (atSpace (wave M (cut χ (lift F))) r θ a) (rhs s J r θ a) := by
  let j := damp s (atSpace (lift (J 0)) r θ a)
  have he : damp s (atSpace (wave M (cut χ (lift F))) r θ a) =ᵐ[volume]
      (Ioi 0).indicator j := by
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    rcases lt_or_gt_of_ne ht with hp|hp
    · have hv : χ =ᶠ[𝓝 t] fun _ => (0:ℂ) := by
        filter_upwards [Iio_mem_nhds hp] with x hx
        exact hc.before x (le_of_lt hx)
      rw [indicator_of_notMem (by exact not_lt.mpr hp.le : t ∉ Ioi (0:ℝ)),damp,atSpace,
        wave_cut M hχ hχ' hf.first hf.second hf.mixed,
        source_cut_constant hv,hc.before t hp.le,zero_mul,add_zero,mul_zero]
    · rw [indicator_of_mem (mem_Ioi.mpr hp),damp,atSpace,h.forcing hf hχ hχ' a hp hr hθ]
      rfl
  have hj : Continuous j := by
    have hm : Continuous (fun t => J 0 t r θ) :=
      Continuous.comp (h.continuous 0) (continuous_id'.prodMk (continuous_const.prodMk continuous_const))
    have ha : Continuous (fun t => J 0 t r θ (a : Azimuth)) :=
      (continuous_eval_const (a : Azimuth)).comp hm
    exact (show Continuous (fun t : ℝ => (exp (-s*t):ℂ)) by fun_prop).mul ha
  have ht : (Ioi 0).indicator j = (Ioc 0 b).indicator j := by
    funext t
    by_cases hp : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr hp)]
      rcases le_or_gt t b with hle|hlt
      · rw [indicator_of_mem (show t ∈ Ioc 0 b from ⟨hp,hle⟩)]
      · have hv : χ =ᶠ[𝓝 t] fun _ => (1:ℂ) := by
          filter_upwards [Ioi_mem_nhds hlt] with x hx
          exact hc.after x (le_of_lt hx)
        have hz : lift (J 0) t r θ a = 0 := by
          rw [h.values 0 t r θ a hp hr hθ]
          exact source_cut_constant hv
        rw [indicator_of_notMem (by exact fun h => hlt.not_ge h.2 : t ∉ Ioc 0 b)]
        unfold j damp atSpace
        rw [hz,mul_zero]
    · rw [indicator_of_notMem (by exact hp : t ∉ Ioi 0),
        indicator_of_notMem (by exact fun h => hp h.1 : t ∉ Ioc 0 b)]
  constructor
  · apply Integrable.congr _ he.symm
    rw [ht,integrable_indicator_iff measurableSet_Ioc]
    exact hj.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · unfold ExtremalKerr.moment rhs
    rw [integral_congr_ae he, integral_indicator measurableSet_Ioi]

theorem SourceComponents.stationary (h : SourceComponents M χ F J) (hf : Homogeneous M F)
    (hc : Switch χ b) (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ (deriv χ))
    (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) {k s : ℝ} (hk : 0 ≤ k) (hs : k < s)
    (hl : SpatialMoments k (cut χ (lift F)) r θ a)
    (hu : SpatialMoments s (cut χ (lift F)) r θ a) :
    Chart.stationary M s (transformed s (cut χ (lift F))) r θ a = rhs s J r θ a := by
  obtain ⟨hd,h₂,hm⟩ := cut_time hf.first hf.second hf.mixed hχ hχ'
  have hw := h.moment hf hc hχ hχ' hr hθ a s
  have hw' := h.moment hf hc hχ hχ' hr hθ a k
  have ht := hu.transformed_equation hl hk hs hd h₂ hm
    (momentum_past hc.before hd h₂ hm M r θ a) hw.integrable hw'.integrable
  exact ht.value.symm.trans hw.value

end
end ExtremalKerr.Chart

