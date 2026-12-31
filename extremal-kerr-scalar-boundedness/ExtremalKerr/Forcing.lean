import ExtremalKerr.Stationary
import ExtremalKerr.SourceNorm
import ExtremalKerr.TimeChange

/-! The transformed Cauchy solution solves the stationary source equation. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
attribute [local instance] positivePeriod

def coeffCLM (m : ℤ) : RingField →L[ℂ] ℂ where
  toFun f := coeff f m
  map_add' f g := by
    have hi (v : RingField) : Integrable (fun a => v a) AddCircle.haarAddCircle :=
      v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact congrFun (fourierCoeff.add (hi f) (hi g)) m
  map_smul' c f := fourierCoeff.const_smul f c m
  cont := (coeff_lipschitz m).continuous

def switchedRing (s : ℝ) (χ : ℝ → ℂ) (F : Field) (r θ t : ℝ) : RingField :=
  (exp (-s*t) : ℂ) • χ t • F t r θ

def directRing (s : ℝ) (χ : ℝ → ℂ) (F : Field) (r θ : ℝ) : RingField :=
  ∫ t, switchedRing s χ F r θ t

variable {M s b γ r θ : ℝ} {F : Field} {χ : ℝ → ℂ}

theorem switchedRing_int (hf : Joint F) (hc : Switch χ b) (hg : Growth M γ F)
    (hs : γ < s) (hr : M < r) (hθ : θ ∈ Icc 0 π) :
    Integrable (switchedRing s χ F r θ) := by
  obtain ⟨B,hB,hg⟩ := hg r hr θ hθ
  have ht : Continuous (fun t => F t r θ) :=
    Continuous.comp hf (continuous_id'.prodMk (continuous_const.prodMk continuous_const))
  have hχ := hc.cont
  have hcont : Continuous (switchedRing s χ F r θ) := by unfold switchedRing; fun_prop
  apply (majorTime_int (B := B) hs).mono' hcont.aestronglyMeasurable
  filter_upwards with t
  unfold majorTime
  by_cases hp : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr hp),switchedRing,norm_smul,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) (hc.size t)).trans (hg t hp.le))
      (exp_pos _).le).trans
    rw [mul_left_comm, ← Real.exp_add, show -s*t+γ*t = (γ-s)*t by ring]
  · rw [indicator_of_notMem (by exact hp : t ∉ Ioi 0),switchedRing,hc.before _ (not_lt.mp hp),
      zero_smul, smul_zero, norm_zero]

theorem directRing_coeff (hi : Integrable (switchedRing s χ F r θ)) (m : ℤ) :
    coeff (directRing s χ F r θ) m = moment s (switchedMode F χ m r θ) := by
  change coeffCLM m (∫ t, switchedRing s χ F r θ t) = _
  rw [← (coeffCLM m).integral_comp_comm hi]
  unfold moment
  apply integral_congr_ae
  filter_upwards with t
  change coeff (switchedRing s χ F r θ t) m = _
  have hmul (c : ℂ) (v : RingField) : coeff (c • v) m = c * coeff v m :=
    fourierCoeff.const_smul v c m
  rw [switchedRing,hmul,hmul,damp,switchedMode]

namespace Chart

def rhs (s : ℝ) (J : Fin 7 → Field) (r θ a : ℝ) :=
  ∫ t in Ioi (0:ℝ), damp s (atSpace (lift (J 0)) r θ a) t

theorem directRing_apply (hi : Integrable (switchedRing s χ F r θ)) (a : ℝ) :
    directRing s χ F r θ (a : Azimuth) =
      transformed s (cut χ (lift F)) 0 r θ a := by
  rw [directRing,ContinuousMap.integral_apply hi]
  rfl

theorem stationary_forced {J : Fin 7 → Field}
    (h : SourceComponents M χ F J) (hf : Homogeneous M F) (hc : Switch χ b)
    (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ (deriv χ))
    (hi : Transformable M s (cut χ (lift F)))
    (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    stationary M s (transformed s (cut χ (lift F))) r θ a = rhs s J r θ a := by
  rw [← (hi.wave_moment hr hθ a).value,moment,rhs,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  rcases lt_or_gt_of_ne ht with hp|hp
  · have he : χ =ᶠ[𝓝 t] fun _ => (0:ℂ) := by
      filter_upwards [Iio_mem_nhds hp] with x hx
      exact hc.before x (le_of_lt hx)
    rw [indicator_of_notMem (by exact not_lt.mpr hp.le : t ∉ Ioi (0:ℝ)),damp,atSpace,
      wave_cut M hχ hχ' hf.first hf.second hf.mixed,
      source_cut_constant he,hc.before t hp.le,zero_mul,add_zero,mul_zero]
  · rw [indicator_of_mem (mem_Ioi.mpr hp),damp,damp,atSpace,atSpace,
      h.forcing hf hχ hχ' a hp hr hθ]

end Chart
end
end ExtremalKerr

