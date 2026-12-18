import ExtremalKerr.Retarded
import ExtremalKerr.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Real-axis inversion from upper half-plane estimates and boundary values. -/

namespace ExtremalKerr
noncomputable section
open Complex MeasureTheory Filter Set Topology

theorem line_eq (η ω : ℝ) : line η ω = (⟨ω,η⟩ : ℂ) := by
  exact Complex.re_add_im (⟨ω,η⟩ : ℂ)

theorem contour_continuous {m : ℤ} {ω : ℝ} (h0 : ω ≠ 0) (hc : ω ≠ center m) :
    ContinuousAt (fun η => contourWeight m η ω) 0 := by
  let z := fun η => line η ω
  have hz : Continuous z := by unfold z line; fun_prop
  have hd : ‖z 0‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    intro h
    apply h0
    simpa [z] using congrArg Complex.re h)
  have he : ‖z 0 - (center m : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by
    intro h
    apply hc
    simpa [z] using congrArg Complex.re h))
  have hT : 0 < scale m + ‖z 0‖ := add_pos_of_pos_of_nonneg (scale_pos m) (norm_nonneg _)
  have hL : 0 < 2 + (scale m + ‖z 0‖) := by positivity
  simp only [contourWeight, ← line_eq]
  change ContinuousAt (fun η =>
    responseWeight m (scale m + ‖z η‖) ‖z η‖ ‖z η - (center m : ℂ)‖) 0
  have hd' : ContinuousAt (fun η => ‖z η‖) 0 := hz.continuousAt.norm
  have he' : ContinuousAt (fun η => ‖z η - (center m : ℂ)‖) 0 :=
    (hz.continuousAt.sub continuousAt_const).norm
  have ht : ContinuousAt (fun η => scale m + ‖z η‖) 0 := continuousAt_const.add hd'
  have hl : ContinuousAt (fun η => 2 + (scale m + ‖z η‖)) 0 := continuousAt_const.add ht
  have lp {g : ℝ → ℝ} (hg : ContinuousAt g 0) (h : g 0 ≠ 0) :
      ContinuousAt (fun η => logPlusInv (g η)) 0 :=
    continuousAt_const.max (hg.log h).neg
  have hq : ContinuousAt (fun η => freqFactor (scale m + ‖z η‖)) 0 :=
    ((hl.log hL.ne').rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 5/2))).div ht hT.ne'
  exact (continuousAt_const.mul hq).mul
    (((hd'.rpow_const (Or.inl hd)).add (he'.rpow_const (Or.inl he))).mul
      (((continuousAt_const.add (lp hd' hd)).add (lp he' he)).pow 2))

variable {m : ℤ} {C : ℝ} {W : ℂ → ℂ}

theorem UpperResponse.trace_bound (h : UpperResponse m C W) (d : ℝ) :
    ∀ᵐ ω : ℝ, ‖integrand d W (line 0 ω)‖ ≤ C * contourWeight m 0 ω := by
  filter_upwards [volume.ae_ne (0:ℝ), volume.ae_ne (center m)] with ω h0 hc
  rw [integrand, norm_mul, oscillate_norm, mul_zero, Real.exp_zero, one_mul]
  have hb := (contour_continuous h0 hc).continuousWithinAt (s := Ioi 0)
  apply le_of_tendsto_of_tendsto (h.trace ω h0 hc).norm (hb.tendsto.const_mul C)
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact h.bound _ hη _ h0 hc

theorem UpperResponse.trace_meas (h : UpperResponse m C W) (d : ℝ) :
    AEStronglyMeasurable (fun ω => integrand d W (line 0 ω)) volume := by
  let η (n : ℕ) := 1 / ((n : ℝ)+1)
  have hη (n : ℕ) : 0 < η n := by unfold η; positivity
  have hn : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn' : Tendsto η atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hn, Eventually.of_forall hη⟩
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => line_measurable (h.hol_mul d) (hη n))
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (center m)] with ω h0 hc
  have ho : Continuous (fun s => oscillate d (line s ω)) := by unfold oscillate line; fun_prop
  exact (ho.continuousAt.tendsto.comp hn).mul ((h.trace ω h0 hc).comp hn')

end
end ExtremalKerr

