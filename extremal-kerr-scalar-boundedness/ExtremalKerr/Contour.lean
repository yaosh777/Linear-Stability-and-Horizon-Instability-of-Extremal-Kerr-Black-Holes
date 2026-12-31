import ExtremalKerr.Response
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ExtremalKerr
noncomputable section
open Complex MeasureTheory Filter Set Topology

/-!
# Shifting a contour above two real thresholds

Decay of the vertical integrals is derived from the explicit kernel.
All rectangles stay in the open upper half-plane. The boundary limit
is taken at the end by dominated convergence.
-/

def line (η ω : ℝ) : ℂ := (ω:ℂ) + η*I
@[simp] theorem line_re (η ω : ℝ) : (line η ω).re = ω := by simp [line]
@[simp] theorem line_im (η ω : ℝ) : (line η ω).im = η := by simp [line]

def upper : Set ℂ := {z | 0 < z.im}

theorem bump_vanish {x : ℝ → ℝ} (hx : Tendsto (fun r => |x r|) atTop atTop)
    {s : ℝ} (hs : 0 < s) (c : ℝ) : Tendsto (fun r => bump s c (x r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r => |x r - c|) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-|c|) hx)
    intro r
    rw [← sub_eq_add_neg]
    exact abs_sub_abs_le_abs_sub _ _
  have h2 : Tendsto (fun r => |(x r - c) / s|) atTop atTop := by
    simp only [abs_div, abs_of_pos hs]
    exact h1.atTop_div_const hs
  have h3 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/4)).comp h2
  have h4 := h3.div_const s
  rw [zero_div] at h4
  apply h4.congr'
  filter_upwards [h2.eventually (eventually_gt_atTop 1)] with r hr
  simp only [Function.comp_apply, bump, kernel_far hr, neg_div]

theorem majorant_vanish {x : ℝ → ℝ} (hx : Tendsto (fun r => |x r|) atTop atTop)
    (m : ℤ) : Tendsto (fun r => majorant m (x r)) atTop (𝓝 0) := by
  have h := bump_vanish hx (scale_pos m)
  simpa only [majorant, add_zero, mul_zero] using
    ((h 0).add (h (center m))).const_mul (weightCost * late m)

def Dominates (m : ℤ) (C : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ η, 0 < η → ∀ ω, ω ≠ 0 → ω ≠ center m → ‖F (line η ω)‖ ≤ C * majorant m ω

/-- A fixed strip allows the inverse phase to grow at positive time. -/
def BoundBetween (m : ℤ) (C a b : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ η ∈ uIcc a b, ∀ ω, ω ≠ 0 → ω ≠ center m → ‖F (line η ω)‖ ≤ C * majorant m ω

variable {m : ℤ} {C a b : ℝ} {F : ℂ → ℂ}

theorem line_measurable (hol : DifferentiableOn ℂ F upper) (ha : 0 < a) :
    AEStronglyMeasurable (fun x => F (line a x)) volume := by
  have hc : Continuous (line a) := by unfold line; fun_prop
  exact (hol.continuousOn.comp_continuous hc
    (fun x => show 0 < (line a x).im by simpa using ha)).aestronglyMeasurable

theorem Dominates.line_integrable (hd : Dominates m C F)
    (hol : DifferentiableOn ℂ F upper) (ha : 0 < a) :
    Integrable (fun x => F (line a x)) := by
  apply ((majorant_integrable m).const_mul C).mono' (line_measurable hol ha)
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (center m)] with ω h0 hc
  exact hd a ha ω h0 hc

theorem between_pos (ha : 0 < a) (hb : 0 < b) {η : ℝ} (hy : η ∈ uIcc a b) : 0 < η :=
  (mem_uIcc.mp hy).elim (fun h => ha.trans_le h.1) (fun h => hb.trans_le h.1)

/-- A family of vertical integrals tends to zero when its norms tend
uniformly to zero on the height interval. -/
theorem vertical_zero_of_uniform_decay {V : ℝ → ℝ → ℂ} {a b : ℝ} {g : ℝ → ℝ}
    (h : Tendsto g atTop (𝓝 0))
    (hV : ∀ᶠ R : ℝ in atTop, ∀ η ∈ uIcc a b, ‖V R η‖ ≤ g R) :
    Tendsto (fun R => ∫ η in a..b, V R η) atTop (𝓝 0) := by
  have hu := h.mul_const |b-a|
  rw [zero_mul] at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => norm_nonneg _))
  exact hV.mono fun _ hR => intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ hy => hR _ (uIoc_subset_uIcc hy))

theorem vertical_zero (hd : BoundBetween m C a b F)
    {x : ℝ → ℝ} (hx : Tendsto (fun r => |x r|) atTop atTop) :
    Tendsto (fun r => ∫ y in a..b, F (line y (x r))) atTop (𝓝 0) := by
  have hu : Tendsto (fun r => C * majorant m (x r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (majorant_vanish hx m).const_mul C
  apply vertical_zero_of_uniform_decay hu
  filter_upwards [hx.eventually (eventually_gt_atTop |center m|)] with r hr
  have h0 := abs_pos.mp ((abs_nonneg _).trans_lt hr)
  have hc : x r ≠ center m := fun he => (ne_of_lt hr) (congrArg abs he.symm)
  exact fun y hy => hd y hy _ h0 hc

theorem shift_between (hol : DifferentiableOn ℂ F upper) (hd : BoundBetween m C a b F)
    (ha : 0 < a) (hb : 0 < b) :
    (∫ x, F (line a x)) = ∫ x, F (line b x) := by
  have hi {t : ℝ} (ht : 0 < t) (ht' : t ∈ uIcc a b) :
      Integrable (fun x => F (line t x)) := by
    apply ((majorant_integrable m).const_mul C).mono' (line_measurable hol ht)
    filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (center m)] with ω h0 hc
    exact hd t ht' ω h0 hc
  have hA := intervalIntegral_tendsto_integral (hi ha left_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id
  have hB := intervalIntegral_tendsto_integral (hi hb right_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id
  have hR := vertical_zero hd (x := id) tendsto_abs_atTop_atTop
  have hL := vertical_zero hd (x := fun r => -r)
    (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot)
  have h := (((hA.sub hB).add (hR.const_mul I)).sub (hL.const_mul I))
  rw [mul_zero,add_zero,sub_zero] at h
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro r
  have he := integral_boundary_rect_eq_zero_of_differentiableOn F (line a (-r)) (line b r)
    (hol.mono (by
      intro z hz
      have him := (mem_reProdIm.mp hz).2
      rw [line_im, line_im] at him
      exact between_pos ha hb him))
  rw [line_re, line_re, line_im, line_im] at he
  simpa only [line,id,ofReal_neg,smul_eq_mul] using he.symm

theorem shift (hol : DifferentiableOn ℂ F upper) (hd : Dominates m C F)
    (ha : 0 < a) (hb : 0 < b) :
    (∫ x, F (line a x)) = ∫ x, F (line b x) :=
  shift_between (m := m) (C := C) hol (fun y hy => hd y (between_pos ha hb hy)) ha hb

end
end ExtremalKerr

