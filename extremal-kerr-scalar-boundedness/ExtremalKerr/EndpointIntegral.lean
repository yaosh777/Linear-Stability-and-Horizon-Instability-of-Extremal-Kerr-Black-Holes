import ExtremalKerr.EndpointKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The Volterra integral on a translated ray

The two nonnegative integration variables are the distance to the
inner point and the distance from the inner point to the outer point.
Using the product measure keeps both variables in fixed domains.
-/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set MeasureTheory
open scoped BoundedContinuousFunction

abbrev Amplitude (s : ℝ) := (region s) →ᵇ ℂ

def rayMeasure (s : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi s)).prod (volume.restrict (Ioi 0))

def majorKernel (p : ℝ × ℝ) := p.1 ^ (-2 : ℝ) * Real.exp (-2*p.2)
def integralCost (b c lam : ℂ) := 4 * ratioBound b * residualBound I b c lam

theorem integralCost_nonneg (b c lam : ℂ) : 0 ≤ integralCost b c lam := by
  unfold integralCost ratioBound residualBound
  positivity

def inner {s : ℝ} (z : region s) (a : ℝ) : region s :=
  ⟨shift z.val (max 0 (a-s)), shift_mem z.property (le_max_left _ _)⟩
def outer {s : ℝ} (z : region s) (p : ℝ × ℝ) : region s :=
  ⟨shift (inner z p.1).val (max 0 p.2), shift_mem (inner z p.1).property (le_max_left _ _)⟩

def integrand {s : ℝ} (b c lam : ℂ) (f : Amplitude s) (z : region s) (p : ℝ × ℝ) :=
  ratio b (inner z p.1).val (max 0 p.2) * residual I b c lam (outer z p).val * f (outer z p)

variable {s : ℝ} {b c lam : ℂ}

theorem continuous_inner (s : ℝ) : Continuous (fun x : region s × ℝ => inner x.1 x.2) := by
  apply Continuous.subtype_mk
  unfold shift
  fun_prop

theorem continuous_outer (s : ℝ) : Continuous (fun x : region s × (ℝ × ℝ) => outer x.1 x.2) := by
  have hi : Continuous (fun x : region s × (ℝ × ℝ) => inner x.1 x.2.1) :=
    (continuous_inner s).comp (continuous_fst.prodMk continuous_snd.fst)
  apply Continuous.subtype_mk
  unfold shift
  exact hi.subtype_val.add (Complex.continuous_ofReal.comp (continuous_const.max continuous_snd.snd))

theorem region_ne (hs : 0 < s) (z : region s) : z.val ≠ 0 :=
  norm_pos_iff.mp (hs.trans_le z.property.2)

theorem continuous_integrand (hs : 1 ≤ s) (f : Amplitude s) :
    Continuous (fun x : region s × (ℝ × ℝ) => integrand b c lam f x.1 x.2) := by
  have ho := (continuous_outer s).subtype_val
  have hm : Continuous (fun x : region s × (ℝ × ℝ) => max 0 x.2.2) :=
    continuous_const.max continuous_snd.snd
  have hl (g : region s × (ℝ × ℝ) → region s) (hg : Continuous g) :
      Continuous (fun x => Complex.log (g x).val) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ContinuousAt.comp (f := fun x => (g x).val) (x := x) (continuousAt_clog
      (Projection.right_slit (g x).property.1 (region_ne (one_pos.trans_le hs) (g x))))
      hg.subtype_val.continuousAt
  have hlogi := hl _ ((continuous_inner s).comp (continuous_fst.prodMk continuous_snd.fst))
  have hlogo := hl _ (continuous_outer s)
  have hv : Continuous (fun x : region s × (ℝ × ℝ) => residual I b c lam (outer x.1 x.2).val) := by
    have hn (x : region s × (ℝ × ℝ)) := region_ne (one_pos.trans_le hs) (outer x.1 x.2)
    unfold residual
    exact (((continuous_const.div₀ (ho.pow 2) (fun x => pow_ne_zero _ (hn x))).add
      (continuous_const.div₀ (ho.pow 3) (fun x => pow_ne_zero _ (hn x)))).add
      (continuous_const.div₀ (ho.pow 4) (fun x => pow_ne_zero _ (hn x))))
  have hr : Continuous (fun x : region s × (ℝ × ℝ) => ratio b (inner x.1 x.2.1).val (max 0 x.2.2)) := by
    unfold ratio
    change Continuous (fun x : region s × (ℝ × ℝ) =>
      Complex.exp (-↑(2*max 0 x.2.2 : ℝ) + 2*I*b *
        (Complex.log (outer x.1 x.2).val - Complex.log (inner x.1 x.2.1).val)))
    fun_prop
  exact (hr.mul hv).mul (f.continuous.comp (continuous_outer s))

theorem major_integrable (hs : 0 < s) : Integrable majorKernel (rayMeasure s) :=
  (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hs).mul_prod
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0)

theorem major_integral (hs : 0 < s) : ∫ p, majorKernel p ∂rayMeasure s = 1/(2*s) := by
  unfold majorKernel rayMeasure
  rw [integral_prod_mul (fun a : ℝ => a ^ (-2 : ℝ)) (fun t : ℝ => Real.exp (-2*t)),
    integral_Ioi_rpow_of_lt (by norm_num) hs,integral_exp_mul_Ioi (by norm_num)]
  norm_num [Real.rpow_neg_one]

theorem integrand_bound (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s)
    (z : region s) {p : ℝ × ℝ} (ha : s ≤ p.1) (ht : 0 ≤ p.2) :
    ‖integrand b c lam f z p‖ ≤ (integralCost b c lam * ‖f‖) * majorKernel p := by
  have hp := hs.trans ha
  have hz := z.property.2
  have ha' : 0 ≤ p.1-s := sub_nonneg.mpr ha
  have h₁ := shift_sum z.property.1 ha'
  let w := inner z p.1
  have h₂ : p.1 ≤ 2*‖w.val‖ := by
    have h₃ : w.val = shift z.val (p.1-s) := by simp [w,inner,max_eq_right ha']
    rw [h₃]
    linarith
  have hw := hs.trans w.property.2
  have hQ := ratio_residual_estimate (c := c) (lam := lam) hb w.property.1 hw ht
  have hC : 0 ≤ ratioBound b*residualBound I b c lam := by
    unfold ratioBound residualBound
    positivity
  have hInv : (ratioBound b*residualBound I b c lam)/‖w.val‖^2 ≤
      integralCost b c lam/p.1^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),integralCost]
    have hsq := pow_le_pow_left₀ (show 0 ≤ p.1 by positivity) h₂ 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hC]
  have hOuter : (outer z p).val = shift w.val p.2 := by
    simp only [outer,max_eq_right ht,w]
  unfold integrand
  rw [norm_mul,max_eq_right ht,hOuter]
  apply (mul_le_mul (hQ.trans (mul_le_mul_of_nonneg_right hInv (Real.exp_nonneg _)))
    (f.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg (div_nonneg (integralCost_nonneg b c lam) (sq_nonneg _)) (Real.exp_nonneg _))).trans_eq
  unfold majorKernel
  have hp' : 0 < p.1 := one_pos.trans_le hp
  rw [show (-2 : ℝ) = -(2:ℕ) by norm_num,Real.rpow_neg hp'.le,Real.rpow_natCast]
  ring

theorem integrand_ae_bound (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s) (z : region s) :
    ∀ᵐ p ∂rayMeasure s,
      ‖integrand b c lam f z p‖ ≤ (integralCost b c lam * ‖f‖) * majorKernel p := by
  have h₁ : ∀ᵐ a ∂volume.restrict (Ioi s), a ∈ Ioi s := ae_restrict_mem measurableSet_Ioi
  have h₂ : ∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).2
    (h₁.mono fun _ ha => h₂.mono fun _ ht => ⟨ha,ht⟩) |>.mono fun _ hp =>
      integrand_bound hs hb f z hp.1.le hp.2.le

end
end ExtremalKerr.Radial.Endpoint
