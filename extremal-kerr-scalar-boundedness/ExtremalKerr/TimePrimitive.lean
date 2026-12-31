import ExtremalKerr.TemporalTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An estimate for a primitive with a weighted integrable derivative

At a fixed spatial point it suffices to estimate the derivative of
the entire temporal flux. We allow cancellation between the second time
derivative and the mixed derivative in the equation.
-/

namespace ExtremalKerr
noncomputable section
open Real Set MeasureTheory

variable {f g : ℝ → ℂ} {s k : ℝ} {u v : ℂ}

theorem primitive_order (hk : 0 ≤ k) (hg : Integrable (damp k g))
    (hd : ∀ t, HasDerivAt f (g t) t) (hz : ∀ t, t ≤ 0 → f t = 0) :
    ExponentialOrder f (∫ y, ‖damp k g y‖) k 0 := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have he (y) : g y = (exp (k*y) : ℂ) * damp k g y := by
    rw [damp, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add, neg_mul, add_neg_cancel,
      exp_zero, Complex.ofReal_one, one_mul]
  have hm : AEStronglyMeasurable g volume := by
    have ha : Continuous (fun y => (exp (k*y) : ℂ)) := by fun_prop
    exact (ha.aestronglyMeasurable.mul hg.aestronglyMeasurable).congr
      (ae_of_all _ fun y => (he y).symm)
  refine ⟨hc,hz,?_⟩
  intro t ht
  have hi := hg.norm.mul_const (exp (k*t))
  have hb (y) (hy : y ∈ Ioc 0 t) : ‖g y‖ ≤ ‖damp k g y‖ * exp (k*t) := by
    conv_lhs => rw [he y, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hk))
      (norm_nonneg _)
  have hj : IntegrableOn g (Ioc 0 t) := hi.integrableOn.mono' hm.restrict
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hb))
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc.continuousOn
    (fun y _ => hd y) ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hj)
  rw [hz 0 le_rfl,sub_zero] at hf
  rw [← hf, ← integral_mul_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.le (ae_of_all _ hb)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi.integrableOn)).trans ?_
  rw [intervalIntegral.integral_of_le ht.le]
  exact setIntegral_le_integral hi (ae_of_all _ fun y =>
    mul_nonneg (norm_nonneg _) (exp_pos _).le)

theorem integrable_primitive (hk : 0 ≤ k) (hs : k < s) (hg : Integrable (damp k g))
    (hd : ∀ t, HasDerivAt f (g t) t) (hz : ∀ t, t ≤ 0 → f t = 0) :
    Integrable (damp s f) :=
  (primitive_order hk hg hd hz).integrable hs

theorem HasMoment.sub (h : HasMoment s f u) (k : HasMoment s g v) :
    HasMoment s (fun t => f t - g t) (u-v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.mulLeft (-1))

/-- If the flux c f' + b has derivative G, its transform obeys the
second-order identity without assuming absolute integrability of f''
or b' separately. -/
theorem temporal_flux_transform {f' b G : ℝ → ℂ} (c : ℂ)
    (hf : HasMoment s f u) (hb : HasMoment s b v)
    (hd : ∀ t, HasDerivAt f (f' t) t)
    (hG : ∀ t, HasDerivAt (fun y => c * f' y + b y) (G t) t)
    (hz : ∀ t, t ≤ 0 → c * f' t + b t = 0)
    (hk : 0 ≤ k) (hs : k < s)
    (hi : Integrable (damp k G)) (hj : Integrable (damp s G)) :
    HasMoment s G ((s:ℂ) * ((s:ℂ)*(c*u)+v)) := by
  have hp := hasMoment_of_integrable (integrable_primitive hk hs hi hG hz)
  have hc : Integrable (damp s (fun t => c * f' t)) := by
    simpa only [add_sub_cancel_right] using (hp.sub hb).integrable
  have h₁ := (hf.mulLeft c).time_deriv hc (fun t => (hd t).const_mul c)
  exact (h₁.add hb).time_deriv hj hG

end
end ExtremalKerr

