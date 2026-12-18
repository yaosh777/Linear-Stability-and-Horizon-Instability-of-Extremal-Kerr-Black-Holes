import ExtremalKerr.Laplace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Laplace transformation of actual time derivatives on the whole line.
The signal is switched before extension to the past. There is no artificial
boundary term at the beginning of the initial slice. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory

def moment (s : ℝ) (f : ℝ → ℂ) := ∫ t, damp s f t

structure HasMoment (s : ℝ) (f : ℝ → ℂ) (u : ℂ) : Prop where
  integrable : Integrable (damp s f)
  value : moment s f = u

variable {s : ℝ} {f g : ℝ → ℂ} {u v : ℂ}

theorem hasMoment_of_integrable (h : Integrable (damp s f)) :
    HasMoment s f (moment s f) := ⟨h,rfl⟩

theorem HasMoment.add (h : HasMoment s f u) (k : HasMoment s g v) :
    HasMoment s (fun t => f t + g t) (u+v) := by
  have he : damp s (fun t => f t + g t) = fun t => damp s f t + damp s g t := by
    funext t
    rw [damp,damp,damp,mul_add]
  constructor
  · rw [he]
    exact h.integrable.add k.integrable
  · rw [moment,he,integral_add h.integrable k.integrable,← h.value,← k.value]
    rfl

theorem HasMoment.mulLeft (c : ℂ) (h : HasMoment s f u) :
    HasMoment s (fun t => c * f t) (c*u) := by
  have he : damp s (fun t => c * f t) = fun t => c * damp s f t := by
    funext t
    rw [damp,damp,mul_left_comm]
  constructor
  · rw [he]
    exact h.integrable.const_mul _
  · rw [moment,he,integral_const_mul,← h.value]
    rfl

theorem HasMoment.divRight (c : ℂ) (h : HasMoment s f u) :
    HasMoment s (fun t => f t / c) (u/c) := by
  simpa only [div_eq_mul_inv, mul_comm c⁻¹] using h.mulLeft c⁻¹

theorem HasMoment.time_deriv (h : HasMoment s f u) (hg : Integrable (damp s g))
    (hd : ∀ t, HasDerivAt f (g t) t) :
    HasMoment s g ((s:ℂ)*u) := by
  have hh (t : ℝ) : HasDerivAt (damp s f)
      (damp s g t - (s:ℂ) * damp s f t) t := by
    have he := (((hasDerivAt_const_mul (x := t) (-s)).exp).ofReal_comp).mul (hd t)
    convert he using 1
    · rfl
    · unfold damp
      push_cast
      ring
  have hk := h.integrable.const_mul (s:ℂ)
  have hi : Integrable (fun t => damp s g t - (s:ℂ) * damp s f t) := hg.sub hk
  have he := integral_eq_zero_of_hasDerivAt_of_integrable hh hi h.integrable
  rw [integral_sub hg hk,integral_const_mul,sub_eq_zero] at he
  refine ⟨hg,?_⟩
  rw [← h.value]
  exact he

end
end ExtremalKerr

