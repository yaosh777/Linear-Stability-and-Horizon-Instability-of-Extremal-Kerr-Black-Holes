import ExtremalKerr.Laplace
import ExtremalKerr.Retarded

/-!
# Identification on a high horizontal line

Only a forward transform at one strictly positive height is required.
The scalar signal is allowed exponential growth. Neither its Fourier
transform on the real axis nor a real-axis inversion identity is assumed.
-/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Complex
open scoped Topology

variable {m : ℤ} {C a B γ t₀ : ℝ} {W : ℂ → ℂ} {f : ℝ → ℂ}

theorem UpperResponse.line_L1 (h : UpperResponse m C W) (ha : 0 < a) :
    Integrable (fun ω => W (line a ω)) := by
  apply ((majorant_integrable m).const_mul C).mono' (line_measurable h.hol ha)
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (center m)] with ω h0 hc
  simpa [integrand,oscillate] using h.estimate 0 ha h0 hc

theorem phase_split (d a ω : ℝ) : oscillate d (line a ω) =
    (Real.exp (d*a) : ℂ) * Complex.exp (-I * d * ω) := by
  rw [oscillate, line, Complex.ofReal_exp, ← Complex.exp_add, ofReal_mul]
  congr 1
  rw [show -I * (d:ℂ) * (ω + (a:ℂ)*I) = -I*d*ω - d*a*I^2 by ring, Complex.I_sq]
  ring

/-- Equality of the analytic response and the damped forward transform
at a single height determines the inverse for *all* real times. -/
theorem UpperResponse.identify (h : UpperResponse m C W) (ha : 0 < a)
    (hf : Integrable (damp a f)) (hc : Continuous f)
    (hmatch : ∀ ω, W (line a ω) = laplace a f ω) (d : ℝ) :
    (∫ ω, integrand d W (line 0 ω)) = f d := by
  have he : (fun ω => W (line a ω)) = forward (damp a f) := funext hmatch
  have hi := h.line_L1 ha
  rw [he] at hi
  have hd : Continuous (damp a f) := by unfold damp; fun_prop
  rw [(h.move_boundary d ha).2]
  simp only [integrand,phase_split,hmatch,laplace,mul_assoc (Real.exp (d*a) : ℂ)]
  rw [integral_const_mul, angular_inversion hf hi hd.continuousAt, damp,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show d*a + -a*d = 0 by ring, Real.exp_zero, ofReal_one,one_mul]

theorem UpperResponse.identify_of_order (h : UpperResponse m C W)
    (ho : ExponentialOrder f B γ t₀) (ha : 0 < a) (hγ : γ < a)
    (hmatch : ∀ ω, W (line a ω) = laplace a f ω) (d : ℝ) :
    (∫ ω, integrand d W (line 0 ω)) = f d :=
  h.identify ha (ho.integrable hγ) ho.cont hmatch d

end
end ExtremalKerr

