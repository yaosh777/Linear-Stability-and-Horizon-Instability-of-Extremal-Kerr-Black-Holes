import ExtremalKerr.HighLine
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Holomorphy of the direct transform above the exponential growth rate. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology Real

def timeKernel (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :=
  Complex.exp (I * t * z) * f t

def timeTransform (f : ℝ → ℂ) (z : ℂ) :=
  ((2*Real.pi : ℝ) : ℂ)⁻¹ * ∫ t, timeKernel f z t

theorem timeTransform_line (f : ℝ → ℂ) (a ω : ℝ) :
    timeTransform f (line a ω) = laplace a f ω := (laplace_formula a f ω).symm

theorem kernel_norm (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    ‖timeKernel f z t‖ = ‖damp z.im f t‖ := by
  rw [timeKernel,damp,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : (I * t * z).re = -z.im * t := by
    simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
    ring
  rw [he]

def timeKernel' (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :=
  I * t * timeKernel f z t

theorem kernel_deriv (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w => timeKernel f w t) (timeKernel' f z t) z := by
  have he := ((hasDerivAt_const_mul (x := z) (I * (t:ℂ))).cexp).mul_const (f t)
  convert he using 1
  · rfl
  unfold timeKernel' timeKernel
  ring

private theorem exp_compare {ε b c t : ℝ} (hε : 0 < ε)
    (ht : ε*|t| ≤ -b*t - -c*t) :
    |t| * Real.exp (-c*t) ≤ ε⁻¹ * Real.exp (-b*t) := by
  rw [← mul_le_mul_iff_right₀ hε, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε.ne',one_mul]
  have he : ε*|t| ≤ Real.exp (-b*t - -c*t) :=
    ht.trans (by linarith [Real.add_one_le_exp (-b*t - -c*t)])
  apply le_trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  rw [← Real.exp_add, sub_add_cancel]

theorem kernel_deriv_le (f : ℝ → ℂ) {ε a b : ℝ} {z : ℂ} (hε : 0 < ε)
    (ha : a+ε < z.im) (hb : z.im < b-ε) (t : ℝ) :
    ‖timeKernel' f z t‖ ≤ ε⁻¹ * (‖damp a f t‖ + ‖damp b f t‖) := by
  rw [timeKernel',norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,kernel_norm]
  have hn (c : ℝ) : ‖damp c f t‖ = Real.exp (-c*t)*‖f t‖ := by
    rw [damp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [hn,hn,hn,← add_mul,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total 0 t with ht|ht
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (inv_nonneg.mpr hε.le))
    apply exp_compare hε
    rw [abs_of_nonneg ht]
    nlinarith
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos _).le) (inv_nonneg.mpr hε.le))
    apply exp_compare hε
    rw [abs_of_nonpos ht]
    nlinarith

variable {γ t₀ B : ℝ} {f : ℝ → ℂ}

theorem ExponentialOrder.kernel_integrable (h : ExponentialOrder f B γ t₀)
    {z : ℂ} (hz : γ < z.im) : Integrable (timeKernel f z) := by
  have hc := h.cont
  have ht : Continuous (timeKernel f z) := by unfold timeKernel; fun_prop
  apply (h.integrable hz).norm.mono' ht.aestronglyMeasurable
  exact ae_of_all _ (fun t => (kernel_norm f z t).le)

theorem ExponentialOrder.transform_diff (h : ExponentialOrder f B γ t₀)
    {z : ℂ} (hz : γ < z.im) : DifferentiableAt ℂ (timeTransform f) z := by
  let ε := (z.im - γ) / 3
  let a := z.im - 2*ε
  let b := z.im + 2*ε
  have hp : 0 < ε := by unfold ε; linarith
  have ha : γ < a := by unfold a ε; linarith
  have hb : γ < b := by unfold b; linarith
  let U := {w : ℂ | a+ε < w.im ∧ w.im < b-ε}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hu : U ∈ 𝓝 z := hopen.mem_nhds (by
    show a+ε < z.im ∧ z.im < b-ε
    unfold a b
    constructor <;> linarith)
  have hc := h.cont
  have h0 (w : ℂ) : Continuous (timeKernel f w) := by unfold timeKernel; fun_prop
  have h1 : Continuous (timeKernel' f z) := by unfold timeKernel' timeKernel; fun_prop
  have hi := ((h.integrable ha).norm.add (h.integrable hb).norm).const_mul ε⁻¹
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := timeKernel f) (F' := timeKernel' f) hu
    (Eventually.of_forall fun w => (h0 w).aestronglyMeasurable)
    (h.kernel_integrable hz) h1.aestronglyMeasurable
    (ae_of_all _ fun t w hw => kernel_deriv_le f hp hw.1 hw.2 t) hi
    (ae_of_all _ fun t w _ => kernel_deriv f w t)
  exact (hd.2.const_mul _).differentiableAt

end
end ExtremalKerr

