import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Fourier inversion in angular frequency

Mathlib uses the character exp(2πi ξ t). The paper uses exp(i ω t)
and puts (2π)⁻¹ on the inverse side. The functions below include this
normalization in the transformed field. Time is measured relative to t₀.
-/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Set Complex
open scoped FourierTransform Real

def damp (a : ℝ) (f : ℝ → ℂ) (t : ℝ) := (Real.exp (-a*t) : ℂ) * f t

def forward (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ((2*π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (I * t * ω) * f t

def laplace (a : ℝ) (f : ℝ → ℂ) := forward (damp a f)

theorem laplace_formula (a : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    laplace a f ω = ((2*π : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (I * t * ((ω:ℂ)+a*I)) * f t := by
  unfold laplace forward damp
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  rw [show I * (t:ℂ) * (ω + (a:ℂ)*I) = I * t * ω + a*t*I^2 by ring, Complex.I_sq]
  ring

theorem positive_transform (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕⁻ f ξ = ((2*π : ℝ) : ℂ) * forward f (2*π*ξ) := by
  have hp : ((2*π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,
    forward, ← mul_assoc,mul_inv_cancel₀ hp,one_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The inverse formula at a continuity point. Both L¹ hypotheses are
explicit, including the normalized transform in the paper's convention. -/
theorem angular_inversion {f : ℝ → ℂ} {d : ℝ} (hf : Integrable f)
    (hg : Integrable (forward f)) (hc : ContinuousAt f d) :
    (∫ ω : ℝ, Complex.exp (-I * d * ω) * forward f ω) = f d := by
  let k : ℝ := 2*π
  have hk : 0 < k := by unfold k; positivity
  have he : 𝓕⁻ f = fun ξ : ℝ => (k:ℂ) * forward f (k*ξ) := funext (positive_transform f)
  have hi : Integrable (𝓕⁻ f) := by
    rw [he]
    exact (hg.comp_mul_left' hk.ne').const_mul _
  let g (ω : ℝ) := Complex.exp (-I * d * ω) * forward f ω
  have hs : 𝓕 (𝓕⁻ f) d = (k : ℂ) * ∫ ξ : ℝ, g (k*ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [he,smul_eq_mul]
    have ha : ((-2*π*ξ*d : ℝ):ℂ)*I = -I*d*((k*ξ:ℝ):ℂ) := by
      unfold k
      push_cast
      ring
    rw [ha]
    unfold g
    ring
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hk),
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr hk.ne'), one_mul] at hs
  have hi' : Integrable (𝓕 f) := by
    have ha := hi.comp_neg
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using ha
  exact hs.symm.trans (hf.fourier_fourierInv_eq hi' hc)

/-- A finite exponential rate, with no time-uniform estimate assumed.
The onset is allowed to depend on the observation point. -/
structure ExponentialOrder (f : ℝ → ℂ) (B γ t₀ : ℝ) : Prop where
  cont : Continuous f
  past : ∀ t, t ≤ t₀ → f t = 0
  future : ∀ t, t₀ < t → ‖f t‖ ≤ B * Real.exp (γ*t)

theorem ExponentialOrder.integrable {f : ℝ → ℂ} {B γ t₀ a : ℝ}
    (h : ExponentialOrder f B γ t₀) (ha : γ < a) : Integrable (damp a f) := by
  have he := integrableOn_exp_mul_Ioi (sub_neg.mpr ha) t₀
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr (he.const_mul B)
  have hc : Continuous (damp a f) :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id').rexp)).mul h.cont
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards with t
  by_cases ht : t₀ < t
  · rw [Set.indicator_of_mem (mem_Ioi.mpr ht), damp, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply le_trans (mul_le_mul_of_nonneg_left (h.future t ht) (Real.exp_pos _).le)
    rw [mul_left_comm, ← Real.exp_add]
    exact le_of_eq (by congr 2; ring)
  · rw [Set.indicator_of_notMem (by exact ht : t ∉ Ioi t₀), damp, h.past t (not_lt.mp ht),
      mul_zero, norm_zero]

end
end ExtremalKerr

