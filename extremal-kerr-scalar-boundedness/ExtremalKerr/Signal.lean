import ExtremalKerr.ShortTime
import ExtremalKerr.HighLine

/-!
# The switched signal as a function of Boyer–Lindquist time

With dimensionless radius x = r/M - 1, choose the tortoise constant
so that (r* - r)/M = 2 log x - 2/x. At fixed r we use the ingoing
azimuth and absorb its constant rotation into the response.
-/

namespace ExtremalKerr
noncomputable section
open Real Set MeasureTheory
attribute [local instance] positivePeriod

def offsetTime (M t₀ r : ℝ) :=
  t₀ + 2 * log (r/M - 1) - 2 / (r/M - 1)

def relativeTime {M : ℝ} (t₀ : ℝ) (x : Point M) :=
  x.τ/M - offsetTime M t₀ x.r

def ingoingTime (M t₀ r d : ℝ) := M * (d + offsetTime M t₀ r)

theorem recover_time {M : ℝ} (hM : 0 < M) (t₀ : ℝ) (x : Point M) :
    ingoingTime M t₀ x.r (relativeTime t₀ x) = x.τ := by
  rw [ingoingTime,relativeTime,sub_add_cancel,mul_div_cancel₀ _ hM.ne']

def radiusNorm (M r : ℝ) := √(r^2 + M^2)

/-- In particular the value of W no longer depends on the observation
time. Time dependence is carried by the Fourier exponential alone. -/
def signal (M t₀ : ℝ) (F : Field) (χ : ℝ → ℂ) (m : ℤ) (r θ d : ℝ) : ℂ :=
  let t := ingoingTime M t₀ r d
  (radiusNorm M r : ℂ) * (χ t * coeff (F t r θ) m)

def Growth (M γ : ℝ) (F : Field) : Prop :=
  ∀ r, M < r → ∀ θ ∈ Icc 0 π, ∃ B : ℝ, 0 ≤ B ∧
    ∀ t, 0 ≤ t → ‖F t r θ‖ ≤ B * Real.exp (γ*t)

variable {M b γ r θ : ℝ} {F : Field} {χ : ℝ → ℂ}

theorem signal_order (hM : 0 < M) (hf : Joint F) (hc : Switch χ b) (hg : Growth M γ F)
    (t₀ : ℝ) (m : ℤ) (hr : M < r) (hθ : θ ∈ Icc 0 π) :
    ∃ B, ExponentialOrder (signal M t₀ F χ m r θ) B (γ*M) (-offsetTime M t₀ r) := by
  obtain ⟨B,hB,hh⟩ := hg r hr θ hθ
  let s := offsetTime M t₀ r
  refine ⟨radiusNorm M r * (B * Real.exp (γ*M*s)),?_,?_,?_⟩
  · have hu : Continuous (ingoingTime M t₀ r) := by unfold ingoingTime; fun_prop
    have hv : Continuous (fun d => F (ingoingTime M t₀ r d) r θ) :=
      Continuous.comp hf (hu.prodMk (continuous_const.prodMk continuous_const))
    exact continuous_const.mul ((hc.cont.comp hu).mul ((coeff_lipschitz m).continuous.comp hv))
  · intro d hd
    have ht : ingoingTime M t₀ r d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hM.le (by linarith)
    simp only [signal,hc.before _ ht,zero_mul,mul_zero]
  · intro d hd
    let t := ingoingTime M t₀ r d
    have ht : 0 < t := mul_pos hM (by linarith)
    have hp : 0 ≤ radiusNorm M r := sqrt_nonneg _
    have hv := (coeff_le (F t r θ) m).trans (hh t ht.le)
    change ‖(radiusNorm M r : ℂ) * (χ t * coeff (F t r θ) m)‖ ≤ _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp
    rw [mul_assoc, ← Real.exp_add, show γ*M*s + γ*M*d = γ*t by
      unfold t ingoingTime s; ring]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc.size t)).trans hv

theorem signal_split (hM : 0 < M) (t₀ : ℝ) (F : Field) (χ : ℝ → ℂ)
    (m : ℤ) (x : Point M) :
    coeff (ringAt F x) m = shortPart F χ m x + (radiusNorm M x.r)⁻¹ •
      signal M t₀ F χ m x.r x.θ (relativeTime t₀ x) := by
  have hr : 0 < radiusNorm M x.r := by unfold radiusNorm; positivity
  simp only [signal, recover_time hM, shortPart, ringAt, Complex.real_smul, Complex.ofReal_inv]
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),one_mul]
  ring

end
end ExtremalKerr

