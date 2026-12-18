import ExtremalKerr.Thresholds

/-! The real-axis and horizontal-line integrals in the inversion estimate. -/

namespace ExtremalKerr
noncomputable section
open Real MeasureTheory

def center (m : ℤ) : ℝ := (m : ℝ) / 2

def majorant (m : ℤ) (ω : ℝ) : ℝ :=
  weightCost * late m * (bump (scale m) 0 ω + bump (scale m) (center m) ω)

def inversionCost : ℝ := weightCost * (kernelMass + kernelMass)
theorem inversionCost_nonneg : 0 ≤ inversionCost :=
  mul_nonneg weightCost_nonneg (add_nonneg kernelMass_nonneg kernelMass_nonneg)

theorem majorant_integrable (m : ℤ) : Integrable (majorant m) :=
  ((bump_integrable (scale_pos m) 0).add
    (bump_integrable (scale_pos m) (center m))).const_mul _

theorem majorant_mass (m : ℤ) :
    (∫ ω, majorant m ω) = inversionCost * late m := by
  unfold majorant inversionCost
  rw [integral_const_mul, integral_add (bump_integrable (scale_pos m) 0)
    (bump_integrable (scale_pos m) (center m)), bump_mass (scale_pos m),
    bump_mass (scale_pos m)]
  ring

theorem bump_nonneg {s : ℝ} (hs : 0 < s) (c ω : ℝ) : 0 ≤ bump s c ω :=
  div_nonneg (kernel_nonneg _) hs.le

theorem two_centers (m : ℤ) {ω d e : ℝ} (h0 : ω ≠ 0) (hc : ω ≠ center m)
    (hd : |ω| ≤ d) (he : |ω-center m| ≤ e) :
    responseWeight m (scale m+d) d e ≤ majorant m ω := by
  have hs : scale m ≤ scale m+d := le_add_of_nonneg_right ((abs_nonneg _).trans hd)
  have ht : |ω| ≤ scale m+d := hd.trans (le_add_of_nonneg_left (scale_pos _).le)
  have hp := mul_nonneg weightCost_nonneg (late_nonneg m)
  unfold majorant
  rcases le_total |ω| |ω-center m| with h|h
  · apply le_trans (one_center m h0 hs (by simpa using ht)
      (by simpa using hd) (by simpa using h.trans he))
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (bump_nonneg (scale_pos m) _ _)) hp
  · apply le_trans (one_center m hc hs (h.trans ht) (h.trans hd) he)
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (bump_nonneg (scale_pos m) _ _)) hp

def contourWeight (m : ℤ) (η ω : ℝ) : ℝ :=
  let z : ℂ := ⟨ω,η⟩
  responseWeight m (scale m + ‖z‖) ‖z‖ ‖z - (center m : ℂ)‖

theorem contour_le_ae (m : ℤ) (η : ℝ) :
    ∀ᵐ ω : ℝ, contourWeight m η ω ≤ majorant m ω := by
  filter_upwards [volume.ae_ne (0:ℝ), volume.ae_ne (center m)] with ω h0 hc
  let z : ℂ := ⟨ω,η⟩
  exact two_centers m h0 hc (Complex.abs_re_le_norm z)
    (Complex.abs_re_le_norm (z - (center m : ℂ)))

variable {V : Type*} [NormedAddCommGroup V]

/-- In particular V may be a Banach space of continuous bounded spatial
responses. No continuity or value at an exceptional frequency is needed. -/
theorem horizontal_integral {m : ℤ} {η E : ℝ} {W : ℝ → V} (hE : 0 ≤ E)
    (hmeas : AEStronglyMeasurable W)
    (h : ∀ᵐ ω : ℝ, ‖W ω‖ ≤ E * contourWeight m η ω) :
    Integrable W ∧ (∫ ω, ‖W ω‖) ≤ inversionCost * late m * E := by
  have hbound : ∀ᵐ ω : ℝ, ‖W ω‖ ≤ E * majorant m ω := by
    filter_upwards [h, contour_le_ae m η] with ω hw ht
    exact hw.trans (mul_le_mul_of_nonneg_left ht hE)
  have hI := (majorant_integrable m).const_mul E
  have hi := hI.mono' hmeas hbound
  refine ⟨hi, (integral_mono_ae hi.norm hI hbound).trans_eq ?_⟩
  rw [integral_const_mul, majorant_mass, mul_comm]

/-- The full sum over m, even when the heights are chosen separately. -/
theorem summed_integral {E : ℤ → ℝ} {N : ℝ} (hN : SquareBudget E N)
    (η : ℤ → ℝ) {W : ℤ → ℝ → V}
    (hmeas : ∀ m, AEStronglyMeasurable (W m))
    (h : ∀ m, ∀ᵐ ω : ℝ, ‖W m ω‖ ≤ E m * contourWeight m (η m) ω) :
    (∀ m, Integrable (W m)) ∧ Summable (fun m => ∫ ω, ‖W m ω‖) ∧
    (∑' m, ∫ ω, ‖W m ω‖) ≤ inversionCost * (l2size late * N) := by
  have hi (m : ℤ) := horizontal_integral (hN.2.1 m) (hmeas m) (h m)
  have hle (m : ℤ) : (∫ ω, ‖W m ω‖) ≤ inversionCost * (late m * E m) := by
    rw [← mul_assoc]
    exact (hi m).2
  have hsum := weighted_sum late_nonneg late_sq_summable hN
  have hdom := hsum.1.mul_left inversionCost
  have ht := hdom.of_nonneg_of_le (fun m => integral_nonneg (fun ω => norm_nonneg _)) hle
  refine ⟨fun m => (hi m).1, ht, (ht.tsum_le_tsum hle hdom).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum.2 inversionCost_nonneg

end
end ExtremalKerr

