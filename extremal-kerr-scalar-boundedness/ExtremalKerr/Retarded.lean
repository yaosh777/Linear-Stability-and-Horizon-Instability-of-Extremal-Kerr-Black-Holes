import ExtremalKerr.Contour

/-!
# Retarded support of the inverse response

W denotes the response after multiplication by exp(-i t₀ ζ).
The inverse factor is exp(-i (t-t₀) ζ). We move horizontal lines only
inside the open upper half-plane, with no indentation at the thresholds.
-/

namespace ExtremalKerr
noncomputable section
open Complex MeasureTheory Filter Set Topology

def oscillate (d : ℝ) (z : ℂ) := Complex.exp (-I * d * z)

theorem oscillate_norm (d η ω : ℝ) : ‖oscillate d (line η ω)‖ = Real.exp (d*η) := by
  rw [oscillate, Complex.norm_exp]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,neg_re,neg_im,I_re,I_im,line_im,line_re]
  congr 1
  ring

structure UpperResponse (m : ℤ) (C : ℝ) (W : ℂ → ℂ) : Prop where
  cost : 0 ≤ C
  hol : DifferentiableOn ℂ W upper
  bound : ∀ η, 0 < η → ∀ ω, ω ≠ 0 → ω ≠ center m →
    ‖W (line η ω)‖ ≤ C * contourWeight m η ω
  trace : ∀ ω, ω ≠ 0 → ω ≠ center m →
    Tendsto (fun η => W (line η ω)) (𝓝[>] 0) (𝓝 (W (line 0 ω)))

variable {m : ℤ} {C d : ℝ} {W : ℂ → ℂ}
def integrand (d : ℝ) (W : ℂ → ℂ) (z : ℂ) := oscillate d z * W z

theorem UpperResponse.hol_mul (h : UpperResponse m C W) (d : ℝ) :
    DifferentiableOn ℂ (integrand d W) upper := by
  have ho : Differentiable ℂ (oscillate d) := by unfold oscillate; fun_prop
  exact ho.differentiableOn.mul h.hol

theorem UpperResponse.estimate (h : UpperResponse m C W) (d : ℝ)
    {η ω : ℝ} (hη : 0 < η) (h0 : ω ≠ 0) (hc : ω ≠ center m) :
    ‖integrand d W (line η ω)‖ ≤ Real.exp (d*η) * (C * majorant m ω) := by
  rw [integrand, norm_mul, oscillate_norm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply le_trans (h.bound _ hη _ h0 hc)
  apply mul_le_mul_of_nonneg_left _ h.cost
  let z : ℂ := ⟨ω,η⟩
  exact two_centers m h0 hc (Complex.abs_re_le_norm z)
    (Complex.abs_re_le_norm (z - (center m : ℂ)))

theorem UpperResponse.dominates (h : UpperResponse m C W) (hd : d < 0) :
    Dominates m C (integrand d W) := by
  intro η hη ω h0 hc
  have he := h.estimate d hη h0 hc
  have hp := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans he) (Real.exp_pos _)
  apply he.trans
  exact mul_le_of_le_one_left hp (Real.exp_le_one_iff.mpr (mul_neg_of_neg_of_pos hd hη).le)

theorem UpperResponse.vanish_above (h : UpperResponse m C W) (hd : d < 0)
    {a : ℝ} (ha : 0 < a) :
    (∫ x, integrand d W (line a x)) = 0 := by
  have ht : Tendsto (fun η : ℝ => Real.exp (d*η)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hd)
  have hlim := ht.mul_const (∫ ω, C * majorant m ω)
  rw [zero_mul] at hlim
  have hz : Tendsto (fun _ : ℝ => ‖∫ x, integrand d W (line a x)‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall (fun _ => norm_nonneg _))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
    rw [shift (h.hol_mul d) (h.dominates hd) ha hη, ← integral_const_mul]
    apply norm_integral_le_of_norm_le
      (((majorant_integrable m).const_mul C).const_mul (Real.exp (d*η)))
    filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (center m)] with ω h0 hc
    exact h.estimate d hη h0 hc
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz)

theorem UpperResponse.bounded_height (h : UpperResponse m C W) (d : ℝ)
    {H η ω : ℝ} (hy : 0 < η) (hH : η ≤ H)
    (h0 : ω ≠ 0) (hc : ω ≠ center m) :
    ‖integrand d W (line η ω)‖ ≤ (Real.exp (|d| * H)*C) * majorant m ω := by
  have hh := h.estimate d hy h0 hc
  have hpos := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh) (Real.exp_pos _)
  have ht : d*η ≤ |d| * H := mul_le_mul (le_abs_self _) hH hy.le (abs_nonneg _)
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) hpos)

theorem UpperResponse.shift_any (h : UpperResponse m C W) (d : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, integrand d W (line a x)) = ∫ x, integrand d W (line b x) := by
  apply shift_between (m := m) (C := Real.exp (|d| * max a b)*C) (h.hol_mul d) _ ha hb
  intro η hη ω h0 hc
  exact h.bounded_height d (between_pos ha hb hη) hη.2 h0 hc

/-- The real boundary is reached by dominated convergence for every
observation time, including times after the source has been switched on. -/
theorem UpperResponse.move_boundary (h : UpperResponse m C W) (d : ℝ)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω => integrand d W (line 0 ω)) ∧
    (∫ ω, integrand d W (line 0 ω)) = ∫ ω, integrand d W (line a ω) := by
  let η (n : ℕ) := 1 / ((n : ℝ)+1)
  let G (n : ℕ) (ω : ℝ) := integrand d W (line (η n) ω)
  let g (ω : ℝ) := integrand d W (line 0 ω)
  have hη (n : ℕ) : 0 < η n := by unfold η; positivity
  have hn : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn' : Tendsto η atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hn, Eventually.of_forall hη⟩
  have hmeas (n : ℕ) : AEStronglyMeasurable (G n) volume :=
    line_measurable (h.hol_mul d) (hη n)
  have hlim : ∀ᵐ ω : ℝ, Tendsto (fun n => G n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (center m)] with ω h0 hc
    have ho : Continuous (fun s => oscillate d (line s ω)) := by unfold oscillate line; fun_prop
    exact (ho.continuousAt.tendsto.comp hn).mul ((h.trace ω h0 hc).comp hn')
  let D := Real.exp (|d| * 1) * C
  have hbd (n : ℕ) : ∀ᵐ ω : ℝ, ‖G n ω‖ ≤ D * majorant m ω := by
    filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (center m)] with ω h0 hc
    have hle : η n ≤ 1 := by
      unfold η
      rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact h.bounded_height d (hη n) hle h0 hc
  have hi := (majorant_integrable m).const_mul D
  constructor
  · apply hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim)
    filter_upwards [hlim, ae_all_iff.mpr hbd] with ω hw hb
    exact le_of_tendsto hw.norm (Eventually.of_forall hb)
  · have ht := tendsto_integral_filter_of_dominated_convergence
      (fun ω => D * majorant m ω) (Eventually.of_forall hmeas)
      (Eventually.of_forall hbd) hi hlim
    apply tendsto_nhds_unique ht
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n =>
      h.shift_any d ha (hη n)))

/-- Absolute convergence and vanishing before the onset of the source. -/
theorem UpperResponse.retarded (h : UpperResponse m C W) (hd : d < 0) :
    Integrable (fun ω => integrand d W (line 0 ω)) ∧
    (∫ ω, integrand d W (line 0 ω)) = 0 := by
  have hh := h.move_boundary d one_pos
  exact ⟨hh.1,hh.2.trans (h.vanish_above hd one_pos)⟩

end
end ExtremalKerr

