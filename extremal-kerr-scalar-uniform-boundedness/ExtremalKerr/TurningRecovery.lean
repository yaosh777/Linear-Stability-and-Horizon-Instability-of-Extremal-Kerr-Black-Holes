import ExtremalKerr.TurningTail

/-! Propagation of an amplitude estimate through the last interval to a turning point. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

theorem amplitude_inward_oscillatory {q w v : ℝ → ℂ} (h : Solves q w v)
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hEnd : oscillatoryEnergy q w v b ≤ C^2)
    (hq : ∀ y ∈ Icc a b, (q y).im = 0 ∧ 0 ≤ (q y).re)
    {Q₁ : ℝ → ℝ} (hQ : ∀ y ∈ Icc a b, HasDerivAt (fun t => (q t).re) (Q₁ y) y)
    (hUp : ∀ y ∈ Icc a b, 0 ≤ Q₁ y) :
    ∀ y ∈ Icc a b, ‖v y‖ ≤ C ∧ ‖w y‖ ≤ ‖w b‖+C*(b-y) := by
  have hE (y : ℝ) (hy : y ∈ Icc a b) :=
    oscillatory_energy_deriv h (hq y hy).1 (hQ y hy)
  have hM := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun y hy => (hE y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hE y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(hE y (interior_subset hy)).deriv]
      exact mul_nonneg (hUp y (interior_subset hy)) (sq_nonneg _))
  have hVel (y : ℝ) (hy : y ∈ Icc a b) : ‖v y‖ ≤ C := by
    have hY := (hM hy (right_mem_Icc.mpr hab) hy.2).trans hEnd
    have hY' : ‖v y‖^2 ≤ C^2 :=
      (le_add_of_nonneg_right (mul_nonneg (hq y hy).2 (sq_nonneg _))).trans hY
    simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg hC] using sq_le_sq.mp hY'
  intro y hy
  refine ⟨hVel y hy,?_⟩
  have hop := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Icc a b) => (h.first t).hasDerivWithinAt)
    hVel (convex_Icc a b) (right_mem_Icc.mpr hab) hy
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hy.2),neg_sub] at hop
  have htri := norm_add_le (w y-w b) (w b)
  rw [sub_add_cancel] at htri
  exact htri.trans (by linarith)

theorem amplitude_to_turning_scale {q w v : ℝ → ℂ} (h : Solves q w v)
    {a b C H : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hH : 0 < H) (hlen : b-a ≤ H⁻¹)
    (hEnd : oscillatoryEnergy q w v b ≤ C^2*H) (hAmp : ‖w b‖ ≤ C/Real.sqrt H)
    (hq : ∀ y ∈ Icc a b, (q y).im = 0 ∧ 0 ≤ (q y).re)
    {Q₁ : ℝ → ℝ} (hQ : ∀ y ∈ Icc a b, HasDerivAt (fun t => (q t).re) (Q₁ y) y)
    (hUp : ∀ y ∈ Icc a b, 0 ≤ Q₁ y) (y : ℝ) (hy : y ∈ Icc a b) :
    ‖w y‖ ≤ 2*C/Real.sqrt H := by
  let s := Real.sqrt H
  have hs : 0 < s := Real.sqrt_pos.mpr hH
  have hs₂ : s^2 = H := Real.sq_sqrt hH.le
  have hnc : 0 ≤ C*s := mul_nonneg hC hs.le
  have hE : oscillatoryEnergy q w v b ≤ (C*s)^2 := by rw [mul_pow,hs₂]; exact hEnd
  have hbound := (amplitude_inward_oscillatory h hab hnc hE hq hQ hUp y hy).2
  have hl : b-y ≤ H⁻¹ := (by linarith [hy.1] : b-y ≤ b-a).trans hlen
  calc
    _ ≤ C/s+(C*s)*H⁻¹ := hbound.trans (add_le_add hAmp (mul_le_mul_of_nonneg_left hl hnc))
    _ = _ := by change C/s+C*s*H⁻¹ = 2*C/s; rw [← hs₂]; field_simp; ring

end
end ExtremalKerr.Radial.Entire
