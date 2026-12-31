import ExtremalKerr.KerrFrequencySource

/-! Radial L¹ control on compact sets of upper Kerr frequencies. -/

namespace ExtremalKerr.Chart
noncomputable section
open Complex MeasureTheory Set Filter Radial.Entire
attribute [local instance] positivePeriod

private theorem radial_unweight_bound {M H η Y x C u : ℝ}
    (hM : 0 < M) (hη : 0 ≤ η) (hη' : η ≤ H) (hx : x ≤ Y) (hC : 0 ≤ C)
    (hw : M*Real.exp (-(2*M*η)*x)*u ≤ C*Real.exp (x/2)) :
    u ≤ ((C/M)*Real.exp (2*M*H*max 0 Y))*Real.exp (x/2) := by
  have hExp : Real.exp (2*M*η*x) ≤ Real.exp (2*M*H*max 0 Y) := by
    apply Real.exp_le_exp.mpr
    rw [mul_assoc (2*M),mul_assoc (2*M)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hM.le)
    exact (mul_le_mul_of_nonneg_left (hx.trans (le_max_right _ _)) hη).trans
      (mul_le_mul_of_nonneg_right hη' (le_max_left _ _))
  calc
    _ ≤ (C*Real.exp (x/2))/(M*Real.exp (-(2*M*η)*x)) :=
      (le_div_iff₀ (mul_pos hM (Real.exp_pos _))).mpr ((mul_comm u _).le.trans hw)
    _ = ((C/M)*Real.exp (2*M*η*x))*Real.exp (x/2) := by
      rw [neg_mul,Real.exp_neg]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp (div_nonneg hC hM.le)) (Real.exp_pos _).le

private theorem radial_exp_majorant_integrable (A Y : ℝ) :
    Integrable ((Iic Y).indicator (fun x : ℝ => A*Real.exp (x/2))) := by
  have hE : IntegrableOn (fun x => Real.exp (x/2)) (Iic Y) := by
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm ((2:ℝ)⁻¹)] using
      integrableOn_exp_mul_Iic (a := (1:ℝ)/2) (by norm_num) Y
  exact (integrable_indicator_iff measurableSet_Iic).mpr (hE.const_mul A)

set_option maxHeartbeats 1400000 in
/-- The actual switched source has uniform radial L¹ control on a compact
set in the closed upper half-plane. The bound includes the horizon end. -/
theorem CauchyEstimates.logarithmicFrequencySource_integrable_compact_upper
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ)
    {K : Set ℂ} (hK : IsCompact K) {H₀ : ℝ} (hIm : ∀ ζ ∈ K, ζ.im ∈ Icc 0 H₀) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ζ ∈ K, Integrable (L ζ) ∧ (∫ x, ‖L ζ x‖) ≤ D := by
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  obtain ⟨Y,C,hC,hS,hWt⟩ := h.logarithmicFrequencySource_weighted_majorant hM m hK
  change (∀ ζ ∈ K, ∀ x > Y, L ζ x = 0) at hS
  change (∀ ζ ∈ K, ∀ x ≤ Y, ‖(kerrAxisWeight M ζ.im x:ℂ) • L ζ x‖ ≤ C*Real.exp (x/2)) at hWt
  let A := (C/M)*Real.exp (2*M*H₀*max 0 Y)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg hC hM.le) (Real.exp_pos _).le
  let ρ : ℝ → ℝ := (Iic Y).indicator (fun x => A*Real.exp (x/2))
  have hρ : Integrable ρ := radial_exp_majorant_integrable A Y
  have hρ₀ (x : ℝ) : 0 ≤ ρ x :=
    indicator_nonneg (s := Iic Y) (f := fun x => A*Real.exp (x/2))
      (fun x _ => mul_nonneg hA (Real.exp_pos _).le) x
  have hCty : Continuous (fun p : ℂ × ℝ => L p.1 p.2) :=
    logarithmicFrequencySource_continuous M b (h.components.continuous 0) m
  have hBd (ζ : ℂ) (hζ : ζ ∈ K) (x : ℝ) : ‖L ζ x‖ ≤ ρ x := by
    by_cases hx : x ≤ Y
    · obtain ⟨hη,hη'⟩ := hIm ζ hζ
      have hLe := hWt ζ hζ x hx
      rw [norm_smul,Complex.norm_of_nonneg (kerrAxisWeight_pos hM ζ.im x).le] at hLe
      have hw : M*Real.exp (-(2*M*ζ.im)*x)*‖L ζ x‖ ≤ C*Real.exp (x/2) :=
        (mul_le_mul_of_nonneg_right (kerrAxisWeight_lower hM hη x) (norm_nonneg _)).trans hLe
      change ‖L ζ x‖ ≤ (Iic Y).indicator (fun x => A*Real.exp (x/2)) x
      rw [indicator_of_mem (show x ∈ Iic Y from hx)]
      exact radial_unweight_bound hM hη hη' hx hC hw
    · change ‖L ζ x‖ ≤ (Iic Y).indicator (fun x => A*Real.exp (x/2)) x
      rw [indicator_of_notMem (show x ∉ Iic Y from hx),hS ζ hζ x (lt_of_not_ge hx),norm_zero]
  change ∃ D : ℝ, 0 ≤ D ∧ ∀ ζ ∈ K, Integrable (L ζ) ∧ (∫ x, ‖L ζ x‖) ≤ D
  refine ⟨∫ x, ρ x,integral_nonneg hρ₀,?_⟩
  intro ζ hζ
  let e : ℝ → ℂ × ℝ := fun x => (ζ,x)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hLc : Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e) := hCty.comp he
  have hInt : Integrable (L ζ) := hρ.mono' hLc.aestronglyMeasurable (Eventually.of_forall (hBd ζ hζ))
  exact ⟨hInt,integral_mono hInt.norm hρ (hBd ζ hζ)⟩

end
end ExtremalKerr.Chart
