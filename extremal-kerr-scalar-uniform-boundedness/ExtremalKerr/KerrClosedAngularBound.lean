import ExtremalKerr.KerrRealAngularSum

/-! Real polar estimates using the radial weights at both ends. -/

namespace ExtremalKerr
noncomputable section
open Complex MeasureTheory AngularSpectral Radial.Entire Chart
open scoped Real
attribute [local instance] positivePeriod

private theorem radialWeight_controls_both_ends {M ω κ : ℝ} (hM : 0 < M)
    (hω : ω ≠ 0) (hκ : κ ≠ 0) (y : ℝ) :
    (M+Real.exp y)*(Real.exp (y/2))⁻¹ ≤
      ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |κ|)⁻¹)*
        (1+Real.sqrt (Radial.Entire.radialWeight |ω| κ y)) := by
  let w := 1+Real.sqrt (Radial.Entire.radialWeight |ω| κ y)
  have hω₀ : 0 < Real.sqrt |ω| := Real.sqrt_pos.2 (abs_pos.2 hω)
  have hκ₀ : 0 < Real.sqrt |κ| := Real.sqrt_pos.2 (abs_pos.2 hκ)
  have hExp (x : ℝ) : Real.exp x = Real.exp (x/2)*Real.exp (x/2) := by
    rw [← Real.exp_add,show x/2+x/2 = x by ring]
  have hSqrt (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
    rw [hExp x,← pow_two,Real.sqrt_sq (Real.exp_pos _).le]
  have hFar : Real.exp (y/2) ≤ (Real.sqrt |ω|)⁻¹*w := by
    rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ hω₀,mul_comm]
    have hLe := Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (show 0 ≤ |κ| * Real.exp (-y) by positivity) : |ω| * Real.exp y ≤ Radial.Entire.radialWeight |ω| κ y)
    rw [Real.sqrt_mul (abs_nonneg _),hSqrt] at hLe
    exact hLe.trans (le_add_of_nonneg_left zero_le_one)
  have hNear : (Real.exp (y/2))⁻¹ ≤ (Real.sqrt |κ|)⁻¹*w := by
    rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ hκ₀,mul_comm,← Real.exp_neg]
    have hLe := Real.sqrt_le_sqrt (le_add_of_nonneg_left
      (show 0 ≤ |ω| * Real.exp y by positivity) : |κ| * Real.exp (-y) ≤ Radial.Entire.radialWeight |ω| κ y)
    rw [Real.sqrt_mul (abs_nonneg _),hSqrt,neg_div] at hLe
    exact hLe.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ = Real.exp (y/2)+M*(Real.exp (y/2))⁻¹ := by
      rw [hExp y,add_mul,mul_assoc (Real.exp (y/2)),
        mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one,add_comm]
    _ ≤ (Real.sqrt |ω|)⁻¹*w+M*((Real.sqrt |κ|)⁻¹*w) :=
      add_le_add hFar (mul_le_mul_of_nonneg_left hNear hM.le)
    _ = _ := by dsimp only [w]; ring

/-- Convert a bound with the radial Green weight to a bound for the
physical profile on the complete open exterior. -/
theorem exteriorPolarProfile_real_of_radialWeight {M : ℝ} (hM : 0 < M)
    (m : ℤ) {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (y : ℝ) {u : AngularCoefficients} {B : ℝ}
    (hU : (1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y))*
      ‖sphericalPolarSeries m u‖ ≤ B) :
    (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y u‖ ≤
      ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹)*B := by
  have hRad : ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) y‖ = Real.exp (y/2) := by
    have hw := kerrRadialFactor_weighted_norm hM (m:ℝ) (ω:ℂ) y
    simp only [Complex.ofReal_im,kerrAxisWeight,mul_zero,zero_mul,neg_zero,zero_add,
      Real.exp_zero,mul_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (add_pos hM (Real.exp_pos y)).le] at hw
    exact mul_left_cancel₀ (add_pos hM (Real.exp_pos y)).ne' hw
  let κ := realKappa M (m:ℝ) ω
  let D := (Real.sqrt |ω|)⁻¹+M*(Real.sqrt |κ|)⁻¹
  let W := 1+Real.sqrt (Radial.Entire.radialWeight |ω| κ y)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  rw [exteriorPolarProfile,norm_smul,norm_inv,hRad,← mul_assoc]
  calc
    _ ≤ (D*W)*‖sphericalPolarSeries m u‖ :=
      mul_le_mul_of_nonneg_right (radialWeight_controls_both_ends hM hω hκ y) (norm_nonneg _)
    _ = D*(W*‖sphericalPolarSeries m u‖) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      hU hD

set_option maxHeartbeats 750000 in
/-- The finite angular response on the whole open exterior admits a
radially uniform physical bound with separate factors for the two
critical frequencies. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_both_ends_angular_bound
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (n : ℕ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0)
      (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
      {J₁ J₂ : ℝ → AngularCoefficients},
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      Integrable J₂ → (∀ x, realAngularAction M m ω (L x) (J₁ x)) →
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) → ∀ y,
        let U := kerrRealCumulativeResponse hM m n ω hω hκ hSmall L y
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y U‖ ≤
        ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹)*
          (C*‖polarGraphObservation m‖*(realAngularShift M m ω+M^2*ω^2)*
            (realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖) := by
  obtain ⟨C,hC,hB⟩ := h.cumulativeFrequencyResponse_real_angular_bound hM
  refine ⟨C,hC,?_⟩
  intro m n ω hω hκ hSmall J₁ J₂ L hJ₂ h₁ h₂ y U
  exact exteriorPolarProfile_real_of_radialWeight hM m hω hκ y
    (hB m n hω hκ hSmall hJ₂ h₁ h₂ y)

end
end ExtremalKerr

