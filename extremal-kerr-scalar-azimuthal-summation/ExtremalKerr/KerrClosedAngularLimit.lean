import ExtremalKerr.KerrClosedAngularBound
import ExtremalKerr.KerrRealSourceDecay
import ExtremalKerr.KerrExteriorThresholds

/-! The radially uniform polar estimate for the actual switched source. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory AngularSpectral Radial.Entire Chart
open scoped Topology Real
attribute [local instance] positivePeriod

set_option maxHeartbeats 950000 in
/-- Smooth localized Cauchy data give a common real-frequency majorant
for every admissible finite angular response, including near either
radial end. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_closed_cutoff_decay
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (n : ℕ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0)
      (hn : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ),
      let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m (ω:ℂ)
      let U := kerrRealCumulativeResponse hM m n ω hω hκ hn L y
      (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y U‖ ≤
        C*realClosedFrequencyWeight M m ω := by
  let R := max (M+1) (R₀+v*2)
  have hR : M < R := (lt_add_of_pos_right M zero_lt_one).trans_le (le_max_left _ _)
  obtain ⟨Cs,hCs,hSrc⟩ := hF.logarithmicFrequencySource_real_angular_graph_decay hM hR
    h.components h.sourceCylinderSupport 5
  obtain ⟨Co,hCo,hObs⟩ := polarGraphObservation_uniform_norm
  obtain ⟨Cg,hCg,hRadial⟩ := h.cumulativeFrequencyResponse_real_both_ends_angular_bound hM
  let K := 1+2*M^2+2*M
  let C := Cg*Co*K*Cs
  refine ⟨C,by dsimp [C,K]; positivity,?_⟩
  intro m n ω hω hκ hn y L U
  obtain ⟨J₁,J₂,hInt,h₁,h₂,hSource⟩ := hSrc m ω
  let a := 1+|ω|
  let b := 1+|(m:ℝ)|
  let A := realAngularShift M m ω+M^2*ω^2
  let Lg := (realFrequencyLog M m ω)^2
  let Ls := ∫ x, ‖J₂ x‖
  let D := (Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹
  have hA : 0 ≤ A := by dsimp [A,realAngularShift]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hLs : 0 ≤ Ls := integral_nonneg fun _ => norm_nonneg _
  have hAB : A ≤ K*(a^2*b^2) := shiftedAngularSize_bound hM m ω
  have hBnd : Cg*‖polarGraphObservation m‖*A*Lg*Ls ≤
      Cg*Co*(K*(a^2*b^2))*Lg*(Cs/(a^5*b^5)) := by
    have h₀ := mul_le_mul_of_nonneg_left (hObs m) hCg.le
    have h₁ := mul_le_mul h₀ hAB hA (mul_nonneg hCg.le hCo)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (realFrequencyLog M m ω))
    exact mul_le_mul h₂ hSource hLs (by dsimp [Lg,K,a,b]; positivity)
  calc
    _ ≤ D*(Cg*‖polarGraphObservation m‖*A*Lg*Ls) := hRadial m n hω hκ hn hInt h₁ h₂ y
    _ ≤ D*(Cg*Co*(K*(a^2*b^2))*Lg*(Cs/(a^5*b^5))) :=
      mul_le_mul_of_nonneg_left hBnd hD
    _ = _ := by
      have ha : a ≠ 0 := by dsimp [a]; positivity
      have hb : b ≠ 0 := by dsimp [b]; positivity
      change _ = C*(D*Lg/(a^3*b^3))
      dsimp only [C]
      field_simp [ha,hb]

end
end ExtremalKerr

