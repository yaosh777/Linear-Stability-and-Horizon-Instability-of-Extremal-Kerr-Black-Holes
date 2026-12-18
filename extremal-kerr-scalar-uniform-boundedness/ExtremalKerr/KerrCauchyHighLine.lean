import ExtremalKerr.CauchyReduction
import ExtremalKerr.KerrLaplaceWeighted

/-! Identification of the high imaginary-axis angular state of the Cauchy solution. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set AngularSpectral Radial.Entire
attribute [local instance] positivePeriod

/-- The same Cauchy transform satisfies the regular-chart stationary equation
and the radial weight condition at every sufficiently high imaginary frequency. -/
theorem CauchyEstimates.highLine {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop,
      0 < s ∧
      Chart.StationaryState M s J
        (Chart.transformed s (Chart.cut χ (Chart.lift F))) (directRing s χ F) ∧
      ∀ m : ℤ,
        Continuous (kerrLaplaceState M h.cont χ ((s:ℂ)*I) m) ∧
        Integrable (fun y => ‖(kerrAxisWeight M s y:ℂ) • kerrLaplaceState M h.cont χ ((s:ℂ)*I) m y‖^2) ∧
        ∀ r, M < r →
          (polarFourier m).symm (laplaceAngularCoefficients h.cont χ ((s:ℂ)*I) m r) =ᵐ[polarArea]
            fun θ => coeff (directRing s χ F r θ) m := by
  have hs := h.spatial.states h.cont h.switch h.first h.second h.equation h.components h.energy h.slices
  filter_upwards [hs,eventually_ge_atTop (γ+v+1),eventually_gt_atTop (0:ℝ)] with s hState hD hs₀
  refine ⟨hs₀,hState,?_⟩
  intro m
  have hIm : ((s:ℂ)*I).im = s := by simp [mul_im]
  obtain ⟨hInt,hContinuity,hSq⟩ := laplaceAngular_weighted hM h.slices h.energy h.cont h.switch
    ((s:ℂ)*I) (hIm.symm ▸ hD) m
  refine ⟨hContinuity,by simpa only [hIm] using hSq,?_⟩
  intro r hr
  apply laplaceAngularCoefficients_imag_ae h.cont χ s m r (hInt r hr)
  intro θ hθ
  have hγ : γ < s := by linarith [h.slices.speed]
  exact switchedRing_int h.cont h.switch (h.energy.growth h.slices.control) hγ hr hθ

/-- High-line construction from localized geometric data and the given
time-domain estimates for its classical evolution. -/
theorem Chart.CauchySolution.highLine {M R₀ b : ℝ} {f g : Datum}
    {F G H : Field} {χ : ℝ → ℂ} {J : Fin 7 → Field}
    (h : Chart.CauchySolution M f g F) (hM : 0 < M)
    (hData : Localized M R₀ f g) (he : EvolutionEstimates M b χ F G H J) :
    ∀ᶠ s : ℝ in atTop,
      0 < s ∧
      Chart.StationaryState M s J
        (Chart.transformed s (Chart.cut χ (Chart.lift F))) (directRing s χ F) ∧
      ∀ m : ℤ,
        Continuous (kerrLaplaceState M he.cont χ ((s:ℂ)*I) m) ∧
        Integrable (fun y => ‖(kerrAxisWeight M s y:ℂ) • kerrLaplaceState M he.cont χ ((s:ℂ)*I) m y‖^2) ∧
        ∀ r, M < r →
          (polarFourier m).symm (laplaceAngularCoefficients he.cont χ ((s:ℂ)*I) m r) =ᵐ[polarArea]
            fun θ => coeff (directRing s χ F r θ) m := by
  obtain ⟨k,hk⟩ := he.cauchy hM hData h
  exact hk.highLine hM

end
end ExtremalKerr

