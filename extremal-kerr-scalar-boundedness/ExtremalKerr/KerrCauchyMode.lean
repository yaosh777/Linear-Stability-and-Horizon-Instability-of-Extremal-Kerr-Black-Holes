import ExtremalKerr.KerrCauchyHighLine
import ExtremalKerr.KerrModeEquation

/-! The radial equation acts on the weighted transform of the Cauchy solution. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Set MeasureTheory AngularSpectral Radial.Entire
open Chart
attribute [local instance] positivePeriod

/-- The mode constructed from the regular-chart spatial jets represents the
same angular Hilbert vector as the high-line Cauchy transform. -/
theorem CauchyEstimates.highLineMode {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∃ U V : Chart.Energy.Profile,
      PairAt M 0 (transformed s (cut χ (lift F))) U V ∧
      StationaryState M s J (transformed s (cut χ (lift F))) (directRing s χ F) ∧
      ∀ m : ℤ,
        Integrable (fun y => ‖(kerrAxisWeight M s y:ℂ) • kerrLaplaceState M h.cont χ ((s:ℂ)*I) m y‖^2) ∧
        ∀ r, M < r →
          (polarFourier m).symm (laplaceAngularCoefficients h.cont χ ((s:ℂ)*I) m r) =ᵐ[polarArea]
            profileMode m U.u V.u r := by
  filter_upwards [h.highLine hM,h.spatial.highPair] with s hs hp
  obtain ⟨U,V,hUV⟩ := hp
  refine ⟨U,V,hUV,hs.2.1,?_⟩
  intro m
  obtain ⟨_,hW,hRep⟩ := hs.2.2 m
  refine ⟨hW,fun r hr => (hRep r hr).trans ?_⟩
  filter_upwards [polarArea_ae_polarInterval] with θ hθ
  rw [← chartMode_periodicLift,profileMode]
  congr 1
  funext a
  rw [periodicLift,hs.2.1.represents r hr θ (Ioo_subset_Icc_self hθ) a,
    hUV.values hr hθ a]

end
end ExtremalKerr
