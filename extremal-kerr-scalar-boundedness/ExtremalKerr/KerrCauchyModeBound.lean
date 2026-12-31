import ExtremalKerr.CauchyModeProjection
import ExtremalKerr.KerrCauchySobolevBound

/-! The individual azimuthal supremum is controlled by the induced
Sobolev norm of its projected Cauchy data. -/

namespace ExtremalKerr
noncomputable section
open Set Chart.Energy.Frame
open scoped BigOperators

/-- A constant uniform over the azimuthal number bounds the mode's weighted
supremum by the induced norm of the projected geometric Cauchy data. -/
theorem Solves.mode_cauchySobolev_bound {M R₀ : ℝ} (hM : 0 < M) (hR₀ : M ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      Localized M R₀ f g → ∀ m : ℤ,
        BddAbove (range (sizeAt (M := M) (Smooth.field u v) m)) ∧
        modeSup M (Smooth.field u v) m ≤ C*inducedCauchySobolevNorm M R₀ hM
          (Smooth.modeReal m u v) (Smooth.modeImag m u v) := by
  obtain ⟨C,hC,hClosed⟩ := Solves.closed_cauchySobolev_bound hM hR₀
  refine ⟨C,hC,?_⟩
  intro f g u v hSol hLoc m
  let uₘ := Smooth.modeReal m u v
  let vₘ := Smooth.modeImag m u v
  let B := C*inducedCauchySobolevNorm M R₀ hM uₘ vₘ
  have h := hClosed (hSol.projected m) (hLoc.projected m)
  have hp (x : Point M) : sizeAt (Smooth.field u v) m x ≤ B := by
    calc
      _ = x.r*‖ringAt (Smooth.field uₘ vₘ) x (0 : Azimuth)‖ := by
        simp only [uₘ,vₘ,sizeAt,ringAt,Smooth.field_mode,ringProjection_apply,mode_norm]
      _ ≤ B := h.field_le x 0
  have hb : BddAbove (range (sizeAt (M := M) (Smooth.field u v) m)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hp x
  exact ⟨hb,ciSup_le hp⟩

/-- Theorem 2 for a given smooth Cauchy solution. The individual mode
bound uses its projected displacement and normal trace. The full sum uses
the unprojected data and satisfies the higher-order comparison. -/
theorem Solves.absolute_azimuthal_cauchy_bounds {M R₀ : ℝ} (hM : 0 < M) (hR₀ : M ≤ R₀) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v → Localized M R₀ f g →
        (∀ m : ℤ, BddAbove (range (sizeAt (M := M) (Smooth.field u v) m)) ∧
          modeSup M (Smooth.field u v) m ≤ C₁*inducedCauchySobolevNorm M R₀ hM
            (Smooth.modeReal m u v) (Smooth.modeImag m u v)) ∧
        Summable (modeSup M (Smooth.field u v)) ∧
        (∑' m, modeSup M (Smooth.field u v) m) ≤ C₂*inducedCauchySobolevNorm M R₀ hM u v ∧
        C₂*inducedCauchySobolevNorm M R₀ hM u v ≤ C₂*inducedCauchySobolevNorm₄ M R₀ hM u v := by
  obtain ⟨C₁,hC₁,hMode⟩ := Solves.mode_cauchySobolev_bound hM hR₀
  obtain ⟨C₂,hC₂,hSum⟩ := Solves.closed_cauchySobolev_bound hM hR₀
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro f g u v hSol hLoc
  have h := hSum hSol hLoc
  exact ⟨hMode hSol hLoc,h.sum_norm,h.sum_le,
    mul_le_mul_of_nonneg_left (inducedCauchySobolevNorm_le_order_four hM hR₀ u v) hC₂⟩

end
end ExtremalKerr
