import ExtremalKerr.CauchySobolevEnergy
import ExtremalKerr.KerrCauchyFrameBound

/-! The quantitative scalar estimate in the induced Cauchy Sobolev norm. -/

namespace ExtremalKerr
noncomputable section
open Real Set Chart.Energy.Frame

/-- The uniform closed-exterior bound and the absolute azimuthal sum in
terms of the induced norms of the two Cauchy traces. -/
theorem Solves.closed_cauchySobolev_bound {M R₀ : ℝ} (hM : 0 < M) (hR₀ : M ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      Localized M R₀ f g →
      AbsoluteBound M (Smooth.field u v) (C*inducedCauchySobolevNorm M R₀ hM u v) := by
  obtain ⟨A,hA,hFrame⟩ := Solves.closed_cauchyFrame_bound hM hR₀
  obtain ⟨B,hB,hSobolev⟩ := Solves.cauchyFrameNorm_le_induced hM hR₀
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro f g u v hSol hLoc
  have h := hFrame hSol hLoc
  have hCost : A*√(cauchyFrameEnergy M R₀ f g) ≤ A*B*inducedCauchySobolevNorm M R₀ hM u v := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSobolev hSol) hA
  exact ⟨h.mode_bdd,h.sum_norm,h.sum_le.trans hCost,h.reconstruct,
    fun x φ => (h.field_le x φ).trans hCost⟩

/-- The uniform scalar bound at a fixed positive radial distance from the
event horizon, with the same induced Cauchy norm. -/
theorem Solves.exterior_cauchySobolev_bound {M R₀ : ℝ} (hM : 0 < M) (hR₀ : M ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      Localized M R₀ f g → ∀ δ > 0,
      BddAbove (exteriorValues M δ (Smooth.field u v)) ∧
        sSup (exteriorValues M δ (Smooth.field u v)) ≤
          (C*inducedCauchySobolevNorm M R₀ hM u v)/(M+δ) := by
  obtain ⟨C,hC,h⟩ := Solves.closed_cauchySobolev_bound hM hR₀
  exact ⟨C,hC,fun hSol hLoc _ hδ => (h hSol hLoc).supremum hM hδ⟩

end
end ExtremalKerr
