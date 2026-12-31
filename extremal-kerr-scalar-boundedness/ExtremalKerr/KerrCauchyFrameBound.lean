import ExtremalKerr.ShortTimeCauchyBound
import ExtremalKerr.KerrDyadicPointwiseBound

/-! The closed-exterior scalar estimate in the geometric Cauchy frame norm. -/

namespace ExtremalKerr
noncomputable section
open Real Set Chart.Energy.Frame

/-- Uniform control on the closed exterior and summability of all azimuthal
mode suprema in terms of the Cauchy frame norm. -/
theorem Solves.closed_cauchyFrame_bound {M R₀ : ℝ} (hM : 0 < M) (hR₀ : M ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      Localized M R₀ f g →
      AbsoluteBound M (Smooth.field u v) (C*√(cauchyFrameEnergy M R₀ f g)) := by
  let R := R₀-M+257
  have hR : 1 ≤ R := by dsimp only [R]; linarith only [hR₀]
  have hR' : 0 < R := (by norm_num : (0:ℝ) < 1).trans_le hR
  have hL : R₀+128*2 < M+R := by dsimp only [R]; linarith
  obtain ⟨A,hA,hShort⟩ := Solves.short_mode_cauchy_bound hM hR₀ hL
  obtain ⟨B,hB,hSource⟩ := Solves.dyadicSource_cauchy_bound hM hR' hR₀ hL
  obtain ⟨D,hD,hClosed⟩ := CauchyEstimates.closed_weighted_sourceL2_bound hM hR
  refine ⟨A+D*√B,by positivity,?_⟩
  intro f g u v hSol hLoc
  let E := cauchyFrameEnergy M R₀ f g
  let hF := Smooth.regular u v M
  obtain ⟨G,H,hEvo⟩ := (hSol.derivative_growth hM hR₀ hLoc).estimates hM hLoc hSol.classical
    (Smooth.joint u v) hF.source_spec
  obtain ⟨k,hCauchy⟩ := hEvo.cauchy hM hLoc hSol.classical
  obtain ⟨S,hS,_,hSum,hEarly⟩ := hShort hSol hLoc
  have hLong := hClosed hCauchy hF hL hS hSum hEarly
  have hL2 : dyadicSourceL2 M R (switchedSource M u v) ≤ √B*√E := by
    have h := Real.sqrt_le_sqrt (hSource hSol hLoc)
    dsimp only at h
    rw [Real.sqrt_mul hB] at h
    exact h
  have hCost : A*√E+D*dyadicSourceL2 M R (switchedSource M u v) ≤ (A+D*√B)*√E := by
    rw [add_mul,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL2 hD)
  exact ⟨hLong.mode_bdd,hLong.sum_norm,hLong.sum_le.trans hCost,hLong.reconstruct,
    fun x φ => (hLong.field_le x φ).trans hCost⟩

/-- The quantitative estimate in the region at any fixed positive distance
from the horizon. -/
theorem Solves.exterior_cauchyFrame_bound {M R₀ : ℝ} (hM : 0 < M) (hR₀ : M ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      Localized M R₀ f g →
      ∀ δ > 0, BddAbove (exteriorValues M δ (Smooth.field u v)) ∧
        sSup (exteriorValues M δ (Smooth.field u v)) ≤ (C*√(cauchyFrameEnergy M R₀ f g))/(M+δ) := by
  obtain ⟨C,hC,h⟩ := Solves.closed_cauchyFrame_bound hM hR₀
  exact ⟨C,hC,fun hSol hLoc _ hδ => (h hSol hLoc).supremum hM hδ⟩

end
end ExtremalKerr
