import ExtremalKerr.KerrPointwiseBound

/-!
# Uniform boundedness of the massless scalar field outside extremal Kerr

The original fixed-distance theorem is `ExtremalKerr.Solves.exterior_uniform_bound`.
Here the same constant is exhibited simultaneously for every positive separation.
-/

namespace ExtremalKerr

open Chart.Energy.Frame

/-- For a smooth solution with localized geometric Cauchy data, a single
constant controls the field at every future time and every angle, for
all positive separations from the horizon. -/
theorem Solves.uniform_bound_away_from_horizon
    {M R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hR : M ≤ R₀) (hs : Localized M R₀ f g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
      BddAbove (exteriorValues M δ (Smooth.field u v)) ∧
      sSup (exteriorValues M δ (Smooth.field u v)) ≤ B / (M + δ) := by
  obtain ⟨B, hB, bound⟩ := h.closed_uniform_bound hM hR hs
  exact ⟨B, hB, fun _ hδ => bound.supremum hM hδ⟩

end ExtremalKerr
