import ExtremalKerr.StaticMatch
import ExtremalKerr.Reduction

/-!
# Matching one regular stationary solution

Only existence of one regular spatial representative at high damping
is needed on the spectral side. Equality with the direct transform
is a consequence of uniqueness for the common source.
-/

namespace ExtremalKerr
noncomputable section
open Real Set Filter
attribute [local instance] positivePeriod

def RegularResponse (M t₀ : ℝ) (J : Fin 7 → Field) (A : ℤ → ℝ) : Prop :=
  ∀ m r, M < r → ∀ θ ∈ Icc 0 π, ∃ W : ℂ → ℂ,
    UpperResponse m (A m) W ∧
      ∀ᶠ a : ℝ in atTop, ∃ u Z, Chart.StationaryState M (a/M) J u Z ∧
        Chart.Extendible M u ∧ W (line a 0) = staticCoefficient M t₀ a Z m r θ

def RegularTransform (M : ℝ) (χ : ℝ → ℂ) (F : Field) : Prop :=
  ∀ᶠ s : ℝ in atTop, Chart.Extendible M (Chart.transformed s (Chart.cut χ (Chart.lift F)))

variable {M R₀ v γ b t₀ : ℝ} {χ : ℝ → ℂ} {F G H : Field}
  {J : Fin 7 → Field} {E : ℝ → ℝ}

theorem CauchyEstimates.regular_test (h : CauchyEstimates M R₀ v γ b χ F G H J E)
    (hM : 0 < M) (he : RegularTransform M χ F) {cost : ℤ → ℝ}
    (hs : RegularResponse M t₀ J cost) : StationaryTest M t₀ χ F cost := by
  intro m r hr θ hθ
  obtain ⟨W,hw,hrep⟩ := hs m r hr θ hθ
  refine ⟨W,hw,?_⟩
  have ha : Tendsto (fun a : ℝ => a/M) atTop atTop := tendsto_id.atTop_div_const hM
  have states := h.spatial.states h.cont h.switch h.first h.second h.equation h.components h.energy h.slices
  filter_upwards [hrep,ha.eventually states,ha.eventually he,
    ha.eventually (eventually_ge_atTop (γ+v+1)),eventually_ge_atTop (1:ℝ)]
    with a hu hdirect hu' hb h₁
  obtain ⟨u,Z,hZ,hreg,hW⟩ := hu
  have hhigh : 1 ≤ M*(a/M) := by rwa [mul_div_cancel₀ _ hM.ne']
  have hz := hZ.unique hdirect hreg hu' hM hhigh hr hθ
  have hγ : γ < a/M := by change γ+v+1 ≤ a/M at hb; linarith [h.slices.speed]
  have hi := switchedRing_int h.cont h.switch (h.energy.growth h.slices.control) hγ hr hθ
  rw [hW, staticCoefficient, hz, directRing_coeff hi]
  rfl

theorem scalar_regular_reduction (hM : 0 < M)
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (he : RegularTransform M χ F)
    {C : ℝ} (hC : 0 ≤ C) (hs : RegularResponse M t₀ J (sourceCost M R₀ v b C J)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) :=
  h.bound_of_test hM hC (h.regular_test hM he hs)

end
end ExtremalKerr

