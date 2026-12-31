import ExtremalKerr.SmoothReduction
import ExtremalKerr.ConstructSource
import ExtremalKerr.CompactSource

/-!
# Reduction with no additional time-domain estimates

The regularity of the seven source components follows from the same
derivative data as the energy estimate. The response hypothesis concerns
the resulting source, including its azimuthal Sobolev cost.
-/

namespace ExtremalKerr
noncomputable section
open Chart.Energy.Frame
attribute [local instance] positivePeriod

variable {M R₀ t₀ : ℝ} {F : Field} {f g : Datum}

theorem FrameSmooth.source_exists (h : FrameSmooth M F) :
    ∃ J, Chart.SourceComponents M timeCutoff F J := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  exact construct_source he hu hv

def FrameSmooth.source (h : FrameSmooth M F) := h.source_exists.choose

theorem FrameSmooth.source_spec (h : FrameSmooth M F) :
    Chart.SourceComponents M timeCutoff F h.source :=
  h.source_exists.choose_spec

theorem FrameSmooth.source_support (h : FrameSmooth M F)
    (hM : 0 < M) (hs : Localized M R₀ f g) (hc : Chart.CauchySolution M f g F)
    (i : Fin 7) {t r θ : ℝ} (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hn : h.source i t r θ ≠ 0) : t ∈ Set.Icc 1 2 ∧ r ≤ R₀+128*t :=
  component_support hc hM hs h.source_spec i ht hr hθ hn

theorem scalar_frame_reduction (hM : 0 < M) (hR : M ≤ R₀) (hs : Localized M R₀ f g)
    (hc : Chart.CauchySolution M f g F) (hf : Joint F) (he : FrameSmooth M F)
    {C : ℝ} (hC : 0 ≤ C)
    (hr : RegularResponse M t₀ he.source (sourceCost M R₀ 128 2 C he.source)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) :=
  scalar_smooth_reduction hM hR hs hc hf he he.source_spec hC hr

end
end ExtremalKerr
