import ExtremalKerr.AmbientData

/-!
# The scalar reduction for an ordinary smooth extension

The field is the restriction of two smooth real functions of time,
radius and the three ambient Cartesian coordinates to the unit sphere.
Only the physical wave equation and the two Cauchy traces are imposed.
This reduction takes a frequency estimate as input. The full proof supplies it in later modules.
-/

namespace ExtremalKerr
noncomputable section
open Real Set Chart.Energy.Frame
attribute [local instance] positivePeriod

variable {M R₀ t₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}

structure Solves (M : ℝ) (f g : Datum) (u v : Smooth Ambient) : Prop where
  equation : ∀ t r θ a, 0 < t → M < r → θ ∈ Ioo 0 π →
    Chart.wave M (Chart.lift (Smooth.field u v)) t r θ a = 0
  initial : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a : ℝ,
    Chart.lift (Smooth.field u v) 0 r θ a = f r θ (a : Azimuth) ∧
    Chart.normal M (Chart.lift (Smooth.field u v)) 0 r θ a = g r θ (a : Azimuth)

theorem Solves.classical (h : Solves M f g u v) :
    Chart.CauchySolution M f g (Smooth.field u v) :=
  ⟨Smooth.homogeneous u v h.equation,⟨_,_,Smooth.classical_field u v M⟩,h.initial⟩

theorem Solves.unique {u' v' : Smooth Ambient} (h : Solves M f g u v)
    (h' : Solves M f g u' v') (hM : 0 < M)
    {t r θ : ℝ} (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Icc 0 π) :
    Smooth.field u v t r θ = Smooth.field u' v' t r θ :=
  h.classical.unique h'.classical hM ht hr hθ

theorem Solves.derivative_growth (h : Solves M f g u v) (hM : 0 < M) (hR : M ≤ R₀)
    (hs : Localized M R₀ f g) : ClassicalGrowth M (Smooth.field u v) :=
  (Smooth.regular u v M).growth hM hR hs h.classical

def switchedSource (M : ℝ) (u v : Smooth Ambient) := (Smooth.regular u v M).source

theorem Solves.source_support (h : Solves M f g u v)
    (hM : 0 < M) (hs : Localized M R₀ f g) (i : Fin 7)
    {t r θ : ℝ} (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Icc 0 π)
    (hn : switchedSource M u v i t r θ ≠ 0) : t ∈ Icc 1 2 ∧ r ≤ R₀+128*t :=
  (Smooth.regular u v M).source_support hM hs h.classical i ht hr hθ hn

theorem scalar_geometric_reduction
    (hM : 0 < M) (hR : M ≤ R₀) (hs : Localized M R₀ f g) (h : Solves M f g u v)
    {C : ℝ} (hC : 0 ≤ C)
    (hr : RegularResponse M t₀ (switchedSource M u v)
      (sourceCost M R₀ 128 2 C (switchedSource M u v))) :
    ∃ B : ℝ, AbsoluteBound M (Smooth.field u v) B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ (Smooth.field u v)) ∧
        sSup (exteriorValues M δ (Smooth.field u v)) ≤ B/(M+δ) :=
  scalar_frame_reduction hM hR hs h.classical (Smooth.joint u v)
    (Smooth.regular u v M) hC hr

end
end ExtremalKerr
