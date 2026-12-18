import ExtremalKerr.LocalControl
import ExtremalKerr.FrameSystem
import ExtremalKerr.CommutedReduction

/-! # The physical growth assumption follows from smoothness and support -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

variable {M R₀ : ℝ} {U : Fields}

theorem Tower.controls (h : Tower M U) (hM : 0 < M) (hc : Circular M (val U [])) :
    System.ControlsJet (family U 5) M (U []) := by
  obtain ⟨a,b,c⟩ := h.first
  obtain ⟨d,e,f,g,k⟩ := h.second
  exact ⟨a.next.controls h hM hc,b.next.controls h hM hc,c.next.controls h hM hc,
    d.controls h hM hc,e.controls h hM hc,f.controls h hM hc,
    g.controls h hM hc,k.controls h hM hc⟩

theorem Tower.growth (h : Tower M U) (hM : 0 < M) (hR : M ≤ R₀)
    (hc : Circular M (val U [])) (hs : Supported M R₀ (val U []))
    (hw : ∀ x ∈ exterior M, (U []).L M x = 0) :
    ∃ k, DerivativeGrowth M k (U []) := by
  obtain ⟨C,_,hb⟩ := h.system hM hc hw 5
  have he : SpatialSupport M R₀ (U []) :=
    fun t ht r hr hx θ hθ a => hs (t,r,θ,a) ⟨ht,hr,hθ,mem_univ _⟩ hx
  exact ⟨_,hb.derivatives hM hR (h.initial_energy hs 5) he
    (h.controls hM hc) (h.jet [])⟩

theorem Tower.classical_growth (h : Tower M U) (hM : 0 < M) (hR : M ≤ R₀)
    (sol : Scalar.Solution M (U [])) (hp : Scalar.Periodic M (U []))
    (hs : SpatialSupport M R₀ (U [])) :
    ∃ k, DerivativeGrowth M k (U []) :=
  h.growth hM hR
    (fun _x hx => hp _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
    (fun _x hx he => hs _ hx.1 _ hx.2.1 he _ hx.2.2.1 _)
    (fun _x hx => sol.equation _ hx.1 _ hx.2.1 _ hx.2.2.1 _)

end
end ExtremalKerr.Chart.Energy.Frame

namespace ExtremalKerr
noncomputable section
open Chart.Energy.Frame
attribute [local instance] positivePeriod

/-- Smoothness in the regular frame, with no quantitative bounds at
infinite time and no evolution equations for differentiated fields. -/
def FrameSmooth (M : ℝ) (F : Field) : Prop :=
  ∃ U V : Fields, Chart.Classical M F (U []) (V []) ∧ Tower M U ∧ Tower M V

variable {M R₀ t₀ : ℝ} {F : Field} {f g : Datum} {J : Fin 7 → Field}

theorem FrameSmooth.growth (h : FrameSmooth M F) (hM : 0 < M) (hR : M ≤ R₀)
    (hs : Localized M R₀ f g) (hc : Chart.CauchySolution M f g F) : ClassicalGrowth M F := by
  obtain ⟨U,V,hu,ha,hb⟩ := h
  obtain ⟨su,sv⟩ := hu.solutions hc.equation
  obtain ⟨pu,pv⟩ := hu.periodic
  obtain ⟨fu,fv⟩ := hu.support hM hs hc
  obtain ⟨k,hk⟩ := ha.classical_growth hM hR su pu fu
  obtain ⟨j,hj⟩ := hb.classical_growth hM hR sv pv fv
  exact ⟨U [],V [],k,j,hu,hk,hj⟩

theorem scalar_smooth_reduction (hM : 0 < M) (hR : M ≤ R₀) (hs : Localized M R₀ f g)
    (hc : Chart.CauchySolution M f g F) (hf : Joint F) (he : FrameSmooth M F)
    (hj : Chart.SourceComponents M timeCutoff F J) {C : ℝ} (hC : 0 ≤ C)
    (hr : RegularResponse M t₀ J (sourceCost M R₀ 128 2 C J)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) :=
  scalar_exterior_reduction hM hs hc hf (he.growth hM hR hs hc) hj hC hr

end
end ExtremalKerr
