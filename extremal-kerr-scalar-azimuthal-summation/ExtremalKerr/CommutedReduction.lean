import ExtremalKerr.SystemGrowth
import ExtremalKerr.ExteriorProblem

/-!
# From a local system of differentiated fields to the exterior bound

This reduction needs local comparison of finitely many derivatives with
the first derivatives of a system and a bound for its residuals. It does
not assume a growth rate in time for the solution or its derivatives.
-/

namespace ExtremalKerr
noncomputable section
open Set Real Filter Topology
open Chart.Energy
attribute [local instance] positivePeriod

namespace Chart.Energy

variable {M R₀ : ℝ} {f d : C(Event,ℝ)}

theorem Vanishing.radial (h : Vanishing M R₀ f)
    (hd : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
      HasDerivAt (fun y => f (t,y,θ,a)) (d (t,r,θ,a)) r) : Vanishing M R₀ d := by
  intro t ht r hr hx θ hθ a
  have he : (fun y => f (t,y,θ,a)) =ᶠ[𝓝 r] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds hr,Ioi_mem_nhds hx] with y hy hy' using h t ht y hy hy' θ hθ a
  exact (hd t ht r hr θ hθ a).unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he)

theorem Vanishing.polar (h : Vanishing M R₀ f)
    (hd : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
      HasDerivAt (fun y => f (t,r,y,a)) (d (t,r,θ,a)) θ) : Vanishing M R₀ d := by
  intro t ht r hr hx θ hθ a
  have he : (fun y => f (t,r,y,a)) =ᶠ[𝓝 θ] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy using h t ht r hr hx y hy a
  exact (hd t ht r hr θ hθ a).unique ((hasDerivAt_const θ (0:ℝ)).congr_of_eventuallyEq he)

theorem Vanishing.axial (h : Vanishing M R₀ f)
    (hd : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
      HasDerivAt (fun y => f (t,r,θ,y)) (d (t,r,θ,a)) a) : Vanishing M R₀ d := by
  intro t ht r hr hx θ hθ a
  have he : (fun y => f (t,r,θ,y)) =ᶠ[𝓝 a] (fun _ => (0:ℝ)) :=
    Eventually.of_forall fun y => h t ht r hr hx θ hθ y
  exact (hd t ht r hr θ hθ a).unique ((hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq he)

namespace System

variable {ι : Type} [Fintype ι] {U : ι → Scalar} {W : Scalar} {C : ℝ}

structure ControlsJet (U : ι → Scalar) (M : ℝ) (W : Scalar) : Prop where
  v : Controls U M W.v
  q : Controls U M W.q
  b : Controls U M W.b
  rr : Controls U M W.rr
  rq : Controls U M W.rq
  br : Controls U M W.br
  dd : Controls U M W.dd
  bp : Controls U M W.bp

theorem Coupled.derivatives (h : Coupled U M C) (hM : 0 < M)
    (hR : M ≤ R₀) (hz : Initial U M R₀) (hs : SpatialSupport M R₀ W)
    (hc : ControlsJet U M W)
    (hj : ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, W.Jet t r θ a) :
    DerivativeGrowth M (max 1 (rate M C)) W := by
  have hu : Vanishing M R₀ W.u := hs
  have hv : Vanishing M R₀ W.v := hu.radial fun t ht r hr θ hθ a =>
    (hj t ht.le r hr θ hθ a).ur
  have hq : Vanishing M R₀ W.q := hu.polar fun t ht r hr θ hθ a =>
    (hj t ht.le r hr θ hθ a).uθ
  have hp : Vanishing M R₀ W.p := hu.axial fun t ht r hr θ hθ a =>
    (hj t ht.le r hr θ hθ a).ua
  have hb : Vanishing M R₀ W.b := by
    intro t ht r hr hx θ hθ a
    rw [(hj t ht.le r hr θ hθ a).bval,hp t ht r hr hx θ hθ a,zero_div]
  exact ⟨h.pointwise hM hR hz hv hc.v, h.pointwise hM hR hz hq hc.q,
    h.pointwise hM hR hz hb hc.b,
    h.pointwise hM hR hz (hv.radial fun t ht r hr θ hθ a =>
      (hj t ht.le r hr θ hθ a).vr) hc.rr,
    h.pointwise hM hR hz (hq.radial fun t ht r hr θ hθ a =>
      (hj t ht.le r hr θ hθ a).qr) hc.rq,
    h.pointwise hM hR hz (hb.radial fun t ht r hr θ hθ a =>
      (hj t ht.le r hr θ hθ a).br) hc.br,
    h.pointwise hM hR hz (hq.polar fun t ht r hr θ hθ a =>
      (hj t ht.le r hr θ hθ a).qθ) hc.dd,
    h.pointwise hM hR hz (hb.axial fun t ht r hr θ hθ a =>
      (hj t ht.le r hr θ hθ a).ba) hc.bp⟩

end System
end Chart.Energy

variable {M R₀ t₀ : ℝ} {F : Field} {f g : Datum} {J : Fin 7 → Field}

/-- A sufficient local condition. The system can contain differentiated
fields of both real components. Its entries need not be angular modes. -/
def Commuted (M R₀ : ℝ) (F : Field) : Prop :=
  ∃ (U V : Scalar) (n : ℕ) (W : Fin n → Scalar) (C : ℝ),
    Chart.Classical M F U V ∧ System.Coupled W M C ∧ System.Initial W M R₀ ∧
    System.ControlsJet W M U ∧ System.ControlsJet W M V

theorem Commuted.growth (h : Commuted M R₀ F) (hM : 0 < M) (hR : M ≤ R₀)
    (hs : Localized M R₀ f g) (hc : Chart.CauchySolution M f g F) : ClassicalGrowth M F := by
  obtain ⟨U,V,n,W,C,hu,hw,hz,ha,hb⟩ := h
  obtain ⟨su,sv⟩ := hu.support hM hs hc
  exact ⟨U,V,_,_,hu,hw.derivatives hM hR hz su ha hu.left,hw.derivatives hM hR hz sv hb hu.right⟩

theorem scalar_commuted_reduction (hM : 0 < M) (hR : M ≤ R₀) (hs : Localized M R₀ f g)
    (hc : Chart.CauchySolution M f g F) (hf : Joint F) (he : Commuted M R₀ F)
    (hj : Chart.SourceComponents M timeCutoff F J) {C : ℝ} (hC : 0 ≤ C)
    (hr : RegularResponse M t₀ J (sourceCost M R₀ 128 2 C J)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) :=
  scalar_exterior_reduction hM hs hc hf (he.growth hM hR hs hc) hj hC hr

end
end ExtremalKerr
