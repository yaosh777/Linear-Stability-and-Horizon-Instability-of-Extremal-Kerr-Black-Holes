import ExtremalKerr.EndControl

/-!
# The spatial problem at positive damping

The class used for comparison is stated without reference to an evolving
field. The stationary expression contains R², D², P², and R P. We record
existence of each derivative so that none is evaluated by a default rule.
-/

namespace ExtremalKerr.Chart
noncomputable section
open Set Real MeasureTheory Filter Topology

structure SpatialJet (u : Function4) (r θ a : ℝ) : Prop where
  radial : DifferentiableAt ℝ (fun x => u 0 x θ a) r
  polar : DifferentiableAt ℝ (fun x => u 0 r x a) θ
  azimuth : DifferentiableAt ℝ (fun x => u 0 r θ x) a
  rr : DifferentiableAt ℝ (fun x => R u 0 x θ a) r
  dd : DifferentiableAt ℝ (fun x => D u 0 r x a) θ
  pp : DifferentiableAt ℝ (fun x => P u 0 r θ x) a
  rp : DifferentiableAt ℝ (fun x => P u 0 x θ a) r

variable {s M r θ : ℝ} {f : Function4}

theorem Transformable.jet (h : Transformable M s f)
    (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    SpatialJet (transformed s f) r θ a := by
  have hi := (h.time_int r hr θ hθ a).1
  obtain ⟨h0,hr1,hd1,hp1⟩ := h.spatial r hr θ hθ a
  have hR := h0.radial.transform hi
  have hD := h0.polar.transform hi
  have hP := h0.azimuth.transform hi
  refine ⟨hR.2.differentiableAt,hD.2.differentiableAt,hP.2.differentiableAt,?_,?_,?_,?_⟩
  · apply HasDerivAt.differentiableAt
    apply (hr1.radial.transform hR.1).2.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact ((h.spatial x hx θ hθ a).1.R_moment (h.time_int x hx θ hθ a).1).value.symm
  · apply HasDerivAt.differentiableAt
    apply (hd1.polar.transform hD.1).2.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
    exact ((h.spatial r hr x hx a).1.D_moment (h.time_int r hr x hx a).1).value.symm
  · apply HasDerivAt.differentiableAt
    apply (hp1.azimuth.transform hP.1).2.congr_of_eventuallyEq
    exact Eventually.of_forall fun x =>
      ((h.spatial r hr θ hθ x).1.P_moment (h.time_int r hr θ hθ x).1).value.symm
  · apply HasDerivAt.differentiableAt
    apply (hp1.radial.transform hP.1).2.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact ((h.spatial x hx θ hθ a).1.P_moment (h.time_int x hx θ hθ a).1).value.symm

attribute [local instance] positivePeriod

/-- u holds the spatial derivatives. Z is the same function presented on
the azimuthal circle, with continuous polar traces at the axes. -/
structure StationaryState (M s : ℝ) (J : Fin 7 → Field)
    (u : Function4) (Z : ℝ → ℝ → RingField) : Prop where
  jets : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, SpatialJet u r θ a
  equation : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, stationary M s u r θ a = rhs s J r θ a
  represents : ∀ r, M < r → ∀ θ ∈ Icc 0 π, ∀ a : ℝ, Z r θ (a : Azimuth) = u 0 r θ a
  decay : ∃ B : ℝ, 0 ≤ B ∧ ∀ r, M < r → ∀ θ ∈ Icc 0 π, ‖Z r θ‖ ≤ B*exp (-r)
  axes : ∀ r, M < r → ContinuousOn (Z r) (Icc 0 π)

variable {b γ R₀ v : ℝ} {E : ℝ → ℝ} {F : Field} {χ : ℝ → ℂ} {J : Fin 7 → Field}

theorem direct_state (hf : Joint F) (hc : Switch χ b) (hχ : Differentiable ℝ χ)
    (hχ' : Differentiable ℝ (deriv χ)) (hw : Homogeneous M F)
    (hj : SourceComponents M χ F J) (he : EnergyInequality E γ)
    (hsl : SliceEstimate M R₀ v F E) (hs : γ+v+1 ≤ s)
    (hi : Transformable M s (cut χ (lift F))) :
    StationaryState M s J (transformed s (cut χ (lift F))) (directRing s χ F) := by
  obtain ⟨hb,ha⟩ := hsl.end_control he hf hc hs
  have hγ : γ < s := by linarith [hsl.speed]
  exact ⟨fun _ hr _ ht a => hi.jet hr ht a,
    fun _ hr _ ht a => stationary_forced hj hw hc hχ hχ' hi hr ht a,
    fun _ hr _ ht a => directRing_apply (switchedRing_int hf hc
      (he.growth hsl.control) hγ hr ht) a,hb,ha⟩

end
end ExtremalKerr.Chart

