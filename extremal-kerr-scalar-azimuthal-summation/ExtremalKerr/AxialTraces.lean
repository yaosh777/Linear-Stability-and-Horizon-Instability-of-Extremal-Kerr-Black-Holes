import ExtremalKerr.CauchyData
import ExtremalKerr.ShortTime

/-!
# Azimuthal derivatives on the closed exterior

Use the fundamental theorem along one azimuthal orbit, then pass to
the axes and the horizon by continuity. Periodicity of the derivative
is a consequence of periodicity of the underlying field. This constructs
the two circle-valued profiles used in the short-time estimate.
-/

namespace ExtremalKerr
noncomputable section
open Set Real Filter Topology MeasureTheory
attribute [local instance] positivePeriod

namespace Chart

variable {M t r θ : ℝ} {A B : Energy.Event → ℂ}

def onOrbit (A : Energy.Event → ℂ) (t r θ : ℝ) := fun a => A (t,r,θ,a)

theorem orbit_closure (ha : Continuous A) (hb : Continuous B)
    (hd : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
      HasDerivAt (onOrbit A t r θ) (B (t,r,θ,a)) a)
    (hr : M ≤ r) (ht : θ ∈ Icc 0 π) (a : ℝ) :
    HasDerivAt (onOrbit A t r θ) (B (t,r,θ,a)) a := by
  have hc (r θ : ℝ) : Continuous (onOrbit B t r θ) := by unfold onOrbit; fun_prop
  have he (x : ℝ) : (∫ y in (0:ℝ)..x, onOrbit B t r θ y) =
      onOrbit A t r θ x - onOrbit A t r θ 0 := by
    let f := fun p : ℝ × ℝ => ∫ y in (0:ℝ)..x, onOrbit B t p.1 p.2 y
    let g := fun p : ℝ × ℝ => onOrbit A t p.1 p.2 x - onOrbit A t p.1 p.2 0
    have hf : Continuous f := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry onOrbit
      fun_prop
    have hg : Continuous g := by unfold g onOrbit; fun_prop
    have h : EqOn f g (Ioi M ×ˢ Ioo 0 π) := by
      intro p hp
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd p.1 hp.1 p.2 hp.2 y)
        ((hc p.1 p.2).intervalIntegrable _ _)
    have hh : (r,θ) ∈ closure (Ioi M ×ˢ Ioo 0 π) := by
      rw [closure_prod_eq,closure_Ioi,closure_Ioo pi_pos.ne]
      exact ⟨hr,ht⟩
    exact h.closure hf hg hh
  have hh := intervalIntegral.integral_hasDerivAt_right ((hc r θ).intervalIntegrable 0 a)
    (hc r θ).stronglyMeasurable.stronglyMeasurableAtFilter (hc r θ).continuousAt
  refine (hh.add_const (onOrbit A t r θ 0)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x => (sub_add_cancel _ _).symm.trans
    (congrArg (fun z => z + onOrbit A t r θ 0) (he x).symm)

theorem periodic_slope {f g : ℝ → ℂ} (h : Function.Periodic f (2*π))
    (hd : ∀ x, HasDerivAt f (g x) x) : Function.Periodic g (2*π) := by
  intro a
  have he := (hd (a+2*π)).scomp a ((hasDerivAt_id' a).add_const (2*π))
  have hw : HasDerivAt (fun x => f (x+2*π)) (g (a+2*π)) a := by
    simpa only [Function.comp_def,one_smul] using he
  exact hw.unique ((hd a).congr_of_eventuallyEq (Eventually.of_forall h))

def clamp (M : ℝ) (p : ℝ × ℝ × ℝ) :=
  (max 0 p.1, max M p.2.1, min π (max 0 p.2.2))

@[fun_prop] theorem clamp_cont (M : ℝ) : Continuous (clamp M) := by
  unfold clamp
  fun_prop

theorem clamp_id (h : 0 ≤ t) (hr : M ≤ r) (ht : θ ∈ Icc 0 π) :
    clamp M (t,r,θ) = (t,r,θ) := by
  simp only [clamp,max_eq_right h,max_eq_right hr,max_eq_right ht.1,min_eq_right ht.2]

theorem descend_orbits (h : Continuous A)
    (hp : ∀ t, 0 ≤ t → ∀ r, M ≤ r → ∀ θ ∈ Icc 0 π, Function.Periodic (onOrbit A t r θ) (2*π)) :
    ∃ G : Field, Joint G ∧ ∀ t, 0 ≤ t → ∀ r, M ≤ r → ∀ θ ∈ Icc 0 π,
      periodicLift (G t r θ) = onOrbit A t r θ := by
  let f : C(ℝ × (ℝ × ℝ × ℝ), ℂ) :=
    ⟨fun x => A ((clamp M x.2).1,(clamp M x.2).2.1,(clamp M x.2).2.2,x.1),by fun_prop⟩
  have hf : Function.Periodic f.curry (2*π) := by
    intro a
    ext1 p
    exact hp _ (le_max_left _ _) _ (le_max_left _ _)
      _ ⟨le_min pi_pos.le (le_max_left _ _),min_le_left _ _⟩ a
  have hg : Continuous hf.lift := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).continuous_iff.mpr
    exact f.curry.continuous
  let g : C(Azimuth,C(ℝ × ℝ × ℝ,ℂ)) := ⟨hf.lift,hg⟩
  let u : C((ℝ × ℝ × ℝ) × Azimuth,ℂ) :=
    ⟨fun x => g x.2 x.1,by fun_prop⟩
  refine ⟨fun t r θ => u.curry (t,r,θ),u.curry.continuous,?_⟩
  intro t ht r hr θ hθ
  funext a
  change A ((clamp M (t,r,θ)).1,(clamp M (t,r,θ)).2.1,(clamp M (t,r,θ)).2.2,a) = _
  rw [clamp_id ht hr hθ]
  rfl

variable {F : Field} {U V : Energy.Scalar}

theorem Classical.axial (h : Classical M F U V) :
    ∃ G H : Field, Joint G ∧ Joint H ∧
      ∀ t, 0 ≤ t → ∀ r, M ≤ r → ∀ θ ∈ Icc 0 π,
        AzDerivative (F t r θ) (G t r θ) ∧ AzDerivative (G t r θ) (H t r θ) := by
  let f := fun x => combine (U.u x) (V.u x)
  let g := fun x => combine (U.p x) (V.p x)
  let k := fun x => combine (U.pp x) (V.pp x)
  have cf : Continuous f := by unfold f combine; fun_prop
  have cg : Continuous g := by unfold g combine; fun_prop
  have ck : Continuous k := by unfold k combine; fun_prop
  have df (t) (ht : 0 ≤ t) (r) (hr : M ≤ r) (θ) (hθ : θ ∈ Icc 0 π) (a) :
      HasDerivAt (onOrbit f t r θ) (g (t,r,θ,a)) a :=
    orbit_closure cf cg (fun y hy z hz b => combine_deriv
      (h.left t ht y hy z hz b).ua (h.right t ht y hy z hz b).ua) hr hθ a
  have dg (t) (ht : 0 ≤ t) (r) (hr : M ≤ r) (θ) (hθ : θ ∈ Icc 0 π) (a) :
      HasDerivAt (onOrbit g t r θ) (k (t,r,θ,a)) a :=
    orbit_closure cg ck (fun y hy z hz b => combine_deriv
      (h.left t ht y hy z hz b).pa (h.right t ht y hy z hz b).pa) hr hθ a
  have hf (t) (ht : 0 ≤ t) (r) (hr : M ≤ r) (θ) (hθ : θ ∈ Icc 0 π) :
      periodicLift (F t r θ) = onOrbit f t r θ := funext (h.values t ht r hr θ hθ)
  have pf (t) (ht : 0 ≤ t) (r) (hr : M ≤ r) (θ) (hθ : θ ∈ Icc 0 π) :
      Function.Periodic (onOrbit f t r θ) (2*π) := by
    rw [← hf t ht r hr θ hθ]
    intro a
    simp only [periodicLift,AddCircle.coe_add_period]
  have pg (t) (ht : 0 ≤ t) (r) (hr : M ≤ r) (θ) (hθ : θ ∈ Icc 0 π) :
      Function.Periodic (onOrbit g t r θ) (2*π) :=
    periodic_slope (pf t ht r hr θ hθ) (df t ht r hr θ hθ)
  obtain ⟨G,hG,eg⟩ := descend_orbits cg pg
  obtain ⟨H,hH,eh⟩ := descend_orbits ck (M := M) (fun t ht r hr θ hθ =>
    periodic_slope (pg t ht r hr θ hθ) (dg t ht r hr θ hθ))
  refine ⟨G,H,hG,hH,?_⟩
  intro t ht r hr θ hθ
  simp only [AzDerivative,hf t ht r hr θ hθ,eg t ht r hr θ hθ,eh t ht r hr θ hθ]
  exact ⟨df t ht r hr θ hθ,dg t ht r hr θ hθ⟩

end Chart
end
end ExtremalKerr

