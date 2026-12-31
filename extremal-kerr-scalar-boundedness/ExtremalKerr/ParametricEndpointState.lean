import ExtremalKerr.VolterraParameterHolomorphic
import ExtremalKerr.VolterraRestriction
import ExtremalKerr.OutgoingLog

/-! Holomorphic endpoint data on a common normalized ray and cutoff. -/

namespace ExtremalKerr.Radial.Endpoint.VolterraFamily
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction

section Parameters
variable {X : Type*} {S : Set X} {R : ℝ} (F : VolterraFamily S R)

def endpointAt (k z : X → ℂ) (p : X) : ℂ × ℂ :=
  let w := fun q => toRay (k q) (z q)
  let a := evaluate F.amplitude w p
  let d := ∫ t in Ioi (0:ℝ), F.tailAt F.amplitude w p t
  let A := phase I (F.b p) (w p)
  let C := phaseConstant (k p) (F.b p)
  (C*(A*a),C*(-I*k p)*(A*(slope I (F.b p) (w p)*a+d)))

end Parameters

section Holomorphic
variable {S U : Set ℂ} {R : ℝ} (F : VolterraFamily S R)

theorem endpoint_hol (hUS : U ⊆ S) (hU : IsOpen U)
    (hb : DifferentiableOn ℂ F.b U) (hc : DifferentiableOn ℂ F.c U)
    (hl : DifferentiableOn ℂ F.lam U) {k z : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k U) (hZ : DifferentiableOn ℂ z U)
    (hks : ∀ p ∈ U, -I*k p ∈ slitPlane)
    (hw : MapsTo (fun p => toRay (k p) (z p)) U (openRegion R)) :
    DifferentiableOn ℂ (F.endpointAt k z) U := by
  let w := fun p => toRay (k p) (z p)
  have hW : DifferentiableOn ℂ w U := ((differentiableOn_const _).mul hk).mul hZ
  have hws (p : ℂ) (hp : p ∈ U) : w p ∈ slitPlane := mem_slitPlane_iff.mpr
    (Or.inl (hw hp).1)
  have hA := F.amplitude_hol hUS hU hb hc hl hW hw
  have hD := F.amplitude_tail_hol hUS hU hb hc hl hW hw
  have hLog : DifferentiableOn ℂ (fun p => Complex.log (w p)) U :=
    fun p hp => (hW p hp).clog (hws p hp)
  have hPhase : DifferentiableOn ℂ (fun p => phase I (F.b p) (w p)) U := by
    unfold phase
    exact (((differentiableOn_const _).mul hW).add (((differentiableOn_const _).mul hb).mul hLog)).cexp
  have hSlope : DifferentiableOn ℂ (fun p => slope I (F.b p) (w p)) U := by
    unfold slope
    exact (differentiableOn_const _).mul ((differentiableOn_const _).add
      (hb.div hW (fun p hp => slitPlane_ne_zero (hws p hp))))
  have hLogK : DifferentiableOn ℂ (fun p => Complex.log (-I*k p)) U :=
    fun p hp => (((differentiableOn_const _).mul hk) p hp).clog (hks p hp)
  have hNorm : DifferentiableOn ℂ (fun p => phaseConstant (k p) (F.b p)) U := by
    unfold phaseConstant
    exact (((differentiableOn_const _).mul hb).mul hLogK).cexp.inv (fun p _ => exp_ne_zero _)
  exact (hNorm.mul (hPhase.mul hA)).prodMk
    ((hNorm.mul ((differentiableOn_const _).mul hk)).mul (hPhase.mul ((hSlope.mul hA).add hD)))

end Holomorphic

section Restriction
variable {X : Type*} {S : Set X} {R : ℝ} (F : VolterraFamily S R)

theorem amplitude_eq_restriction (p : S) {r : ℝ} (hr : 1 ≤ r) (hR : r ≤ R)
    {f : Amplitude r} (hf : ∀ w, f w = 1-solutionIntegral (F.b p) (F.c p) (F.lam p) f w) :
    F.amplitude p = restrictAmplitude hR f := by
  symm
  apply (F.step_contracting p).fixedPoint_unique
  ext1 w
  exact (restrict_fixed hr hR (F.damping p p.property) hf w).symm

/-- Evaluating the holomorphic endpoint family gives the normalized
field and momentum of the common-cutoff fixed point. -/
theorem endpointAt_eq_amplitude {k z : X → ℂ} {p : X} (hp : p ∈ S)
    (hw : toRay (k p) (z p) ∈ openRegion R) :
    F.endpointAt k z p =
      (Entire.outgoingField (k p) (F.b p) (F.amplitude ⟨p,hp⟩) (z p),
        Entire.outgoingMomentum (k p) (F.b p) (F.amplitude ⟨p,hp⟩) (z p)) := by
  let P : S := ⟨p,hp⟩
  let w := fun q => toRay (k q) (z q)
  let wS : region R := ⟨w p,openRegion_subset R hw⟩
  have hdf := hol_fixed F.cutoff (F.damping p hp) (F.cost p hp) (F.amplitude_fixed P)
  have hd := (complex_first F.cutoff (F.damping p hp) (F.amplitude_fixed P) hdf (z := wS) hw).deriv
  have hv : evaluate F.amplitude w p = extended (F.amplitude P) (w p) := by
    simp only [evaluate,dite_eq_left hp,P]
  have hi : (∫ t in Ioi (0:ℝ), F.tailAt F.amplitude w p t) = deriv (extended (F.amplitude P)) (w p) := by
    rw [show deriv (extended (F.amplitude P)) (w p) = tail (F.b p) (F.c p) (F.lam p) (F.amplitude P) wS from hd]
    unfold tail
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by rw [tailAt,dite_eq_left hp,dite_eq_left wS.property]
  change (phaseConstant (k p) (F.b p)*(phase I (F.b p) (w p)*evaluate F.amplitude w p),
    phaseConstant (k p) (F.b p)*(-I*k p)*(phase I (F.b p) (w p)*
      (slope I (F.b p) (w p)*evaluate F.amplitude w p+∫ t in Ioi (0:ℝ), F.tailAt F.amplitude w p t))) = _
  rw [hv,hi]
  rfl

theorem endpointAt_eq {k z c : X → ℂ} {p : X} (hp : p ∈ S)
    (hC : F.c p = c p*(-I*k p)) (hw : toRay (k p) (z p) ∈ openRegion R)
    {f : Amplitude (Entire.cutoff (k p) (F.b p) (c p) (F.lam p))}
    (hR : Entire.cutoff (k p) (F.b p) (c p) (F.lam p) ≤ R)
    (hf : ∀ w, f w = 1 - solutionIntegral (F.b p) (c p*(-I*k p)) (F.lam p) f w) :
    F.endpointAt k z p = (Entire.outgoingField (k p) (F.b p) f (z p),
      Entire.outgoingMomentum (k p) (F.b p) f (z p)) := by
  have he : F.amplitude ⟨p,hp⟩ = restrictAmplitude hR f :=
    F.amplitude_eq_restriction ⟨p,hp⟩ (le_max_left _ _) hR
      (by change ∀ w, f w = 1 - solutionIntegral (F.b p) (F.c p) (F.lam p) f w; rw [hC]; exact hf)
  have h := restrict_extended_eq (f := f) hR hw
  rw [F.endpointAt_eq_amplitude hp hw,he]
  simp only [Entire.outgoingField,Entire.outgoingMomentum,normalizedField,h.eq_of_nhds,h.deriv_eq]

end Restriction

end
end ExtremalKerr.Radial.Endpoint.VolterraFamily
