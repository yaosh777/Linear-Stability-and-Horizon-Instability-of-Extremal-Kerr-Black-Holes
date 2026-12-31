import ExtremalKerr.EndpointSolution

/-! # Returning to the Kerr endpoint coordinate -/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set
open scoped BoundedContinuousFunction

def toRay (k z : ℂ) := (-I*k)*z

theorem toRay_re (k z : ℂ) : (toRay k z).re = (k*z).im := by
  rw [toRay,mul_assoc]
  simp [mul_re]

theorem toRay_norm (k z : ℂ) : ‖toRay k z‖ = ‖k‖ * ‖z‖ := by
  simp [toRay]

theorem phase_scaling {k b : ℂ} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    phase I b (toRay k r) = Complex.exp (I*b*log (-I*k)) * phase k b r := by
  have hμ : -I*k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk
  unfold phase toRay
  rw [Complex.log_mul_ofReal _ hr _ hμ,← Complex.exp_add,Complex.ofReal_log hr.le]
  congr 1
  rw [Complex.I_mul_I]
  ring

theorem scaled_equation {k b c lam z : ℂ} {A P : ℂ → ℂ}
    (hk : k ≠ 0) (hz : z ≠ 0)
    (hA : HasDerivAt A (P (toRay k z)) (toRay k z))
    (hP : HasDerivAt P (-potential I b (c*(-I*k)) lam (toRay k z) * A (toRay k z))
      (toRay k z)) (d : ℂ) :
    HasDerivAt (fun w => d*A (toRay k w)) (d*(-I*k)*P (toRay k z)) z ∧
    HasDerivAt (fun w => d*(-I*k)*P (toRay k w))
      (-potential k b c lam z*(d*A (toRay k z))) z := by
  have hs : HasDerivAt (toRay k) (-I*k) z := by
    have h := (hasDerivAt_id z).const_mul (-I*k)
    rw [mul_one] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  constructor
  · convert ((hA.comp z hs).const_mul d) using 1 <;> try rfl
    ring
  · convert ((hP.comp z hs).const_mul (d*(-I*k))) using 1 <;> try rfl
    rw [rotate_potential hk hz,toRay]
    ring

def phaseConstant (k b : ℂ) := (Complex.exp (I*b*log (-I*k)))⁻¹

theorem phaseConstant_cancel (k b : ℂ) :
    phaseConstant k b * Complex.exp (I*b*log (-I*k)) = 1 :=
  inv_mul_cancel₀ (Complex.exp_ne_zero _)

/-- At either end, the same construction provides a radial function
with the stated phase on the positive real axis and the equation
throughout its open sector. -/
theorem outgoing_end {k b c lam : ℂ} (hk : k ≠ 0) (hb : 0 ≤ b.im) :
    let S := radius b (c*(-I*k)) lam
    ∃ (A P : ℂ → ℂ) (f : Amplitude S),
      (∀ z, (toRay k z) ∈ openRegion S →
        HasDerivAt A (P z) z ∧ HasDerivAt P (-potential k b c lam z*A z) z) ∧
      (∀ r : ℝ, 0 < r → ∀ h : toRay k r ∈ region S,
        A r = phase k b r * f ⟨toRay k r,h⟩) ∧
      (∀ w : region S,
        ‖f w-1‖ ≤ 4*(ratioBound b*residualBound I b (c*(-I*k)) lam)/‖w.val‖) := by
  let S := radius b (c*(-I*k)) lam
  obtain ⟨f,_,herror,_,_,hsol⟩ := normalized_exists (c := c*(-I*k)) (lam := lam) (by linarith [hb])
  let A := normalizedField b f
  let P := fun w => phase I b w * (slope I b w*extended f w+deriv (extended f) w)
  let d := phaseConstant k b
  refine ⟨fun w => d*A (toRay k w),fun w => d*(-I*k)*P (toRay k w), f,?_,?_,herror⟩
  · intro z hz
    have hz' : z ≠ 0 := by
      intro he
      simp [he,toRay,openRegion] at hz
    obtain ⟨hA,hP⟩ := hsol ⟨toRay k z,openRegion_subset S hz⟩ hz
    exact scaled_equation hk hz' hA hP d
  · intro r hr hz
    change d * (phase I b (toRay k r) * extended f (toRay k r)) = _
    rw [phase_scaling hk hr,extended_apply f ⟨_,hz⟩,← mul_assoc,← mul_assoc,
      phaseConstant_cancel,one_mul]

end
end ExtremalKerr.Radial.Endpoint
