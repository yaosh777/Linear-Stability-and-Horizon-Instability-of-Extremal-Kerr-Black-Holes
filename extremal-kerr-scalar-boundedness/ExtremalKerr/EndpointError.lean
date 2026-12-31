import ExtremalKerr.EndpointLower

/-! Bounds on the difference from the leading outgoing field and momentum. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Endpoint
open scoped BoundedContinuousFunction

def phaseMomentum (s k b Y : ℂ) :=
  s * (-toRay k (endpointPosition s Y)) * endFactor s k b Y

theorem state_errors {s k b c lam Y : ℂ} {f : Amplitude (cutoff k b c lam)}
    (hs : ‖s‖ = 1) (hf : AmplitudeBound k b c lam f)
    (hw : toRay k (endpointPosition s Y) ∈ openRegion (cutoff k b c lam)) :
    let u := endpointState s (outgoingField k b f) (outgoingMomentum k b f) Y
    let X := ‖toRay k (endpointPosition s Y)‖
    let K := cost b (c*(-I*k)) lam
    let A := endFactor s k b Y
    ‖u.1‖ ≤ 2*‖A‖ ∧ ‖u.1-A‖ ≤ ‖A‖*(4*K/X) ∧
      ‖u.2-phaseMomentum s k b Y‖ ≤ ‖A‖*(5*K+2*‖b‖+1) := by
  let w : region (cutoff k b c lam) := ⟨_,openRegion_subset _ hw⟩
  let X := ‖w.val‖
  let K := cost b (c*(-I*k)) lam
  let A := endFactor s k b Y
  let a := extended f w.val
  let p := deriv (extended f) w.val
  have hX : 1 ≤ X := (le_max_left _ _).trans w.property.2
  have hX' := one_pos.trans_le hX
  have hK : 0 ≤ K := cost_nonneg _ _ _
  have ha : ‖a‖ ≤ 2 := by
    rw [show a = f w from extended_apply f w]
    exact (f.norm_coe_le_norm _).trans hf.bounded
  have ha' : ‖a-1‖ ≤ 4*K/X := by
    rw [show a = f w from extended_apply f w]
    exact hf.leading w
  rw [state_formula f (region_ne (cutoff_pos _ _ _ _) w)]
  change ‖A*a‖ ≤ 2*‖A‖ ∧ ‖A*a-A‖ ≤ ‖A‖*(4*K/X) ∧
      ‖s*A*((-w.val+I*b-1/2)*a+w.val*p)-s*(-w.val)*A‖ ≤ ‖A‖*(5*K+2*‖b‖+1)
  refine ⟨?_,?_,?_⟩
  · rw [norm_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  · rw [show A*a-A = A*(a-1) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_left ha' (norm_nonneg _)
  · rw [show s*A*((-w.val+I*b-1/2)*a+w.val*p)-s*(-w.val)*A =
        s*A*((-w.val)*(a-1)+(I*b-1/2)*a+w.val*p) by ring,
      norm_mul,norm_mul,hs,one_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h₁ : ‖(-w.val)*(a-1)‖ ≤ 4*K := by
      rw [norm_mul,norm_neg]
      apply (mul_le_mul_of_nonneg_left ha' (norm_nonneg _)).trans_eq
      change X*(4*K/X) = _
      field_simp
    have h₂ : ‖(I*b-1/2)*a‖ ≤ (‖b‖+1/2)*2 := by
      rw [norm_mul]
      apply mul_le_mul _ ha (norm_nonneg _) (by positivity)
      apply (norm_sub_le _ _).trans_eq
      rw [norm_mul,norm_I,one_mul,norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num]
    have h₃ : ‖w.val*p‖ ≤ K := by
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (hf.derivative w hw) (norm_nonneg _)).trans
      change X*(K/X^2) ≤ K
      rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hX')]
      nlinarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hX'.le hX) hK]
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)).trans_eq (by ring)

theorem factor_continuousAt {s k b Y : ℂ}
    (hw : toRay k (endpointPosition s Y) ∈ slitPlane) :
    ContinuousAt (endFactor s k b) Y := by
  have hx : Continuous (fun Z => toRay k (endpointPosition s Z)) := by
    unfold toRay endpointPosition
    fun_prop
  have hlog : ContinuousAt (fun Z => Complex.log (toRay k (endpointPosition s Z))) Y :=
    ContinuousAt.comp (f := fun Z => toRay k (endpointPosition s Z)) (x := Y)
      (continuousAt_clog hw) hx.continuousAt
  have hh : Continuous (halfWeight s) := by unfold halfWeight; fun_prop
  have harg := (continuousAt_const (y := I*I)).mul (hx.continuousAt (x := Y)) |>.add
    ((continuousAt_const (y := I*b)).mul hlog)
  exact hh.continuousAt.mul (continuousAt_const.mul harg.cexp)

theorem phaseMomentum_continuousAt {s k b Y : ℂ}
    (hw : toRay k (endpointPosition s Y) ∈ slitPlane) :
    ContinuousAt (phaseMomentum s k b) Y := by
  have h := factor_continuousAt (b := b) hw
  have hw' : ContinuousAt (fun Z => toRay k (endpointPosition s Z)) Y := by
    unfold toRay endpointPosition
    fun_prop
  exact (continuousAt_const.mul hw'.neg).mul h

end
end ExtremalKerr.Radial.Entire
