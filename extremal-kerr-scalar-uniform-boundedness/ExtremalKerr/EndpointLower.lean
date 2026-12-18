import ExtremalKerr.EndpointDecay

/-! The lower bounds on the outgoing amplitude and logarithmic derivative. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Endpoint

def endFactor (s k b Y : ℂ) :=
  halfWeight s Y * (phaseConstant k b * Endpoint.phase I b (toRay k (endpointPosition s Y)))

theorem state_formula {s k b Y : ℂ} {R : ℝ} (f : Amplitude R)
    (hx : toRay k (endpointPosition s Y) ≠ 0) :
    let w := toRay k (endpointPosition s Y)
    let a := extended f w
    let p := deriv (extended f) w
    endpointState s (outgoingField k b f) (outgoingMomentum k b f) Y =
      (endFactor s k b Y * a, s*endFactor s k b Y*((-w+I*b-1/2)*a+w*p)) := by
  let x := endpointPosition s Y
  let w := toRay k x
  have h : w*slope I b w = -w+I*b := by
    unfold Endpoint.slope
    rw [mul_left_comm w I, mul_add]
    have he : w*(b/w) = b := by rw [mul_comm,div_mul_cancel₀ _ hx]
    rw [he,mul_add,mul_comm w I,← mul_assoc I I w,I_mul_I]
    ring
  have hw : w = x*(-I*k) := mul_comm _ _
  apply Prod.ext
  · change halfWeight s Y * (phaseConstant k b * (Endpoint.phase I b w * extended f w)) =
      halfWeight s Y * (phaseConstant k b * Endpoint.phase I b w) * extended f w
    ring
  · change s*halfWeight s Y*
        (x*(phaseConstant k b*(-I*k)*(Endpoint.phase I b w *
          (slope I b w * extended f w+deriv (extended f) w))) -
          (phaseConstant k b*(Endpoint.phase I b w*extended f w))/2) =
      s*endFactor s k b Y*((-w+I*b-1/2)*extended f w+w*deriv (extended f) w)
    have he : x * (phaseConstant k b * (-I*k) *
        (Endpoint.phase I b w * (slope I b w * extended f w + deriv (extended f) w))) =
        phaseConstant k b * Endpoint.phase I b w *
          ((w*slope I b w)*extended f w + w*deriv (extended f) w) := by
      rw [hw]
      ring
    rw [he,h]
    unfold endFactor
    change _ = s*(halfWeight s Y*(phaseConstant k b*Endpoint.phase I b w))*
      ((-w+I*b-1/2)*extended f w+w*deriv (extended f) w)
    ring

theorem amplitude_lower {k b c lam : ℂ} {f : Amplitude (cutoff k b c lam)}
    (hf : AmplitudeBound k b c lam f) {w : region (cutoff k b c lam)}
    (hw : 8*cost b (c*(-I*k)) lam ≤ ‖w.val‖) :
    (1/2:ℝ) ≤ ‖f w‖ := by
  have hp := (cutoff_pos k b c lam).trans_le w.property.2
  have he : 4*cost b (c*(-I*k)) lam/‖w.val‖ ≤ (1/2:ℝ) := by
    rw [div_le_iff₀ hp]
    linarith
  have h := norm_sub_norm_le (1:ℂ) (f w)
  rw [norm_one,norm_sub_rev] at h
  linarith [h.trans ((hf.leading w).trans he)]

theorem field_lower {s k b c lam Y : ℂ} {f : Amplitude (cutoff k b c lam)}
    (hf : AmplitudeBound k b c lam f)
    (hw : toRay k (endpointPosition s Y) ∈ region (cutoff k b c lam))
    (hbig : 8*cost b (c*(-I*k)) lam ≤ ‖toRay k (endpointPosition s Y)‖) :
    ‖endFactor s k b Y‖/2 ≤
      ‖(endpointState s (outgoingField k b f) (outgoingMomentum k b f) Y).1‖ := by
  let w : region (cutoff k b c lam) := ⟨_,hw⟩
  rw [state_formula f (region_ne (cutoff_pos _ _ _ _) w)]
  change _ ≤ ‖endFactor s k b Y * extended f w.val‖
  rw [norm_mul,extended_apply]
  exact (mul_le_mul_of_nonneg_left (amplitude_lower hf (w := w) hbig) (norm_nonneg _)).trans_eq'
    (by ring)

theorem logarithmic_derivative_lower {s k b c lam Y : ℂ} {f : Amplitude (cutoff k b c lam)}
    (hs : ‖s‖ = 1) (hf : AmplitudeBound k b c lam f)
    (hw : toRay k (endpointPosition s Y) ∈ openRegion (cutoff k b c lam))
    (ha : 8*cost b (c*(-I*k)) lam ≤ ‖toRay k (endpointPosition s Y)‖)
    (hbig : 2*(‖b‖+1/2+2*cost b (c*(-I*k)) lam) ≤ ‖toRay k (endpointPosition s Y)‖) :
    (‖toRay k (endpointPosition s Y)‖/2) *
      ‖(endpointState s (outgoingField k b f) (outgoingMomentum k b f) Y).1‖ ≤
    ‖(endpointState s (outgoingField k b f) (outgoingMomentum k b f) Y).2‖ := by
  let w : region (cutoff k b c lam) := ⟨_,openRegion_subset _ hw⟩
  let Z := ‖w.val‖
  let K := cost b (c*(-I*k)) lam
  let a := extended f w.val
  let p := deriv (extended f) w.val
  have hZ : 1 ≤ Z := (le_max_left _ _).trans w.property.2
  have hK : 0 ≤ K := cost_nonneg _ _ _
  have ha' : (1/2:ℝ) ≤ ‖a‖ := by
    rw [show a = f w from extended_apply f w]
    exact amplitude_lower hf ha
  have hp' : ‖w.val*p‖ ≤ K := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (hf.derivative w hw) (norm_nonneg _)).trans
    change Z*(K/Z^2) ≤ K
    rw [← mul_div_assoc,div_le_iff₀ (by unfold Z; positivity)]
    have hZZ : Z ≤ Z^2 := by
      rw [sq]
      exact le_mul_of_one_le_right (show 0 ≤ Z by linarith) hZ
    exact (mul_comm Z K).le.trans (mul_le_mul_of_nonneg_left hZZ hK)
  let R := (I*b-1/2)*a+w.val*p
  have hR : ‖R‖ ≤ (‖b‖+1/2+2*K)*‖a‖ := by
    have h₁ : ‖I*b-1/2‖ ≤ ‖b‖+1/2 := by
      apply (norm_sub_le _ _).trans_eq
      rw [norm_mul,norm_I,one_mul,norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have h₂ : K ≤ (2*K)*‖a‖ := by nlinarith [mul_le_mul_of_nonneg_left ha' hK]
    exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) (hp'.trans h₂)).trans_eq
      (by ring)
  change 2*(‖b‖+1/2+2*K) ≤ Z at hbig
  have hR' : ‖R‖ ≤ Z/2*‖a‖ := hR.trans
    (mul_le_mul_of_nonneg_right (by change _ ≤ Z/2; linarith) (norm_nonneg _))
  let T := (-w.val+I*b-1/2)*a+w.val*p
  have hT : Z/2*‖a‖ ≤ ‖T‖ := by
    have he : (-w.val)*a = T-R := by unfold T R; ring
    have h := norm_sub_le T R
    rw [← he,norm_mul,norm_neg] at h
    change Z*‖a‖ ≤ ‖T‖+‖R‖ at h
    linarith
  rw [state_formula f (region_ne (cutoff_pos _ _ _ _) w)]
  change Z/2*‖endFactor s k b Y*a‖ ≤ ‖s*endFactor s k b Y*T‖
  rw [norm_mul,norm_mul,norm_mul,hs,one_mul]
  rw [← mul_assoc, mul_comm (Z/2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hT (norm_nonneg _)

end
end ExtremalKerr.Radial.Entire
