import ExtremalKerr.OutgoingLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Size of the outgoing solution at a complex radial end. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter Endpoint
open scoped Topology BoundedContinuousFunction

theorem cost_nonneg (b c lam : ℂ) : 0 ≤ cost b c lam := by
  unfold cost ratioBound residualBound
  positivity

theorem phaseEstimate (b w : ℂ) (hb : 0 ≤ b.im) (hw : 1 ≤ ‖w‖) :
    ‖Endpoint.phase I b w‖ ≤ Real.exp (Real.pi*|b.re|)*Real.exp (-w.re) := by
  have hlog := mul_nonneg hb (Real.log_nonneg hw)
  have hArg : -(b.re*w.arg) ≤ |b.re| * Real.pi := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)
  rw [Endpoint.phase,I_mul_I,neg_one_mul,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  simp only [add_re,neg_re,mul_re,mul_im,I_re,I_im,log_re,log_im]
  linarith

theorem slopeEstimate (b w : ℂ) (hw : 1 ≤ ‖w‖) :
    ‖slope I b w‖ ≤ 1+‖b‖ := by
  rw [Endpoint.slope,norm_mul,norm_I,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_I,norm_div]
  exact add_le_add le_rfl (div_le_self (norm_nonneg b) hw)

theorem field_size {k b c lam x : ℂ} {f : Amplitude (cutoff k b c lam)}
    (hf : AmplitudeBound k b c lam f) (hb : 0 ≤ b.im)
    (hx : toRay k x ∈ openRegion (cutoff k b c lam)) :
    ‖outgoingField k b f x‖ ≤ 2 * (‖phaseConstant k b‖ *
      (Real.exp (Real.pi*|b.re|)*Real.exp (-(toRay k x).re))) := by
  let w : region (cutoff k b c lam) := ⟨_,openRegion_subset _ hx⟩
  have hw : 1 ≤ ‖w.val‖ := (le_max_left _ _).trans w.property.2
  have hn : ‖extended f w.val‖ ≤ 2 := by rw [extended_apply]; exact (f.norm_coe_le_norm w).trans hf.bounded
  change ‖phaseConstant k b * (Endpoint.phase I b w.val * extended f w.val)‖ ≤ _
  rw [norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (phaseEstimate _ _ hb hw) hn (norm_nonneg _) (by positivity))
    (norm_nonneg _)).trans_eq (by simp only [w]; ring)

theorem momentum_size {k b c lam x : ℂ} {f : Amplitude (cutoff k b c lam)}
    (hf : AmplitudeBound k b c lam f) (hb : 0 ≤ b.im)
    (hx : toRay k x ∈ openRegion (cutoff k b c lam)) :
    ‖x*outgoingMomentum k b f x‖ ≤ (2*(1+‖b‖)+cost b (c*(-I*k)) lam) *
      ‖toRay k x‖ * (‖phaseConstant k b‖ *
        (Real.exp (Real.pi*|b.re|)*Real.exp (-(toRay k x).re))) := by
  let w : region (cutoff k b c lam) := ⟨_,openRegion_subset _ hx⟩
  have hw : 1 ≤ ‖w.val‖ := (le_max_left _ _).trans w.property.2
  have hn : ‖extended f w.val‖ ≤ 2 := by rw [extended_apply]; exact (f.norm_coe_le_norm w).trans hf.bounded
  let K := cost b (c*(-I*k)) lam
  have hK : 0 ≤ K := cost_nonneg _ _ _
  have hd : ‖deriv (extended f) w.val‖ ≤ K :=
    (hf.derivative w hx).trans (div_le_self hK (one_le_pow₀ hw))
  have hbnd : ‖slope I b w.val*extended f w.val + deriv (extended f) w.val‖ ≤
      2*(1+‖b‖)+K := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,mul_comm (2:ℝ)]
    exact add_le_add (mul_le_mul (slopeEstimate _ _ hw) hn (norm_nonneg _) (by positivity)) hd
  have hEq : x*outgoingMomentum k b f x =
      w.val*phaseConstant k b*(Endpoint.phase I b w.val*
        (slope I b w.val*extended f w.val+deriv (extended f) w.val)) := by
    unfold outgoingMomentum w toRay
    ring
  rw [hEq,norm_mul,norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (phaseEstimate _ _ hb hw) hbnd (norm_nonneg _) (by positivity))
    (by positivity)).trans_eq
  simp only [w,K]
  ring

def line (θ y : ℝ) : ℂ := y + (θ:ℂ)*I

theorem line_re (θ y : ℝ) : (line θ y).re = y := by simp [line]
theorem line_im (θ y : ℝ) : (line θ y).im = θ := by simp [line]
theorem line_deriv (θ y : ℝ) : HasDerivAt (line θ) (1:ℂ) y :=
  Complex.ofRealCLM.hasDerivAt.add_const ((θ:ℂ)*I)

theorem tail_coords {s θ t : ℝ} {k : ℂ} (hs : s^2 = 1) :
    ‖toRay k (endpointPosition s (line θ (s*t)))‖ = ‖k‖*Real.exp t ∧
    (toRay k (endpointPosition s (line θ (s*t)))).re =
      ‖k‖*Real.exp t*(Radial.phase (k.arg+s*θ)).im := by
  have he : (((s:ℂ)*line θ (s*t))).re = t := by
    rw [mul_re,ofReal_im,ofReal_re,line_re,zero_mul,sub_zero,← mul_assoc,← sq,hs,one_mul]
  have ha : (((s:ℂ)*line θ (s*t))).im = s*θ := by simp [mul_im,line_im]
  constructor
  · rw [toRay_norm,endpointPosition,Complex.norm_exp,he]
  · rw [toRay_re,endpointPosition,exp_rotates,he,ha]
    simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]

theorem tail_member {s θ t R : ℝ} {k : ℂ} (hs : s^2 = 1) (hL : 0 < k.arg+s*θ)
    (hH : k.arg+s*θ < Real.pi) (ht : Real.log (R/‖k‖) < t) :
    line θ (s*t) ∈ strip s k R := by
  have ht' : s*(s*t) = t := by rw [← mul_assoc,← sq,hs,one_mul]
  change Real.log (R/‖k‖) < s*(line θ (s*t)).re ∧
    -k.arg < s*(line θ (s*t)).im ∧ s*(line θ (s*t)).im < Real.pi-k.arg
  rw [line_re,line_im,ht']
  exact ⟨ht,by linarith,by linarith⟩

theorem half_weight_bound {s θ t : ℝ} (hs : s^2 = 1) (ht : 0 ≤ t) :
    ‖halfWeight s (line θ (s*t))‖ ≤ 1 := by
  rw [halfWeight,Complex.norm_exp,Real.exp_le_one_iff]
  have hRe : ((s:ℂ)*line θ (s*t)).re = t := by
    rw [mul_re,ofReal_im,ofReal_re,line_re,zero_mul,sub_zero,← mul_assoc,← sq,hs,one_mul]
  rw [neg_mul,div_eq_mul_inv,← ofReal_ofNat (n := 2),← ofReal_inv,mul_re,ofReal_re,
    ofReal_im,mul_zero,sub_zero,neg_re,hRe]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)

theorem endpoint_state_size {s θ t : ℝ} {k b c lam : ℂ}
    {f : Amplitude (cutoff k b c lam)}
    (hs : s^2 = 1) (ht : 0 ≤ t) (hb : 0 ≤ b.im)
    (hf : AmplitudeBound k b c lam f)
    (hx : toRay k (endpointPosition s (line θ (s*t))) ∈ openRegion (cutoff k b c lam)) :
    let w := toRay k (endpointPosition s (line θ (s*t)))
    ‖endpointState s (outgoingField k b f) (outgoingMomentum k b f) (line θ (s*t))‖ ≤
      (3+2*‖b‖+cost b (c*(-I*k)) lam) * ‖phaseConstant k b‖ *
        Real.exp (Real.pi*|b.re|) * (‖w‖*Real.exp (-w.re)) := by
  let Y := line θ (s*t)
  let x := endpointPosition s Y
  let w := toRay k x
  let P := ‖phaseConstant k b‖ * (Real.exp (Real.pi*|b.re|)*Real.exp (-w.re))
  let K := cost b (c*(-I*k)) lam
  have hp : 0 ≤ P := by unfold P; positivity
  have hk : 0 ≤ K := cost_nonneg _ _ _
  have hx' := hx
  have hw : 1 ≤ ‖w‖ := (le_max_left _ _).trans hx'.2.le
  have hh := half_weight_bound (θ := θ) hs ht
  have ha := field_size hf hb hx
  have hm := momentum_size hf hb hx
  have hs' : ‖(s:ℂ)‖ = 1 := by
    rw [norm_real,Real.norm_eq_abs]
    exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mpr
      (sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (by norm_num)))
  change max ‖halfWeight s Y*outgoingField k b f x‖
    ‖(s:ℂ)*halfWeight s Y*(x*outgoingMomentum k b f x - outgoingField k b f x/2)‖ ≤ _
  rw [norm_mul,norm_mul,norm_mul,hs',one_mul]
  have htarget : (3+2*‖b‖+K) * ‖phaseConstant k b‖ *
      Real.exp (Real.pi*|b.re|) * (‖w‖*Real.exp (-w.re)) = (3+2*‖b‖+K)*‖w‖*P := by
    unfold P
    ring
  change max (_ * _) (_ * _) ≤ (3+2*‖b‖+K) * ‖phaseConstant k b‖ *
    Real.exp (Real.pi*|b.re|) * (‖w‖*Real.exp (-w.re))
  rw [htarget]
  apply max_le
  · apply (mul_le_of_le_one_left (norm_nonneg _) hh).trans
    apply ha.trans
    have h₁ : 2 ≤ (3+2*‖b‖+K)*‖w‖ := by
      exact (by linarith [norm_nonneg b] : 2 ≤ 3+2*‖b‖+K).trans
        (le_mul_of_one_le_right (by positivity) hw)
    exact mul_le_mul_of_nonneg_right h₁ hp
  · apply (mul_le_of_le_one_left (norm_nonneg _) hh).trans
    apply (norm_sub_le _ _).trans
    rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    apply (add_le_add hm (div_le_div_of_nonneg_right ha (by norm_num))).trans
    have h₁ : P ≤ ‖w‖*P := le_mul_of_one_le_left hp hw
    linarith

end
end ExtremalKerr.Radial.Entire
