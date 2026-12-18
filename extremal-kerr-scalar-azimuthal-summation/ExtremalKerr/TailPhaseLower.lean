import ExtremalKerr.EndpointLower

/-! A uniform lower bound for the normalized phase on the long outgoing segment. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Endpoint

theorem weighted_log_bound {η h X u S P Q : ℝ}
    (hη : 0 ≤ η) (hh : 0 < h) (hh₁ : h ≤ 1) (hX : 0 < X) (hu : 0 < u)
    (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hX' : X ≤ S+1/h) (hηh : η ≤ P*h) (hηu : η ≤ Q*u) :
    η*(Real.log X-Real.log u) ≤ P*(S+1)+Q := by
  have hseg : h*X ≤ S+1 := by
    calc
      _ ≤ h*(S+1/h) := mul_le_mul_of_nonneg_left hX' hh.le
      _ = h*S+1 := by field_simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hh₁ hS]
  have hx : η*Real.log X ≤ P*(S+1) := by
    calc
      _ ≤ η*X := mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hX]) hη
      _ ≤ (P*h)*X := mul_le_mul_of_nonneg_right hηh hX.le
      _ = P*(h*X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hseg hP
  have hlogu : -Real.log u ≤ 1/u := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at h
    rw [one_div]
    linarith
  have hy : η*(-Real.log u) ≤ Q := by
    apply (mul_le_mul_of_nonneg_left hlogu hη).trans
    rw [← div_eq_mul_one_div,div_le_iff₀ hu]
    exact hηu
  linarith [show η*(Real.log X-Real.log u) = η*Real.log X+η*(-Real.log u) by ring]

theorem phase_normalized_norm (k b w : ℂ) :
    ‖phaseConstant k b * Endpoint.phase I b w‖ =
      Real.exp (-w.re - b.im*(Real.log ‖w‖ - Real.log ‖k‖) -
        b.re*(w.arg-(-I*k).arg)) := by
  have hnorm : ‖-I*k‖ = ‖k‖ := by simp
  rw [phaseConstant,norm_mul,norm_inv,Endpoint.phase,I_mul_I,neg_one_mul,
    Complex.norm_exp,Complex.norm_exp,← Real.exp_neg,← Real.exp_add]
  congr 1
  simp only [add_re,neg_re,mul_re,mul_im,I_re,I_im,log_re,log_im,hnorm]
  ring

theorem normalized_phase_lower {k b w : ℂ} {η M h S P Q B : ℝ}
    (hk : k ≠ 0) (hw : w ≠ 0) (hη : 0 ≤ η) (hM : 0 ≤ M) (hh : 0 < h) (hh' : h ≤ 1)
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hX : ‖w‖ ≤ S+1/h) (hW : w.re = h*‖w‖)
    (hηh : η ≤ P*h) (hηk : η ≤ Q*‖k‖) (hb : b.im = 2*M*η) (hB : |b.re| ≤ B) :
    Real.exp (-(S+1+2*M*(P*(S+1)+Q)+2*Real.pi*B)) ≤
      ‖phaseConstant k b * Endpoint.phase I b w‖ := by
  have hlog := weighted_log_bound hη hh hh' (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hk)
    hS hP hX hηh hηk
  have hseg : h*‖w‖ ≤ S+1 := by
    calc
      _ ≤ h*(S+1/h) := mul_le_mul_of_nonneg_left hX hh.le
      _ = h*S+1 := by field_simp
      _ ≤ S+1 := add_le_add (mul_le_of_le_one_left hS hh') le_rfl
  have harg : |w.arg-(-I*k).arg| ≤ 2*Real.pi := by
    exact (abs_sub _ _).trans (by linarith [abs_arg_le_pi w,abs_arg_le_pi (-I*k)])
  have hbarg : b.re*(w.arg-(-I*k).arg) ≤ 2*Real.pi*B := by
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm (2*Real.pi)]
    exact mul_le_mul hB harg (abs_nonneg _) (by linarith [abs_nonneg b.re])
  have hbLog : b.im*(Real.log ‖w‖-Real.log ‖k‖) ≤ 2*M*(P*(S+1)+Q) := by
    rw [hb,mul_assoc]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  rw [phase_normalized_norm,hW]
  exact Real.exp_le_exp.mpr (by linarith)

theorem half_weight_square (s k Y : ℂ) :
    ‖halfWeight s Y‖^2 * ‖toRay k (endpointPosition s Y)‖ = ‖k‖ := by
  rw [toRay_norm,endpointPosition,Complex.norm_exp,halfWeight,Complex.norm_exp]
  have he : (-s*Y/2).re = -(s*Y).re/2 := by
    rw [neg_mul, div_eq_mul_inv,← ofReal_ofNat (n := 2),← ofReal_inv,
      mul_re, ofReal_re, ofReal_im, mul_zero,sub_zero,neg_re]
    ring
  rw [he,pow_two,← Real.exp_add,show -(s*Y).re/2 + -(s*Y).re/2 = -(s*Y).re by ring]
  rw [← mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem tail_field_square {s k b c lam Y : ℂ} {η M h S P Q B : ℝ}
    {f : Amplitude (cutoff k b c lam)}
    (hf : AmplitudeBound k b c lam f) (hk : k ≠ 0)
    (hw : toRay k (endpointPosition s Y) ∈ openRegion (cutoff k b c lam))
    (hbig : 8*cost b (c*(-I*k)) lam ≤ ‖toRay k (endpointPosition s Y)‖)
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hh : 0 < h) (hh' : h ≤ 1)
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hX : ‖toRay k (endpointPosition s Y)‖ ≤ S+1/h)
    (hW : (toRay k (endpointPosition s Y)).re = h*‖toRay k (endpointPosition s Y)‖)
    (hηh : η ≤ P*h) (hηk : η ≤ Q*‖k‖) (hb : b.im = 2*M*η) (hB : |b.re| ≤ B) :
    let D := S+1+2*M*(P*(S+1)+Q)+2*Real.pi*B
    let Z := ‖toRay k (endpointPosition s Y)‖
    (Real.exp (-D)^2/4)*‖k‖/Z ≤
      ‖(endpointState s (outgoingField k b f) (outgoingMomentum k b f) Y).1‖^2 := by
  let w := toRay k (endpointPosition s Y)
  let D := S+1+2*M*(P*(S+1)+Q)+2*Real.pi*B
  let Z := ‖w‖
  let u := (endpointState s (outgoingField k b f) (outgoingMomentum k b f) Y).1
  have hw' : 0 < Z := (cutoff_pos _ _ _ _).trans hw.2
  have hp : Real.exp (-D) ≤ ‖phaseConstant k b*Endpoint.phase I b w‖ :=
    normalized_phase_lower hk (norm_pos_iff.mp hw') hη hM hh hh' hS hP hX hW hηh hηk hb hB
  have hl := field_lower hf (openRegion_subset _ hw) hbig
  have hlead : Real.exp (-D)*‖halfWeight s Y‖ / 2 ≤ ‖u‖ := by
    apply le_trans _ hl
    unfold endFactor
    rw [norm_mul,mul_comm (Real.exp (-D))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (by norm_num)
  have hsq := pow_le_pow_left₀ (show 0 ≤ Real.exp (-D)*‖halfWeight s Y‖/2 by positivity) hlead 2
  change (Real.exp (-D)^2/4)*‖k‖/Z ≤ ‖u‖^2
  apply le_trans _ hsq
  have hz : ‖halfWeight s Y‖^2 = ‖k‖/Z :=
    (eq_div_iff hw'.ne').mpr (half_weight_square s k Y)
  rw [div_pow,mul_pow,hz]
  apply le_of_eq
  ring

end
end ExtremalKerr.Radial.Entire
