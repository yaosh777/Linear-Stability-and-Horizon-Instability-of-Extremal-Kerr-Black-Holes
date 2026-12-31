import ExtremalKerr.EndpointDecay

/-! The two outgoing logarithmic states have vanishing current on the common ray. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter Endpoint
open scoped Topology BoundedContinuousFunction

theorem outgoing_limit {s θ : ℝ} {k b c lam : ℂ} {F : ℂ → State}
    {f : Amplitude (cutoff k b c lam)}
    (hs : s^2 = 1) (hk : k ≠ 0) (hb : 0 ≤ b.im)
    (hL : 0 < k.arg+s*θ) (hH : k.arg+s*θ < Real.pi)
    (hf : AmplitudeBound k b c lam f)
    (hF : EqOn F (endpointState s (outgoingField k b f) (outgoingMomentum k b f))
      (strip s k (cutoff k b c lam))) :
    Tendsto (fun t : ℝ => F (line θ (s*t))) atTop (𝓝 0) := by
  let h := (Radial.phase (k.arg+s*θ)).im
  have hh : 0 < h := Radial.phase_pos hL hH
  let X := fun t : ℝ => ‖k‖*Real.exp t
  have hX : Tendsto X atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (norm_pos_iff.mpr hk)
  let C := (3+2*‖b‖+cost b (c*(-I*k)) lam) * ‖phaseConstant k b‖ * Real.exp (Real.pi*|b.re|)
  have hd : Tendsto (fun t : ℝ => C*(X t*Real.exp (-h*X t))) atTop (𝓝 0) := by
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 h hh).comp hX
    have hu := he.const_mul C
    simpa only [Function.comp_apply,Real.rpow_one,mul_zero] using hu
  apply squeeze_zero_norm' _ hd
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_gt_atTop (Real.log (cutoff k b c lam/‖k‖))]
    with t ht ht'
  have hY := tail_member hs hL hH ht'
  have hw := strip_maps hk (cutoff_pos _ _ _ _) hY
  have he := endpoint_state_size hs ht hb hf hw
  obtain ⟨hn,hr⟩ := tail_coords (k := k) (θ := θ) (t := t) hs
  rw [hF hY]
  apply he.trans_eq
  change C*(‖toRay k (endpointPosition s (line θ (s*t)))‖ *
    Real.exp (-(toRay k (endpointPosition s (line θ (s*t)))).re)) =
      C*(X t*Real.exp (-h*X t))
  rw [hn,hr]
  dsimp only [X,h]
  ring_nf

theorem outgoing_nonzero {s θ : ℝ} {k b c lam : ℂ} {F : ℂ → State}
    {f : Amplitude (cutoff k b c lam)}
    (hs : s^2 = 1) (hk : k ≠ 0)
    (hL : 0 < k.arg+s*θ) (hH : k.arg+s*θ < Real.pi)
    (hf : AmplitudeBound k b c lam f)
    (hF : EqOn F (endpointState s (outgoingField k b f) (outgoingMomentum k b f))
      (strip s k (cutoff k b c lam))) :
    ∀ᶠ t : ℝ in atTop, (F (line θ (s*t))).1 ≠ 0 := by
  have hX : Tendsto (fun t => ‖k‖*Real.exp t) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (norm_pos_iff.mpr hk)
  filter_upwards [eventually_gt_atTop (Real.log (cutoff k b c lam/‖k‖)),
    hX.eventually (eventually_gt_atTop (4*cost b (c*(-I*k)) lam))] with t ht hK
  have hY := tail_member hs hL hH ht
  have hw := strip_maps hk (cutoff_pos _ _ _ _) hY
  let w : region (cutoff k b c lam) := ⟨_,openRegion_subset _ hw⟩
  have hn := (tail_coords (k := k) (θ := θ) (t := t) hs).1
  have hz : 4*cost b (c*(-I*k)) lam < ‖w.val‖ := by
    change 4*cost b (c*(-I*k)) lam < ‖toRay k (endpointPosition s (line θ (s*t)))‖
    rwa [hn]
  have hf0 : f w ≠ 0 := by
    intro he
    have h := hf.leading w
    simp only [he,zero_sub,norm_neg,norm_one] at h
    have hp : 0 < ‖w.val‖ := (cutoff_pos _ _ _ _).trans_le w.property.2
    have hh : 4*cost b (c*(-I*k)) lam/‖w.val‖ < 1 := (div_lt_one hp).mpr hz
    exact (h.trans_lt hh).false
  rw [hF hY]
  change halfWeight s (line θ (s*t)) *
    (phaseConstant k b * (Endpoint.phase I b w.val * extended f w.val)) ≠ 0
  rw [extended_apply]
  exact mul_ne_zero (exp_ne_zero _)
    (mul_ne_zero (inv_ne_zero (exp_ne_zero _)) (mul_ne_zero (phase_ne _ _ _) hf0))

end
end ExtremalKerr.Radial.Entire
