import ExtremalKerr.EndpointRayEquation

/-! # Quantitative normalization and the differential equation on an outward ray -/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set MeasureTheory Filter
open scoped BoundedContinuousFunction Topology

variable {s : ℝ} {b c lam : ℂ}

theorem primitive_integral {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => (d+t)^(-2:ℝ)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), (d+t)^(-2:ℝ)) = 1/d := by
  have h := measurePreserving_add_right (volume : Measure ℝ) d
  have he := (MeasurableEquiv.addRight d).measurableEmbedding
  have hpre : (fun t : ℝ => t+d) ⁻¹' Ioi d = Ioi 0 := by ext t; simp
  have hi := h.integrableOn_comp_preimage he (s := Ioi d) (f := fun t => t^(-2:ℝ))
  have hI := h.setIntegral_preimage_emb he (fun t => t^(-2:ℝ)) (Ioi d)
  rw [hpre] at hi hI
  constructor
  · simpa only [Function.comp_def,add_comm d] using
      hi.mpr (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hd)
  · rw [integral_Ioi_rpow_of_lt (by norm_num) hd] at hI
    norm_num [Real.rpow_neg_one,one_div] at hI ⊢
    simpa only [add_comm d] using hI

theorem amplitude_error (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    {f : Amplitude s} (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z)
    (z : region s) :
    ‖f z-1‖ ≤ 2*tailCost b c lam f / ‖z.val‖ := by
  have h0 : outward z 0 = z := by apply Subtype.ext; simp [outward,shift]
  have he := volterra_outward hs hb hf z (show 0 ≤ (0:ℝ) by rfl)
  rw [h0] at he
  have hz : 0 < ‖z.val‖ := (one_pos.trans_le hs).trans_le z.property.2
  obtain ⟨hi,hI⟩ := primitive_integral hz
  have hk := tailCost_nonneg b c lam f
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖tail b c lam f (outward z t)‖ ≤ (2*tailCost b c lam f)*(‖z.val‖+t)^(-2:ℝ) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    have hh := shift_sum z.property.1 ht'
    have hx : 0 < ‖(outward z t).val‖ := (one_pos.trans_le hs).trans_le (outward z t).property.2
    have hp := add_pos_of_pos_of_nonneg hz ht'
    have hu : ‖z.val‖ + t ≤ 2*‖(outward z t).val‖ := by
      simpa only [outward,max_eq_right ht'] using hh
    apply (tail_bound hs hb f (outward z t)).trans
    rw [show (-2:ℝ) = -(2:ℕ) by norm_num,Real.rpow_neg hp.le,Real.rpow_natCast,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := pow_le_pow_left₀ hp.le hu 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hk]
  rw [he,sub_sub_cancel_left,norm_neg]
  apply (norm_integral_le_of_norm_le (hi.const_mul _) hbound).trans_eq
  rw [integral_const_mul,hI,one_div,div_eq_mul_inv]

theorem normalized_ray (hb : -1 ≤ b.im) :
    ∃ f : Amplitude (radius b c lam), ∀ z : region (radius b c lam),
      ‖f z-1‖ ≤ 4 * (ratioBound b * residualBound I b c lam) / ‖z.val‖ ∧
      ‖tail b c lam f z‖ ≤ (ratioBound b * residualBound I b c lam) / ‖z.val‖^2 ∧
      ∀ t : ℝ, 0 < t →
        HasDerivAt (fun u => f (outward z u)) (tail b c lam f (outward z t)) t ∧
        HasDerivAt (fun u => tail b c lam f (outward z u))
          (-(2*slope I b (outward z t).val) * tail b c lam f (outward z t) -
            residual I b c lam (outward z t).val * f (outward z t)) t := by
  obtain ⟨f,hf,_⟩ := volterra_exists (c := c) (lam := lam) hb
  have hs : 1 ≤ radius b c lam := le_max_left _ _
  have hc : integralCost b c lam ≤ radius b c lam := le_max_right _ _
  have hn := amplitude_norm hs hb hc hf
  have hp : 0 ≤ ratioBound b * residualBound I b c lam := by unfold ratioBound residualBound; positivity
  refine ⟨f,fun z => ⟨?_,?_,fun t ht => ⟨amplitude_first hs hb hf z ht,amplitude_second hs hb f z ht⟩⟩⟩
  · apply (amplitude_error hs hb hf z).trans
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    unfold tailCost
    nlinarith [mul_le_mul_of_nonneg_left hn hp]
  · apply (tail_bound hs hb f z).trans
    have hz := (one_pos.trans_le hs).trans_le z.property.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold tailCost
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hp) (sq_nonneg ‖z.val‖)]

end
end ExtremalKerr.Radial.Endpoint
