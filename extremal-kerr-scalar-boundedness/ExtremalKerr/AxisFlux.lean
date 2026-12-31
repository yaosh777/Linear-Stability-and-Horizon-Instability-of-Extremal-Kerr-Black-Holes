import ExtremalKerr.AxisTrace

/-! Real-frequency current obtained from the normalized endpoint traces. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter Endpoint
open scoped ComplexConjugate Topology

theorem real_phase_norm (k b : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Endpoint.phase k b (r:ℂ)‖ = 1 := by
  unfold Endpoint.phase
  rw [← ofReal_log hr.le,norm_exp]
  simp only [add_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
    sub_zero,add_zero,Real.exp_zero]

theorem axis_factor_norm {s k b y : ℝ} (hk : k ≠ 0) :
    ‖endFactor s k b (y:ℂ)‖ = Real.exp (-s*y/2) := by
  unfold endFactor
  rw [endpoint_real,phase_scaling (ofReal_ne_zero.mpr hk) (Real.exp_pos _),
    ← mul_assoc (phaseConstant _ _) _ _,phaseConstant_cancel,one_mul,norm_mul,
    real_phase_norm k b (Real.exp_pos _),mul_one,halfWeight,norm_exp]
  rw [← ofReal_neg,← ofReal_mul,← ofReal_ofNat (n := 2),← ofReal_div,ofReal_re]

theorem axis_phase_current {s k b y : ℝ} (hk : k ≠ 0) :
    current 1 (endFactor s k b (y:ℂ)) (phaseMomentum s k b (y:ℂ)) = s*k := by
  let A := endFactor s k b (y:ℂ)
  have he : conj A * phaseMomentum s k b (y:ℂ) =
      s * (-toRay k (endpointPosition s (y:ℂ))) * (normSq A:ℂ) := by
    rw [phaseMomentum,normSq_eq_conj_mul_self]
    ring
  have hn : normSq A = Real.exp (-s*y) := by
    rw [normSq_eq_norm_sq,axis_factor_norm hk,pow_two,← Real.exp_add]
    congr 1
    ring
  unfold current
  rw [one_mul,he,hn,axis_coordinate]
  simp only [neg_mul,neg_neg]
  simp only [mul_im,mul_re,I_im,I_re,ofReal_re,ofReal_im,zero_mul,mul_zero,add_zero,sub_zero,one_mul]
  have he' : Real.exp (s*y)*Real.exp (-(s*y)) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  linear_combination (s*k)*he'

theorem axis_current_error {s k b y : ℝ} {c lam : ℂ} {q : ℂ → ℂ}
    (hs : s^2 = 1) (hk : k ≠ 0) (F : LogEnd s q k b c lam)
    (hy : Real.log (cutoff k b c lam/‖(k:ℂ)‖) < s*y) :
    |current 1 (onAxis F.state y).1 (onAxis F.state y).2 - s*k| ≤
      (14*cost b (c*(-I*k)) lam+4*‖(b:ℂ)‖+2)*Real.exp (-s*y) := by
  let A := endFactor s k b (y:ℂ)
  let D := phaseMomentum s k b (y:ℂ)
  let a := (onAxis F.state y).1
  let d := (onAxis F.state y).2
  let Z := ‖toRay k (endpointPosition s (y:ℂ))‖
  let K := cost b (c*(-I*k)) lam
  have hZ : Z ≠ 0 := by
    unfold Z
    exact norm_ne_zero_iff.mpr (slitPlane_ne_zero (axis_good hk))
  have hD : ‖D‖ = Z*‖A‖ := by
    unfold D phaseMomentum
    rw [norm_mul,norm_mul,real_sign_norm hs,norm_neg,one_mul]
  obtain ⟨h₁,h₂,h₃⟩ := axis_state_errors hs hk F hy
  change ‖a‖ ≤ 2*‖A‖ at h₁
  change ‖a-A‖ ≤ ‖A‖*(4*K/Z) at h₂
  change ‖d-D‖ ≤ ‖A‖*(5*K+2*‖(b:ℂ)‖+1) at h₃
  have hc : conj a*d - conj A*D = conj a*(d-D) + conj (a-A)*D := by
    rw [map_sub]
    ring
  change |current 1 a d - s*k| ≤ _
  rw [← axis_phase_current (s := s) (b := b) (y := y) hk]
  change |current 1 a d - current 1 A D| ≤ _
  unfold current
  simp only [one_mul,← sub_im]
  apply (abs_im_le_norm _).trans
  rw [hc]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_conj,norm_conj,hD]
  apply (add_le_add (mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right h₂
    (by positivity))).trans_eq
  have he : ‖A‖^2 = Real.exp (-s*y) := by
    rw [axis_factor_norm hk,pow_two,← Real.exp_add]
    congr 1
    ring
  change _ = (14*K+4*‖(b:ℂ)‖+2)*Real.exp (-s*y)
  rw [← he]
  field_simp
  ring

theorem axis_current_limit {s k b : ℝ} {c lam : ℂ} {q : ℂ → ℂ}
    (hs : s^2 = 1) (hk : k ≠ 0) (F : LogEnd s q k b c lam) :
    Tendsto (fun t : ℝ => current 1 (onAxis F.state (s*t)).1 (onAxis F.state (s*t)).2)
      atTop (𝓝 (s*k)) := by
  let C := 14*cost b (c*(-I*k)) lam+4*‖(b:ℂ)‖+2
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h
  filter_upwards [eventually_gt_atTop (Real.log (cutoff k b c lam/‖(k:ℂ)‖))] with t ht
  have he : s*(s*t)=t := by rw [← mul_assoc,← sq,hs,one_mul]
  rw [Real.dist_eq]
  have hh := axis_current_error hs hk F (y := s*t) (by rwa [he])
  rw [show -s*(s*t) = -t by rw [neg_mul,he]] at hh
  exact hh

set_option maxHeartbeats 750000 in
/-- At the same nonzero real endpoint frequency and Coulomb parameter,
the leading columns are identical for different separation constants.
The mixed Wronskian therefore tends to zero at the outgoing end. -/
theorem axis_mixed_wronskian_limit {s k b : ℝ} {c₀ c₁ lam₀ lam₁ : ℂ}
    {q₀ q₁ : ℂ → ℂ} (hs : s^2 = 1) (hk : k ≠ 0)
    (F₀ : LogEnd s q₀ k b c₀ lam₀) (F₁ : LogEnd s q₁ k b c₁ lam₁) :
    Tendsto (fun t : ℝ =>
      wr (onAxis F₀.state (s*t)).1 (onAxis F₀.state (s*t)).2
        (onAxis F₁.state (s*t)).1 (onAxis F₁.state (s*t)).2) atTop (𝓝 0) := by
  let K₀ := cost b (c₀*(-I*k)) lam₀
  let K₁ := cost b (c₁*(-I*k)) lam₁
  let E₀ := 5*K₀+2*‖(b:ℂ)‖+1
  let E₁ := 5*K₁+2*‖(b:ℂ)‖+1
  let C := 2*(E₀+E₁)+4*(K₀+K₁)
  have hK₀ : 0 ≤ K₀ := cost_nonneg _ _ _
  have hK₁ : 0 ≤ K₁ := cost_nonneg _ _ _
  have hLim : Tendsto (fun t : ℝ => C*Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hLim
  filter_upwards [eventually_gt_atTop (Real.log (cutoff k b c₀ lam₀/‖(k:ℂ)‖)),
    eventually_gt_atTop (Real.log (cutoff k b c₁ lam₁/‖(k:ℂ)‖))] with t ht₀ ht₁
  have hst : s*(s*t) = t := by rw [← mul_assoc,← sq,hs,one_mul]
  let A := endFactor s k b ((s*t:ℝ):ℂ)
  let D := phaseMomentum s k b ((s*t:ℝ):ℂ)
  let Z := ‖toRay k (endpointPosition s ((s*t:ℝ):ℂ))‖
  let a₀ := (onAxis F₀.state (s*t)).1
  let d₀ := (onAxis F₀.state (s*t)).2
  let a₁ := (onAxis F₁.state (s*t)).1
  let d₁ := (onAxis F₁.state (s*t)).2
  have hZ : Z ≠ 0 := norm_ne_zero_iff.mpr (slitPlane_ne_zero (axis_good hk))
  have hD : ‖D‖ = Z*‖A‖ := by
    unfold D phaseMomentum
    rw [norm_mul,norm_mul,real_sign_norm hs,norm_neg,one_mul]
  have hA : ‖A‖^2 = Real.exp (-t) := by
    rw [show ‖A‖ = Real.exp (-s*(s*t)/2) from axis_factor_norm hk,neg_mul,hst,
      pow_two,← Real.exp_add]
    congr 1
    ring
  have h₀ : ‖a₀‖ ≤ 2*‖A‖ ∧ ‖a₀-A‖ ≤ ‖A‖*(4*K₀/Z) ∧ ‖d₀-D‖ ≤ ‖A‖*E₀ :=
    axis_state_errors hs hk F₀ (by rwa [hst])
  have h₁ : ‖a₁‖ ≤ 2*‖A‖ ∧ ‖a₁-A‖ ≤ ‖A‖*(4*K₁/Z) ∧ ‖d₁-D‖ ≤ ‖A‖*E₁ :=
    axis_state_errors hs hk F₁ (by rwa [hst])
  rw [dist_zero_right]
  change ‖wr a₀ d₀ a₁ d₁‖ ≤ C*Real.exp (-t)
  rw [show wr a₀ d₀ a₁ d₁ = a₀*(d₁-D)-(d₀-D)*a₁+((a₀-A)-(a₁-A))*D by unfold wr; ring]
  calc
    _ ≤ ‖a₀‖*‖d₁-D‖+‖d₀-D‖*‖a₁‖+(‖a₀-A‖+‖a₁-A‖)*‖D‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_mul ((a₀-A)-(a₁-A)) D]
      exact add_le_add (by simpa only [norm_mul] using norm_sub_le (a₀*(d₁-D)) ((d₀-D)*a₁))
        (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
    _ ≤ (2*‖A‖)*(‖A‖*E₁)+(‖A‖*E₀)*(2*‖A‖)+
        (‖A‖*(4*K₀/Z)+‖A‖*(4*K₁/Z))*(Z*‖A‖) :=
      add_le_add (add_le_add
        (mul_le_mul h₀.1 h₁.2.2 (norm_nonneg _) (by positivity))
        (mul_le_mul h₀.2.2 h₁.1 (norm_nonneg _) (by unfold E₀; positivity)))
        (by rw [← hD]; exact mul_le_mul_of_nonneg_right (add_le_add h₀.2.1 h₁.2.1) (norm_nonneg _))
    _ = _ := by
      rw [← hA]
      dsimp only [C]
      field_simp [hZ] <;> ring

end
end ExtremalKerr.Radial.Entire
