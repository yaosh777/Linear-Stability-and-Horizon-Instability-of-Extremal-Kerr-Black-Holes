import ExtremalKerr.BoundedRealGreen

/-! The squared far-zone envelopes of the actual normalized endpoint solutions. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Endpoint
open scoped Topology

theorem unit_far_axis_envelope {s k b : ℝ} {c lam : ℂ} {q : ℂ → ℂ}
    (hs : s^2 = 1) (hk : k ≠ 0) (F : LogEnd s q k b c lam) :
    ∀ᶠ t in atTop,
      ‖unitFluxScale k*(onAxis F.state (s*t)).1‖^2 ≤ 4/(|k| * Real.exp t) ∧
      ‖unitFluxScale k*(onAxis F.state (s*t)).2‖^2 ≤ 4*(|k| * Real.exp t) := by
  let K := 5*cost b (c*(-I*k)) lam+2*‖(b:ℂ)‖+1
  have hk' : 0 < |k| := abs_pos.mpr hk
  have he := Real.tendsto_exp_atTop.eventually_ge_atTop (K/|k|)
  filter_upwards [eventually_gt_atTop (Real.log (cutoff k b c lam/‖(k:ℂ)‖)),he] with t ht he
  have hst : s*(s*t) = t := by rw [← mul_assoc,← sq,hs,one_mul]
  let T := |k| * Real.exp t
  have hT : 0 < T := mul_pos hk' (Real.exp_pos _)
  have hstep : K ≤ T := by
    have hh := (div_le_iff₀ hk').mp he
    simpa [T,mul_comm] using hh
  let A := endFactor s k b ((s*t:ℝ):ℂ)
  let D := phaseMomentum s k b ((s*t:ℝ):ℂ)
  let u := (onAxis F.state (s*t)).1
  let v := (onAxis F.state (s*t)).2
  have hA : ‖A‖ = Real.exp (-t/2) := by
    dsimp only [A]
    rw [axis_factor_norm hk,neg_mul,hst]
  have hD : ‖D‖ = T*‖A‖ := by
    unfold D phaseMomentum
    rw [norm_mul,norm_mul,real_sign_norm hs,one_mul,norm_neg,axis_coordinate,norm_mul,
      norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (Real.exp_pos _),hst]
  obtain ⟨hu,_,hv⟩ := axis_state_errors hs hk F (by rwa [hst])
  change ‖u‖ ≤ 2*‖A‖ at hu
  change ‖v-D‖ ≤ ‖A‖*K at hv
  have hv' : ‖v‖ ≤ 2*(T*‖A‖) := calc
    _ ≤ ‖v-D‖+‖D‖ := by simpa only [sub_add_cancel] using norm_add_le (v-D) D
    _ ≤ ‖A‖*K+T*‖A‖ := by rw [← hD]; exact add_le_add hv le_rfl
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hstep (norm_nonneg A)]
  have hscale : ‖unitFluxScale k‖^2 = |k|⁻¹ := by
    rw [norm_unitFluxScale,inv_pow,Real.sq_sqrt hk'.le]
  have hAs : ‖A‖^2 = (Real.exp t)⁻¹ := by
    rw [hA,pow_two,← Real.exp_add,show -t/2 + -t/2 = -t by ring,Real.exp_neg]
  change ‖unitFluxScale k*u‖^2 ≤ 4/T ∧ ‖unitFluxScale k*v‖^2 ≤ 4*T
  simp only [norm_mul,mul_pow,hscale]
  constructor
  · calc
      _ ≤ |k|⁻¹*(2*‖A‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity)
      _ = _ := by rw [mul_pow,hAs]; unfold T; rw [div_eq_mul_inv,mul_inv]; ring
  · calc
      _ ≤ |k|⁻¹*(2*(T*‖A‖))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv' 2) (by positivity)
      _ = _ := by rw [mul_pow,mul_pow,hAs]; unfold T; field_simp [hk'.ne']; ring

theorem unit_far_axis_envelope_of_real {s k b : ℝ} {k' b' c lam : ℂ} {q : ℂ → ℂ}
    (hs : s^2 = 1) (hk : k ≠ 0) (hkr : k' = (k:ℂ)) (hbr : b' = (b:ℂ))
    (F : LogEnd s q k' b' c lam) :
    ∀ᶠ t in atTop,
      ‖unitFluxScale k*(onAxis F.state (s*t)).1‖^2 ≤ 4/(|k| * Real.exp t) ∧
      ‖unitFluxScale k*(onAxis F.state (s*t)).2‖^2 ≤ 4*(|k| * Real.exp t) := by
  subst k'
  subst b'
  exact unit_far_axis_envelope hs hk F

end
end ExtremalKerr.Radial.Entire
