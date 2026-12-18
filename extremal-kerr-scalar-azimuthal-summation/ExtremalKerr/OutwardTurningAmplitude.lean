import ExtremalKerr.OutwardTurningEnvelope
import ExtremalKerr.BarrierLogKernel

/-! The weighted one-point amplitude estimates for an outward real scalar branch. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Filter

structure OutwardTurningData (A b C μ : ℝ) : Prop where
  leading_pos : 0 < A
  trailing_ne : C ≠ 0
  outward : C ≤ A
  height_min : 1/2 ≤ μ
  allowed : μ ≤ A+b+C
  positive_shift : 0 ≤ C → 0 ≤ b
  negative_data : C < 0 → A+b+C = μ ∧ |b| ≤ 2*μ ∧ -4*A*C ≤ 2*μ^2

namespace OutwardTurningData

variable {A b C μ : ℝ} (h : OutwardTurningData A b C μ)
include h

theorem height_pos : 0 < μ := (by norm_num : 0 < (1/2:ℝ)).trans_le h.height_min

theorem negative_slope_le {y : ℝ} (hC : C < 0) (hu : |expProfile A b C y| ≤ μ) :
    radialWeight A C y ≤ 4*μ := by
  obtain ⟨_,hb,hgap⟩ := h.negative_data hC
  have hsq : radialWeight A C y^2 = (expProfile A b C y-b)^2-4*A*C := by
    rw [← exp_slope_square A b C y]
    simp only [expSlope,radialWeight,abs_of_neg hC,sub_eq_add_neg,neg_mul]
  have hB : |expProfile A b C y-b| ≤ 3*μ := (abs_sub _ _).trans (by linarith)
  have hs : (expProfile A b C y-b)^2 ≤ (3*μ)^2 :=
    sq_le_sq.mpr (hB.trans_eq (abs_of_pos (by positivity [h.height_pos])).symm)
  have hB₂ : radialWeight A C y^2 ≤ (4*μ)^2 := by rw [hsq]; nlinarith [sq_nonneg μ]
  exact (le_abs_self _).trans ((sq_le_sq.mp hB₂).trans_eq
    (abs_of_pos (by positivity [h.height_pos])))

theorem coefficient_size : (A-C)+max (A+C) 0 ≤ 8*(A+b+C) := by
  rcases lt_or_ge C 0 with hC|hC
  · have hStart := (h.negative_data hC).1
    have he : expProfile A b C 0 = μ := by simp [expProfile,hStart]
    have hh := h.negative_slope_le hC (by rw [he,abs_of_pos h.height_pos])
    simp only [radialWeight,Real.exp_zero,neg_zero,mul_one,abs_of_neg hC] at hh
    have hmax : max (A+C) 0 ≤ A-C := max_le (by linarith) (sub_nonneg.mpr h.outward)
    linarith
  · have hh := h.positive_shift hC
    rw [max_eq_left (add_nonneg h.leading_pos.le hC)]
    linarith [h.leading_pos]

theorem weight_le_six_height {y : ℝ} (hy₀ : 0 ≤ expProfile A b C y)
    (hy : expProfile A b C y ≤ 3*μ) : radialWeight A C y ≤ 6*μ := by
  rcases lt_or_ge C 0 with hC|hC
  · obtain ⟨_,hb,hgap⟩ := h.negative_data hC
    have hh : |expProfile A b C y-b| ≤ 5*μ := (abs_sub _ _).trans (by rw [abs_of_nonneg hy₀]; linarith)
    have hs : (expProfile A b C y-b)^2 ≤ (5*μ)^2 :=
      sq_le_sq.mpr (hh.trans_eq (abs_of_pos (by positivity [h.height_pos])).symm)
    have hsq : radialWeight A C y^2 = (expProfile A b C y-b)^2-4*A*C := by
      rw [← exp_slope_square A b C y]
      simp only [expSlope,radialWeight,abs_of_neg hC,sub_eq_add_neg,neg_mul]
    have hu : radialWeight A C y^2 ≤ (6*μ)^2 := by rw [hsq]; nlinarith [sq_nonneg μ]
    exact (le_abs_self _).trans ((sq_le_sq.mp hu).trans_eq
      (abs_of_pos (by positivity [h.height_pos])))
  · have he : radialWeight A C y = expProfile A b C y-b := by
      simp only [radialWeight,expProfile,abs_of_nonneg hC]
      ring
    rw [he]
    linarith [h.positive_shift hC,h.height_pos]

theorem matching_length (y : ℝ) (hy : 1 ≤ y)
    (hQ : turningPotential (A+b+C) (A-C) (A+C) μ y = 1) :
    y ≤ 10*barrierLogFactor A C μ := by
  have hμ := h.height_pos
  have hyPos := (turning_outward_geometry (f₀ := A+b+C) (t := y)
    (sub_nonneg.mpr h.outward) (by linarith [h.leading_pos] : 0 ≤ A-C+(A+C)) hy).1
  have hF₁ : A+b+C ≤ expProfile A b C y := by rwa [exp_profile_eq_turning]
  have hF₂ : expProfile A b C y ≤ 3*μ := by
    unfold turningPotential at hQ
    rw [← exp_profile_eq_turning] at hQ
    have hh : expProfile A b C y^2 ≤ (3*μ)^2 := by nlinarith [sq_nonneg (μ-1/2),h.height_min]
    exact (le_abs_self _).trans ((sq_le_sq.mp hh).trans_eq (abs_of_pos (by positivity)))
  have hW₁ := h.weight_le_six_height (hμ.le.trans (h.allowed.trans hF₁)) hF₂
  have hW₀ : radialWeight A C 0 ≤ 6*μ := by
    apply h.weight_le_six_height
    · simpa only [expProfile,Real.exp_zero,neg_zero,mul_one] using hμ.le.trans h.allowed
    · simpa only [expProfile,Real.exp_zero,neg_zero,mul_one] using hF₁.trans hF₂
  have hwidth := radial_weight_width h.leading_pos h.trailing_ne (by positivity : 0 < 6*μ) hW₀ hW₁
  let k := Real.sqrt (A*|C|)
  have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos h.leading_pos (abs_pos.mpr h.trailing_ne))
  have hr : 0 < μ/k := div_pos hμ hk
  have hlog : Real.log (μ/k) ≤ Real.log (1+μ/k) := Real.log_le_log hr (by linarith)
  have hn : 0 ≤ Real.log (1+μ/k) := Real.log_nonneg (by linarith)
  have hUpper : Real.log (6:ℝ) ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  change y-0 ≤ 2*Real.log (6*μ/k) at hwidth
  rw [mul_div_assoc,Real.log_mul (by norm_num) hr.ne'] at hwidth
  change y ≤ 10*(1+Real.log (1+μ/k))
  linarith

theorem matching_exists :
    Nonempty (TurningMatch (turningPotential (A+b+C) (A-C) (A+C) μ)
      (10*barrierLogFactor A C μ)) :=
  exists_turning_match h.height_pos.le (by linarith [h.leading_pos]) h.matching_length

theorem starting_weight_bound
    (m : TurningMatch (turningPotential (A+b+C) (A-C) (A+C) μ) (10*barrierLogFactor A C μ)) :
    radialWeight A C 0 ≤ 3*m.scale^2 := by
  have hs := m.coefficient_bounds h.height_pos.le h.allowed (sub_nonneg.mpr h.outward)
    (by linarith [h.leading_pos]) h.coefficient_size
  have hsc : 0 ≤ m.scale := zero_le_one.trans m.scale_ge
  have hh : (radialWeight A C 0)^2 ≤ (3*m.scale^2)^2 := by
    rcases lt_or_ge C 0 with hC|hC
    · have hStart := (h.negative_data hC).1
      have he : expProfile A b C 0 = μ := by simp [expProfile,hStart]
      have hh := h.negative_slope_le hC (by rw [he,abs_of_pos h.height_pos])
      simp only [radialWeight,Real.exp_zero,neg_zero,mul_one,abs_of_neg hC] at hh ⊢
      have hc : 0 ≤ A-C := sub_nonneg.mpr h.outward
      have h₁ := mul_le_mul_of_nonneg_right hh hc
      have h₂ := mul_le_mul_of_nonneg_right m.scale_ge (pow_nonneg hsc 3)
      nlinarith [hs.1]
    · have hd := h.positive_shift hC
      simp only [radialWeight,Real.exp_zero,neg_zero,mul_one,abs_of_nonneg hC]
      rw [max_eq_left (add_nonneg h.leading_pos.le hC)] at hs
      have h₁ := mul_le_mul_of_nonneg_right (show A+C ≤ A+b+C by linarith) (add_nonneg h.leading_pos.le hC)
      nlinarith [hs.2,sq_nonneg (m.scale^2)]
  exact (le_abs_self _).trans ((sq_le_sq.mp hh).trans_eq (abs_of_nonneg (by positivity)))

end OutwardTurningData

def profileAmplitudeConstant := 30*turningAmplitudeConstant 56

theorem profile_amplitude_constant_pos : 0 < profileAmplitudeConstant := by
  unfold profileAmplitudeConstant turningAmplitudeConstant
  positivity

theorem outward_weighted_amplitudes {A b C μ : ℝ} (h : OutwardTurningData A b C μ)
    (m : TurningMatch (turningPotential (A+b+C) (A-C) (A+C) μ)
      (10*barrierLogFactor A C μ))
    {w v : ℝ → ℂ} (hw : Solves (fun t => ((expProfile A b C t^2-μ^2:ℝ):ℂ)) w v)
    (hfar : ∀ᶠ t in atTop, ‖w t‖^2 ≤ 4/(A*Real.exp t) ∧ ‖v t‖^2 ≤ 4*(A*Real.exp t))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt m.scale*‖w t‖ ≤ profileAmplitudeConstant*barrierLogFactor A C μ ∧
    Real.sqrt (1+radialWeight A C t)*‖w t‖ ≤
      (profileAmplitudeConstant*barrierLogFactor A C μ)*Real.sqrt m.scale := by
  let H := m.scale
  let L := barrierLogFactor A C μ
  let F := expProfile A b C
  let f₀ := A+b+C
  let p := Real.sqrt (F t^2-μ^2)
  let N := max H p
  let P := turningAmplitudeConstant 56
  have hμ := h.height_pos
  have hL := barrier_log_factor_ge_one h.leading_pos h.trailing_ne hμ.le
  have hH : 1 ≤ H := m.scale_ge
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hN : 0 < N := hH₀.trans_le (le_max_left _ _)
  have hP : 0 ≤ P := by unfold P turningAmplitudeConstant; positivity
  have hwt : Solves (fun t => (turningPotential f₀ (A-C) (A+C) μ t:ℂ)) w v := by
    simpa only [f₀,turningPotential,← exp_profile_eq_turning A b C] using hw
  have hAmp := matched_turning_amplitude hμ.le h.allowed (sub_nonneg.mpr h.outward)
    (by linarith [h.leading_pos]) h.coefficient_size
    (by linarith : 1 ≤ 10*L) (by norm_num : 0 ≤ (56:ℝ)) m hwt
    (normalized_far_turning_energy h.leading_pos hμ.le hfar) ht
  simp only [turningPotential,← exp_profile_eq_turning A b C] at hAmp
  change ‖w t‖ ≤ P*(10*L)/Real.sqrt N at hAmp
  have hB₀ : radialWeight A C 0 ≤ 3*H^2 := h.starting_weight_bound m
  have hf₁ : f₀ ≤ F t := by
    dsimp only [F]
    rw [exp_profile_eq_turning]
    rcases le_total t 1 with ht₁|ht₁
    · have hl := (turning_near_geometry (f₀ := f₀) (c := A-C) (d := A+C)
        (sub_nonneg.mpr h.outward) (by linarith [h.leading_pos]) ht ht₁).1
      have hpoly : 0 ≤ ((A-C)*t+max (A+C) 0*t^2)/3 := by
        exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h.outward) ht)
          (mul_nonneg (le_max_right _ _) (sq_nonneg t))) (by norm_num)
      linarith
    · exact (turning_outward_geometry (f₀ := f₀) (c := A-C) (d := A+C)
        (sub_nonneg.mpr h.outward) (by linarith [h.leading_pos]) ht₁).1
  have hf₀ : μ ≤ f₀ := h.allowed
  have hp : F t-f₀ ≤ p := by
    have hQ : 0 ≤ F t^2-μ^2 := sub_nonneg.mpr (pow_le_pow_left₀ hμ.le (hf₀.trans hf₁) 2)
    have hh : (F t-f₀)^2 ≤ p^2 := by
      rw [Real.sq_sqrt hQ]
      nlinarith [mul_nonneg (hμ.le.trans hf₀) (sub_nonneg.mpr hf₁),pow_le_pow_left₀ hμ.le hf₀ 2]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hf₁),abs_of_nonneg (show 0 ≤ p from Real.sqrt_nonneg _)] using sq_le_sq.mp hh
  have hB : radialWeight A C t ≤ radialWeight A C 0+(F t-f₀) := by
    rcases lt_or_ge C 0 with hC|hC
    · simp only [radialWeight,F,f₀,expProfile,abs_of_neg hC,neg_zero,Real.exp_zero,mul_one,neg_mul]
      nlinarith [mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (neg_nonpos.mpr ht)) hC.le,
        Real.exp_zero]
    · simp only [radialWeight,F,f₀,expProfile,abs_of_nonneg hC,neg_zero,Real.exp_zero,mul_one]
      ring_nf
      exact le_rfl
  have hB' : 1+radialWeight A C t ≤ 5*H*N := by
    have hnH : H ≤ N := le_max_left _ _
    have hnp : p ≤ N := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left hnH hH₀.le,
      mul_le_mul_of_nonneg_right hH hN.le,mul_le_mul_of_nonneg_right hH hH₀.le]
  have hroot : Real.sqrt (1+radialWeight A C t) ≤ 3*Real.sqrt H*Real.sqrt N := by
    have hBpos : 0 ≤ 1+radialWeight A C t :=
      zero_le_one.trans (le_add_of_nonneg_right (radial_weight_pos h.leading_pos).le)
    have hroot₀ := Real.sqrt_nonneg (1+radialWeight A C t)
    have hroot₁ : 0 ≤ 3*Real.sqrt H*Real.sqrt N := by positivity
    have hsq : Real.sqrt (1+radialWeight A C t)^2 ≤ (3*Real.sqrt H*Real.sqrt N)^2 := by
      rw [Real.sq_sqrt hBpos,mul_pow,mul_pow,Real.sq_sqrt hH₀.le,Real.sq_sqrt hN.le]
      nlinarith [mul_nonneg hH₀.le hN.le]
    simpa only [abs_of_nonneg hroot₀,abs_of_nonneg hroot₁] using sq_le_sq.mp hsq
  have hN' : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  change Real.sqrt H*‖w t‖ ≤ 30*P*L ∧
    Real.sqrt (1+radialWeight A C t)*‖w t‖ ≤ (30*P*L)*Real.sqrt H
  constructor
  · calc
      _ ≤ Real.sqrt N*(P*(10*L)/Real.sqrt N) := mul_le_mul (Real.sqrt_le_sqrt (le_max_left _ _))
        hAmp (norm_nonneg _) hN'.le
      _ = P*(10*L) := by field_simp
      _ ≤ _ := by nlinarith [mul_nonneg hP (zero_le_one.trans hL)]
  · calc
      _ ≤ (3*Real.sqrt H*Real.sqrt N)*(P*(10*L)/Real.sqrt N) :=
        mul_le_mul hroot hAmp (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; ring

end
end ExtremalKerr.Radial.Entire
