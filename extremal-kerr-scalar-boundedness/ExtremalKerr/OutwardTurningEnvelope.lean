import ExtremalKerr.MatchedTurningAmplitude
import ExtremalKerr.FarModeEnergy

/-! The normalized endpoint envelope supplies the far-zone energy for turning solutions. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter

theorem exp_profile_eq_turning (A b C t : ℝ) :
    expProfile A b C t = turningProfile (A+b+C) (A-C) (A+C) t := by
  unfold expProfile turningProfile
  rw [Real.sinh_eq,Real.cosh_eq]
  ring

theorem exp_slope_eq_turning (A C t : ℝ) :
    expSlope A C t = turningSlope (A-C) (A+C) t := by
  unfold expSlope turningSlope
  rw [Real.sinh_eq,Real.cosh_eq]
  ring

theorem normalized_far_turning_energy {A b C μ : ℝ} (hA : 0 < A) (hμ : 0 ≤ μ)
    {w v : ℝ → ℂ}
    (hfar : ∀ᶠ t in atTop, ‖w t‖^2 ≤ 4/(A*Real.exp t) ∧ ‖v t‖^2 ≤ 4*(A*Real.exp t)) :
    ∀ᶠ t in atTop,
      tailEnergy (fun t => Real.sqrt (turningPotential (A+b+C) (A-C) (A+C) μ t))
        (fun t => turningPotentialSlope (A+b+C) (A-C) (A+C) t /
          (4*turningPotential (A+b+C) (A-C) (A+C) μ t)) w v t ≤ 56 := by
  let F := expProfile A b C
  let D := expSlope A C
  let Q := turningPotential (A+b+C) (A-C) (A+C) μ
  let p := fun t => Real.sqrt (Q t)
  let s := fun t => turningPotentialSlope (A+b+C) (A-C) (A+C) t/(4*Q t)
  have hlarge := Real.tendsto_exp_atTop.eventually_ge_atTop ((16+4*μ+|C|)/A)
  filter_upwards [hfar,exp_profile_eventually (B := b) (C := C) hA,hlarge,
      eventually_ge_atTop (0:ℝ)] with t ht hF hbig hnon
  let T := A*Real.exp t
  have hT : 0 < T := mul_pos hA (Real.exp_pos _)
  have hbig' : 16+4*μ+|C| ≤ T := by
    have hh := (div_le_iff₀ hA).mp hbig
    simpa only [T,mul_comm A] using hh
  have hF₁ : T/2 ≤ F t := hF.1
  have hF₂ : F t ≤ 2*T := hF.2
  have hF₀ : 0 < F t := by linarith
  have hF₃ : 2*μ ≤ F t := by linarith [abs_nonneg C]
  have hF₄ : 8 ≤ F t := by linarith [abs_nonneg C]
  have he : |C*Real.exp (-t)| ≤ |C| := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))
  have hD₀ : |D t| ≤ 4*F t := by
    have hh := abs_sub T (C*Real.exp (-t))
    rw [abs_of_pos hT] at hh
    exact hh.trans (by linarith)
  have hQ : Q t = F t^2-μ^2 := by dsimp [Q,turningPotential,F]; rw [← exp_profile_eq_turning]
  have hQ₁ : F t^2/2 ≤ Q t := by
    rw [hQ]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*μ) hF₃ 2]
  have hQ₀ : 0 < Q t := (by positivity : 0 < F t^2/2).trans_le hQ₁
  have hp₀ : 0 < p t := Real.sqrt_pos.mpr hQ₀
  have hp₂ : p t^2 = Q t := Real.sq_sqrt hQ₀.le
  have hpF : F t/2 ≤ p t := by
    have h := sq_le_sq.mp (show (F t/2)^2 ≤ p t^2 by rw [hp₂]; linarith)
    simpa only [abs_of_pos (half_pos hF₀),abs_of_pos hp₀] using h
  have hpF' : p t ≤ F t := by
    have h := sq_le_sq.mp (show p t^2 ≤ F t^2 by rw [hp₂,hQ]; linarith [sq_nonneg μ])
    simpa only [abs_of_pos hF₀,abs_of_pos hp₀] using h
  have hS : |s t| ≤ p t := by
    have hEq : s t = 2*F t*D t/(4*Q t) := by
      dsimp [s,turningPotentialSlope,F,D]
      rw [← exp_profile_eq_turning,← exp_slope_eq_turning]
    have hS₀ : |s t| ≤ 4 := by
      rw [hEq,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*F t),abs_of_pos (by positivity : 0 < 4*Q t)]
      apply (div_le_iff₀ (by positivity : 0 < 4*Q t)).mpr
      have hh := mul_le_mul_of_nonneg_left hD₀ (by positivity : 0 ≤ 2*F t)
      linarith
    exact hS₀.trans (by linarith)
  have hE := (tail_energy_comparison (q := fun t => (Q t:ℂ)) (w := w) (v := v) hp₀ hS
    (by rw [ofReal_re,hp₂])).2
  have hpL : T/4 ≤ p t := by linarith
  have hpU : p t ≤ 2*T := hpF'.trans hF₂
  change tailEnergy p s w v t ≤ 56
  apply hE.trans
  have hwb : 3*p t*‖w t‖^2 ≤ 24 := calc
    _ ≤ (3*(2*T))*(4/T) := mul_le_mul (by linarith) ht.1 (sq_nonneg _) (by positivity)
    _ = _ := by field_simp; norm_num
  have hvb : 2*‖v t‖^2/p t ≤ 32 := (div_le_iff₀ hp₀).mpr (by linarith [ht.2])
  linarith

end
end ExtremalKerr.Radial.Entire
