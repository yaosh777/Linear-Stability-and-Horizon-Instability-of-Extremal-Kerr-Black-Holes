import ExtremalKerr.ExponentialTail

/-! Uniform passage from the normalized far-zone amplitudes to the level F = 5 μ. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Filter
open scoped Topology

theorem exp_profile_eventually {A B C : ℝ} (hA : 0 < A) :
    ∀ᶠ y in atTop, A*Real.exp y/2 ≤ expProfile A B C y ∧ expProfile A B C y ≤ 2*(A*Real.exp y) := by
  have h := Real.tendsto_exp_atTop.eventually_ge_atTop (2*(|B|+|C|)/A)
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with y hy hlarge
  have hu := mul_le_mul_of_nonneg_right
    (show Real.exp (-y) ≤ 1 by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))
    (abs_nonneg C)
  have hb := (div_le_iff₀ hA).mp hlarge
  have hce : |C*Real.exp (-y)| ≤ |C| := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    simpa [mul_comm] using hu
  have hB : -|B| ≤ B ∧ B ≤ |B| := abs_le.mp (le_rfl : |B| ≤ |B|)
  have hC := abs_le.mp hce
  dsimp [expProfile]
  constructor <;> linarith

theorem exp_profile_turning_energy {A B C μ : ℝ} (hA : 0 < A) (hC : C < 0)
    (hμ : 12 ≤ μ) (hB : |B| ≤ 2*μ) (hAC : -4*A*C ≤ 2*μ^2)
    {q w v : ℝ → ℂ} (hf : Solves q w v)
    (hq : ∀ y, q y = ((expProfile A B C y^2-μ^2 : ℝ):ℂ))
    (hfar : ∀ᶠ y in atTop, ‖w y‖^2 ≤ 4/(A*Real.exp y) ∧ ‖v y‖^2 ≤ 4*(A*Real.exp y))
    {a : ℝ} (ha : expProfile A B C a = 5*μ) :
    oscillatoryEnergy q w v a ≤ (840*Real.exp 4)*μ := by
  let F := expProfile A B C
  let D := expSlope A C
  let p := expWaveNumber A B C μ
  let s := expCorrection A B C μ
  let d := expCorrectionDeriv A B C μ
  let g := fun y => 128/F y
  let dg := fun y => -(128*D y)/(F y)^2
  have hmono : Monotone F := by
    apply monotone_of_deriv_nonneg (fun y => (exp_profile_deriv A B C y).differentiableAt)
    intro y
    rw [(exp_profile_deriv A B C y).deriv,expSlope]
    exact sub_nonneg.mpr
      ((mul_nonpos_of_nonpos_of_nonneg hC.le (Real.exp_nonneg _)).trans
        (mul_nonneg hA.le (Real.exp_nonneg _)))
  have hF y (hy : a ≤ y) : 5*μ ≤ F y := ha.ge.trans (hmono hy)
  have hF' y (hy : a ≤ y) : 0 < F y := by linarith [hF y hy]
  have hdata y (hy : a ≤ y) := exp_coefficients hA hC hμ hB hAC (hF y hy)
  have hp y (hy : a ≤ y) : 0 < p y := (half_pos (hF' y hy)).trans_le (hdata y hy).2.1
  have hG y (hy : a ≤ y) : HasDerivAt g (dg y) y :=
    (hasDerivAt_const y (128:ℝ)).div (exp_profile_deriv A B C y) (hF' y hy).ne' |>.congr_deriv (by
      dsimp [dg,D]; ring)
  have hQ y (hy : a ≤ y) : q y = ((p y ^ 2 : ℝ):ℂ) := by
    exact (hq y).trans (congrArg (fun t : ℝ => (t:ℂ)) (hdata y hy).1)
  have hs y (hy : a ≤ y) : |s y| ≤ p y := by
    have ⟨_,hlo,_,hs,_,_,_⟩ := hdata y hy
    exact hs.trans (by linarith [hF y hy])
  have hE : ∀ᶠ y in atTop, tailEnergy p s w v y ≤ 56 := by
    filter_upwards [eventually_ge_atTop a,exp_profile_eventually (B := B) (C := C) hA,hfar]
      with y hy hprof hfar
    let T := A*Real.exp y
    have hT : 0 < T := mul_pos hA (Real.exp_pos _)
    have ⟨_,hpl,hpu,_,_,_,_⟩ := hdata y hy
    have hpf : T/2 ≤ F y := hprof.1
    have hpl' : T/4 ≤ p y := by linarith
    have hpu' : p y ≤ 2*T := hpu.trans hprof.2
    have hbound := (tail_energy_comparison (q := q) (w := w) (v := v) (hp y hy) (hs y hy) (by rw [hQ y hy,Complex.ofReal_re])).2
    apply hbound.trans
    have hwb : 3*p y*‖w y‖^2 ≤ 24 := calc
      _ ≤ (3*(2*T))*(4/T) := mul_le_mul (by linarith) hfar.1 (sq_nonneg _) (by positivity)
      _ = _ := by field_simp; norm_num
    have hvb : 2*‖v y‖^2/p y ≤ 32 := (div_le_iff₀ (hp y hy)).mpr (by linarith [hfar.2])
    linarith
  have hloc : tailEnergy p s w v a ≤ 56*Real.exp (g a) :=
    tail_energy_from_eventually hf hp hQ (fun y hy => (hdata y hy).2.2.2.2.1)
      (fun y hy => (hdata y hy).2.2.2.2.2.1) hG
      (fun y hy => div_nonneg (by norm_num) (hF' y hy).le)
      (fun y hy => (hdata y hy).2.2.2.2.2.2) hE
  have hga : g a ≤ 4 := by
    change 128/F a ≤ 4
    apply (div_le_iff₀ (hF' a le_rfl)).mpr
    change F a = 5*μ at ha
    rw [ha]
    linarith
  have hPa : p a ≤ 5*μ := (hdata a le_rfl).2.2.1.trans_eq ha
  have hupper := (tail_energy_comparison (q := q) (w := w) (v := v) (hp a le_rfl) (hs a le_rfl) (by
    rw [hQ a le_rfl,Complex.ofReal_re])).1
  apply hupper.trans
  have hexp := (Real.exp_le_exp.mpr hga)
  calc
    _ ≤ (3*(5*μ))*(56*Real.exp 4) :=
      mul_le_mul (by linarith) (hloc.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
        (tail_energy_nonneg (hp a le_rfl)) (by linarith)
    _ = _ := by ring

end
end ExtremalKerr.Radial.Entire
