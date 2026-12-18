import ExtremalKerr.BarrierAmplitude

/-! Energy transport through the real oscillatory regions, up to a turning point. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set
open scoped ComplexConjugate

def oscillatoryEnergy (q w v : ℝ → ℂ) (y : ℝ) := ‖v y‖^2+(q y).re*‖w y‖^2

theorem oscillatory_energy_deriv {q w v : ℝ → ℂ} (hf : Solves q w v)
    {y p : ℝ} (hq : (q y).im = 0) (hQ : HasDerivAt (fun y => (q y).re) p y) :
    HasDerivAt (oscillatoryEnergy q w v) (p*‖w y‖^2) y := by
  have h := (hf.second y).norm_sq.add (hQ.mul (hf.first y).norm_sq)
  apply h.congr_deriv
  have hReal : q y = ((q y).re:ℂ) := Complex.ext (by simp) (by simpa using hq)
  rw [hReal]
  simp only [Complex.inner,neg_mul,neg_re,mul_assoc,mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,conj_re,conj_im]
  ring

theorem oscillatory_turning_bound {q w v : ℝ → ℂ} (hf : Solves q w v)
    (hq : ∀ y, (q y).im = 0) {p : ℝ → ℝ}
    (hQ : ∀ y, HasDerivAt (fun y => (q y).re) (p y) y)
    {a b H : ℝ} (hab : a ≤ b) (hH : 0 ≤ H) :
    ((∀ y ∈ Icc a b, p y ≤ 0) → (q b).re = 0 → oscillatoryEnergy q w v a ≤ H^2 →
      ‖v b‖ ≤ H) ∧
    ((∀ y ∈ Icc a b, 0 ≤ p y) → (q a).re = 0 → oscillatoryEnergy q w v b ≤ H^2 →
      ‖v a‖ ≤ H) := by
  have hD y := oscillatory_energy_deriv hf (hq y) (hQ y)
  have hcont : ContinuousOn (oscillatoryEnergy q w v) (Icc a b) :=
    fun y _ => (hD y).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (oscillatoryEnergy q w v) (interior (Icc a b)) :=
    fun y _ => (hD y).differentiableAt.differentiableWithinAt
  constructor
  · intro hp hzero hbound
    have he := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff (fun y hy => by
      rw [(hD y).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hp y (interior_subset hy)) (sq_nonneg _))
    have hk := (he (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab).trans hbound
    simp only [oscillatoryEnergy,hzero,zero_mul,add_zero] at hk
    exact (le_abs_self _).trans ((sq_le_sq.mp hk).trans_eq (abs_of_nonneg hH))
  · intro hp hzero hbound
    have he := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiff (fun y hy => by
      rw [(hD y).deriv]
      exact mul_nonneg (hp y (interior_subset hy)) (sq_nonneg _))
    have hk := (he (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab).trans hbound
    simp only [oscillatoryEnergy,hzero,zero_mul,add_zero] at hk
    exact (le_abs_self _).trans ((sq_le_sq.mp hk).trans_eq (abs_of_nonneg hH))

end
end ExtremalKerr.Radial.Entire
