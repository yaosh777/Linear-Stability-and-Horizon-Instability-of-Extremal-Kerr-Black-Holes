import ExtremalKerr.NearTurningGeometry

/-! Uniform transport of the modified oscillatory energy to the turning scale. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

theorem near_turning_tail_energy {f₀ c d μ a H : ℝ}
    (hμ : 0 ≤ μ) (hf : μ ≤ f₀) (hc : 0 ≤ c) (hcd : 0 ≤ c+d)
    (hfcd : c+max d 0 ≤ 8*f₀) (hH : 0 < H) (ha : 0 < a) (ha₁ : a ≤ 1)
    (haH : 1 ≤ H*a) (haQ : H^2 ≤ turningPotential f₀ c d μ a)
    {w v : ℝ → ℂ} (hw : Solves (fun t => (turningPotential f₀ c d μ t:ℂ)) w v) :
    tailEnergy (fun t => Real.sqrt (turningPotential f₀ c d μ t))
      (fun t => turningPotentialSlope f₀ c d t/(4*turningPotential f₀ c d μ t)) w v a ≤
    tailEnergy (fun t => Real.sqrt (turningPotential f₀ c d μ t))
      (fun t => turningPotentialSlope f₀ c d t/(4*turningPotential f₀ c d μ t)) w v 1 *
      Real.exp 30000 := by
  let Q := turningPotential f₀ c d μ
  let Q₁ := turningPotentialSlope f₀ c d
  let Q₂ := turningPotentialCurvature f₀ c d
  let p := fun t => Real.sqrt (Q t)
  let s := fun t => Q₁ t/(4*Q t)
  let r := fun t => Q₂ t/(4*Q t)-(Q₁ t/Q t)^2/4
  let g := fun t => 30000/(H*t)
  let dg := fun t => -(30000/(H*t^2))
  have hM := turning_potential_monotone hμ hf hc hcd hfcd
  have hQt (t : ℝ) (ht : t ∈ Icc a 1) : H^2 ≤ Q t :=
    haQ.trans (hM ha.le (ha.le.trans ht.1) ht.1)
  have hp t (ht : t ∈ Icc a 1) : 0 < p t := Real.sqrt_pos.mpr
    ((sq_pos_of_pos hH).trans_le (hQt t ht))
  have hps t (ht : t ∈ Icc a 1) : p t^2 = Q t :=
    Real.sq_sqrt ((sq_nonneg H).trans (hQt t ht))
  have hpH t (ht : t ∈ Icc a 1) : H ≤ p t := by
    have h := sq_le_sq.mp ((hQt t ht).trans_eq (hps t ht).symm)
    simpa only [abs_of_pos hH,abs_of_pos (hp t ht)] using h
  have hcoeff (t : ℝ) (ht : t ∈ Icc a 1) :
      0 ≤ Q₁ t ∧ Q₁ t*t ≤ 300*Q t ∧ |Q₂ t| * t^2 ≤ 800*Q t := by
    have ht₀ : 0 ≤ t := ha.le.trans ht.1
    obtain ⟨hlo,_,h₁,h₂,h₃⟩ := turning_near_potential hμ hf hc hcd hfcd ht₀ ht.2
    have hbase : 0 ≤ Q 0 := by
      simp only [Q,turningPotential,turningProfile,Real.sinh_zero,Real.cosh_zero,sub_self,mul_zero,add_zero]
      exact sub_nonneg.mpr (pow_le_pow_left₀ hμ hf 2)
    have hlo' : f₀*(c*t+max d 0*t^2) ≤ 2*Q t := by change _ ≤ Q t at hlo; linarith
    have hd : 0 ≤ max d 0 := le_max_right _ _
    have hh₁ := mul_le_mul_of_nonneg_right h₂ ht₀
    have hh₂ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg t)
    have hct : c*t^2 ≤ c*t := mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht.2)] : t^2 ≤ t) hc
    have hstep := mul_le_mul_of_nonneg_left hct (show 0 ≤ 400*f₀ by linarith)
    exact ⟨h₁,by nlinarith only [hh₁,hlo'],by nlinarith only [hh₂,hlo',hstep]⟩
  have hQ t (ht : t ∈ Icc a 1) : (((Q t:ℝ):ℂ)) = ((p t^2:ℝ):ℂ) := by rw [hps t ht]
  have hP t (ht : t ∈ Icc a 1) : HasDerivAt p (2*p t*s t) t := by
    have hh := (turning_potential_deriv f₀ c d μ t).sqrt
      ((sq_pos_of_pos hH).trans_le (hQt t ht)).ne'
    apply hh.congr_deriv
    change Q₁ t/(2*p t) = 2*p t*(Q₁ t/(4*Q t))
    rw [← hps t ht]
    field_simp [(hp t ht).ne']
    ring
  have hS t (ht : t ∈ Icc a 1) : HasDerivAt s (r t) t := by
    have hq : 0 < Q t := (sq_pos_of_pos hH).trans_le (hQt t ht)
    have hh := (turning_potential_slope_deriv f₀ c d t).div
      ((turning_potential_deriv f₀ c d μ t).const_mul 4)
      (show 4*Q t ≠ 0 by positivity)
    apply hh.congr_deriv
    change (Q₂ t*(4*Q t)-Q₁ t*(4*Q₁ t))/(4*Q t)^2 = r t
    dsimp only [r]
    field_simp [hq.ne']
  have hG t (ht : t ∈ Icc a 1) : HasDerivAt g (dg t) t := by
    have ht₀ := ha.trans_le ht.1
    have hd := (((hasDerivAt_id t).inv ht₀.ne').const_mul (30000/H))
    convert hd using 1
    · ext u
      change 30000/(H*u) = (30000/H)*u⁻¹
      simp only [div_eq_mul_inv,mul_inv]
      ring
    · dsimp [dg]
      simp only [div_eq_mul_inv,mul_inv]
      ring
  have hR t (ht : t ∈ Icc a 1) : |r t-s t^2|/p t ≤ -dg t := by
    have ht₀ := ha.trans_le ht.1
    have hq : 0 < Q t := (sq_pos_of_pos hH).trans_le (hQt t ht)
    obtain ⟨h₁,h₂,h₃⟩ := hcoeff t ht
    let U := Q₁ t/Q t
    have hU : 0 ≤ U := div_nonneg h₁ hq.le
    have hU₁ : U ≤ 300/t := by
      apply (le_div_iff₀ ht₀).mpr
      dsimp [U]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hq).mpr (by linarith)
    have hU₂ : U^2 ≤ 90000/t^2 := by
      convert pow_le_pow_left₀ hU hU₁ 2 using 1
      rw [div_pow]
      norm_num
    have hr₁ : |Q₂ t/(4*Q t)| ≤ 200/t^2 := by
      have hh : 0 < 4*Q t := by positivity
      rw [abs_div,abs_of_pos hh]
      apply (le_div_iff₀ (sq_pos_of_pos ht₀)).mpr
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hh).mpr (by linarith)
    have hEq : r t-s t^2 = Q₂ t/(4*Q t)-5*U^2/16 := by dsimp [r,s,U]; ring
    have hm := abs_sub (Q₂ t/(4*Q t)) (5*U^2/16)
    rw [abs_of_nonneg (by positivity : 0 ≤ 5*U^2/16)] at hm
    have hsmall : |r t-s t^2| ≤ 30000/t^2 := by
      rw [hEq]
      simp only [div_eq_mul_inv] at hr₁ hU₂ hm ⊢
      linarith only [hm,hU₂,hr₁,inv_nonneg.mpr (sq_nonneg t)]
    have hd : 0 ≤ 30000/t^2 := by positivity
    have hh := div_le_div_of_nonneg_right hsmall (hp t ht).le
    apply hh.trans
    rw [show -dg t = (30000/t^2)/H by dsimp [dg]; simp only [div_eq_mul_inv,mul_inv]; ring]
    exact div_le_div_of_nonneg_left hd hH (hpH t ht)
  have hBetween := tail_energy_between hw ha₁ hp hQ hP hS hG hR
  change tailEnergy p s w v a ≤ tailEnergy p s w v 1*Real.exp 30000
  apply hBetween.trans
  have hg : g a ≤ 30000 := (div_le_iff₀ (mul_pos hH ha)).mpr (by linarith)
  have hg' : 0 ≤ g 1 := by dsimp [g]; positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (tail_energy_nonneg (hp 1 ⟨ha₁,le_rfl⟩))

end
end ExtremalKerr.Radial.Entire
