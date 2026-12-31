import ExtremalKerr.TurningMatch
import ExtremalKerr.NearTurningEnergy
import ExtremalKerr.TurningRecovery

/-! Uniform amplitudes obtained by matching the far, transition, and turning regions. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Filter Set

theorem oscillatory_energy_le_modified {q w v : ℝ → ℂ} {p s : ℝ → ℝ} {t K : ℝ}
    (hp : 0 < p t) (hs : |s t| ≤ K*p t) (hq : (q t).re = p t^2) :
    oscillatoryEnergy q w v t ≤ (3+2*K^2)*p t*tailEnergy p s w v t := by
  let D := tailVelocity s w v t
  have he : v t = D-(s t:ℂ)*w t := by dsimp [D,tailVelocity]; ring
  have htr : ‖v t‖ ≤ ‖D‖+K*p t*‖w t‖ := by
    conv_lhs => rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
  have hh : ‖v t‖^2 ≤ 2*‖D‖^2+2*(K*p t*‖w t‖)^2 := by
    nlinarith [sq_nonneg (‖D‖-K*p t*‖w t‖)]
  rw [oscillatoryEnergy,hq]
  change _ ≤ _*(p t*‖w t‖^2+‖D‖^2/p t)
  have hp' := hp.ne'
  field_simp
  have h₁ := mul_le_mul_of_nonneg_right hh hp.le
  have h₂ := mul_nonneg hp.le (sq_nonneg (p t*‖w t‖))
  have h₃ := mul_nonneg hp.le (sq_nonneg ‖D‖)
  have h₄ := mul_nonneg hp.le (sq_nonneg (K*‖D‖))
  nlinarith

theorem modified_energy_controls_amplitude {w v : ℝ → ℂ} {p s : ℝ → ℝ} {t J : ℝ}
    (hp : 0 < p t) (hJ : 0 ≤ J) (hE : tailEnergy p s w v t ≤ J) :
    ‖w t‖ ≤ Real.sqrt J/Real.sqrt (p t) := by
  have hsmall : p t*‖w t‖^2 ≤ J :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ ‖tailVelocity s w v t‖^2/p t)).trans hE
  have hroot : 0 < Real.sqrt (p t) := Real.sqrt_pos.mpr hp
  apply (le_div_iff₀ hroot).mpr
  have hh : (‖w t‖*Real.sqrt (p t))^2 ≤ (Real.sqrt J)^2 := by
    rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hJ,mul_comm]
    exact hsmall
  simpa only [abs_of_nonneg (mul_nonneg (norm_nonneg _) hroot.le),abs_of_nonneg (Real.sqrt_nonneg J)]
    using sq_le_sq.mp hh

def turningAmplitudeConstant (E : ℝ) := 2*Real.sqrt (11253*(E*Real.exp 30016))

theorem matched_turning_amplitude {f₀ c d μ length E : ℝ}
    (hμ : 0 ≤ μ) (hf : μ ≤ f₀) (hc : 0 ≤ c) (hcd : 0 ≤ c+d)
    (hfcd : c+max d 0 ≤ 8*f₀) (hLen : 1 ≤ length) (hE : 0 ≤ E)
    (m : TurningMatch (turningPotential f₀ c d μ) length)
    {w v : ℝ → ℂ} (hw : Solves (fun t => (turningPotential f₀ c d μ t:ℂ)) w v)
    (hfar : ∀ᶠ t in atTop,
      tailEnergy (fun t => Real.sqrt (turningPotential f₀ c d μ t))
        (fun t => turningPotentialSlope f₀ c d t/(4*turningPotential f₀ c d μ t)) w v t ≤ E)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖w t‖ ≤ turningAmplitudeConstant E*length /
      Real.sqrt (max m.scale (Real.sqrt (turningPotential f₀ c d μ t))) := by
  let Q := turningPotential f₀ c d μ
  let Q₁ := turningPotentialSlope f₀ c d
  let p := fun x => Real.sqrt (Q x)
  let s := fun x => Q₁ x/(4*Q x)
  let a := m.point
  let H := m.scale
  let J := E*Real.exp 30016
  let D := Real.sqrt (11253*J)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := mul_nonneg hE (Real.exp_nonneg _)
  have hD₂ : D^2 = 11253*J := Real.sq_sqrt (by positivity)
  have hD' : Real.sqrt J ≤ D := Real.sqrt_le_sqrt (by linarith)
  have hH : 0 < H := zero_lt_one.trans_le m.scale_ge
  have ha : 0 < a := m.point_pos
  have hM := turning_potential_monotone hμ hf hc hcd hfcd
  have hQ₀ : 0 ≤ Q 0 := by
    simp only [Q,turningPotential,turningProfile,Real.sinh_zero,Real.cosh_zero,sub_self,mul_zero,add_zero]
    exact sub_nonneg.mpr (pow_le_pow_left₀ hμ hf 2)
  have hQa : Q a = H^2 := m.value
  have hPos (x : ℝ) (hx : a ≤ x) : 0 < Q x :=
     ((sq_pos_of_pos hH).trans_eq hQa.symm).trans_le (hM ha.le (ha.le.trans hx) hx)
  have hPa : p a = H := by dsimp only [p]; rw [hQa,Real.sqrt_sq hH.le]
  have hPL (x : ℝ) (hx : a ≤ x) : H ≤ p x := by
    rw [← hPa]
    exact Real.sqrt_le_sqrt (hM ha.le (ha.le.trans hx) hx)
  have hM₁ (x : ℝ) (hx : a ≤ x) (hx₁ : 1 ≤ x) :
      tailEnergy p s w v x ≤ E*Real.exp 16 := by
    have h := turning_outward_energy hμ hf hc hcd hx₁ (fun t ht => hPos t (hx.trans ht)) hw hfar
    apply h.trans
    have hpx := m.scale_ge.trans (hPL x hx)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((div_le_iff₀ (by linarith : 0 < p x)).mpr (by linarith))) hE
  have hEnergy (x : ℝ) (hx : a ≤ x) : tailEnergy p s w v x ≤ J := by
    rcases le_total 1 x with hx₁|hx₁
    · exact (hM₁ x hx hx₁).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by norm_num)) hE)
    · have hcut : 1 ≤ H*x := by
        rcases m.location with hm|hm
        · have he : H*a = 1 := by rw [mul_comm]; exact hm.2
          rw [← he]
          exact mul_le_mul_of_nonneg_left hx hH.le
        · have he : H = 1 := hm.2.1
          rw [he,one_mul]
          exact hm.1.trans hx
      have hNear := near_turning_tail_energy hμ hf hc hcd hfcd hH (ha.trans_le hx) hx₁ hcut
        (hQa.ge.trans (hM ha.le (ha.le.trans hx) hx)) hw
      have h1 := hM₁ 1 (hx.trans hx₁) le_rfl
      exact hNear.trans (by
        apply (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
        dsimp [J]
        rw [mul_assoc,← Real.exp_add]
        norm_num)
  by_cases htA : a ≤ t
  · have h := modified_energy_controls_amplitude (p := p) (s := s)
      (show 0 < p t from Real.sqrt_pos.mpr (hPos t htA)) hJ (hEnergy t htA)
    change ‖w t‖ ≤ (2*D)*length/Real.sqrt (max H (p t))
    rw [max_eq_right (hPL t htA)]
    apply h.trans
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact hD'.trans (by nlinarith [mul_nonneg hD (sub_nonneg.mpr hLen)])
  have htA' : t ≤ a := le_of_not_ge htA
  have hpa' : p t ≤ H := by
    rw [← hPa]
    exact Real.sqrt_le_sqrt (hM ht ha.le htA')
  have hS : |s a| ≤ 75*p a := by
    have hq := hPos a le_rfl
    have hQ₁ : 0 ≤ Q₁ a := by
      rcases le_total a 1 with h|h
      · exact (turning_near_potential hμ hf hc hcd hfcd ha.le h).2.2.1
      · exact (turning_outward_potential hμ hf hc hcd h).1
    rw [abs_of_nonneg (div_nonneg hQ₁ (by positivity)),hPa]
    apply (div_le_iff₀ (by positivity : 0 < 4*Q a)).mpr
    rcases m.location with hm|hm
    · have ht₁ : a ≤ 1 := hm.1
      obtain ⟨hlo,_,_,hd,_⟩ := turning_near_potential hμ hf hc hcd hfcd ha.le ht₁
      let P := c*a+max d 0*a^2
      have hQ₀' : 0 ≤ Q 0 := hQ₀
      change (Q 0+f₀*P)/2 ≤ Q a at hlo
      have he : Q₁ a*a ≤ 300*Q a := by
        have hh := mul_le_mul_of_nonneg_right hd ha.le
        change Q₁ a*a ≤ 150*f₀*(c+max d 0*a)*a at hh
        dsimp [P] at hlo
        nlinarith only [hlo,hh,hQ₀']
      apply (mul_le_mul_iff_right₀ ha).mp
      have hAH : a*H = 1 := hm.2
      calc
        a*Q₁ a ≤ 300*Q a := by simpa only [mul_comm a (Q₁ a)] using he
        _ = 300*Q a*(a*H) := by rw [hAH,mul_one]
        _ = _ := by ring
    · have he := (turning_outward_potential hμ hf hc hcd hm.1).2.1
      change Q₁ a ≤ 8*Q a at he
      have hE : H = 1 := hm.2.1
      rw [hE,mul_one]
      nlinarith [he,hq]
  have hOsc : oscillatoryEnergy (fun t => (Q t:ℂ)) w v a ≤ D^2*H := by
    have hh := oscillatory_energy_le_modified (q := fun t => (Q t:ℂ)) (w := w) (v := v)
      (show 0 < p a by rw [hPa]; exact hH) hS
      (by rw [Complex.ofReal_re,hPa,hQa])
    refine hh.trans ?_
    rw [hPa,hD₂]
    calc
      _ ≤ (3+2*(75:ℝ)^2)*H*J :=
        mul_le_mul_of_nonneg_left (hEnergy a le_rfl) (by positivity)
      _ = _ := by ring
  have hAmp : ‖w a‖ ≤ D/Real.sqrt H := by
    have hh := modified_energy_controls_amplitude (p := p) (s := s)
      (show 0 < p a by rw [hPa]; exact hH) hJ (hEnergy a le_rfl)
    rw [hPa] at hh
    exact hh.trans (div_le_div_of_nonneg_right hD' (Real.sqrt_nonneg _))
  have hq (x : ℝ) (hx : x ∈ Icc 0 a) :
      ((Q x:ℂ)).im = 0 ∧ 0 ≤ ((Q x:ℂ)).re := by
    simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
    exact hQ₀.trans (hM (mem_Ici.mpr le_rfl) hx.1 hx.1)
  have hQd (x : ℝ) (_ : x ∈ Icc 0 a) :
      HasDerivAt (fun x => ((Q x:ℂ)).re) (Q₁ x) x := by
    simpa only [Complex.ofReal_re] using turning_potential_deriv f₀ c d μ x
  have hUp (x : ℝ) (hx : x ∈ Icc 0 a) : 0 ≤ Q₁ x := by
    rcases le_total x 1 with hh|hh
    · exact (turning_near_potential hμ hf hc hcd hfcd hx.1 hh).2.2.1
    · exact (turning_outward_potential hμ hf hc hcd hh).1
  have ht' : t ∈ Icc 0 a := ⟨ht,htA'⟩
  change ‖w t‖ ≤ 2*D*length/Real.sqrt (max H (p t))
  rw [max_eq_left hpa']
  rcases m.location with hm|hm
  · have hlen : a ≤ H⁻¹ := by rw [← one_div]; exact ((eq_div_iff hH.ne').mpr hm.2).le
    exact (amplitude_to_turning_scale hw ha.le hD hH (by simpa only [sub_zero] using hlen)
      hOsc hAmp hq hQd hUp t ht').trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hLen) (Real.sqrt_nonneg _))
  · have he : H = 1 := hm.2.1
    rw [he,Real.sqrt_one,div_one] at hAmp ⊢
    rw [he,mul_one] at hOsc
    have hh := (amplitude_inward_oscillatory hw ha.le hD hOsc hq hQd hUp t ht').2
    have hlong : a ≤ length := hm.2.2
    nlinarith [mul_le_mul_of_nonneg_left (show a-t ≤ length by linarith) hD,
      mul_nonneg hD (sub_nonneg.mpr hLen)]

end
end ExtremalKerr.Radial.Entire
