import ExtremalKerr.NearTurningGeometry

/-! A matching point selected by its local wave number, including the small-scale case. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Filter Set

structure TurningMatch (Q : ℝ → ℝ) (length : ℝ) where
  point : ℝ
  scale : ℝ
  point_pos : 0 < point
  scale_ge : 1 ≤ scale
  value : Q point = scale^2
  location : (point ≤ 1 ∧ point*scale = 1) ∨ (1 ≤ point ∧ scale = 1 ∧ point ≤ length)

theorem turning_profile_eventual_large {f₀ c d : ℝ} (hcd : 0 < c+d) (R : ℝ) :
    ∀ᶠ t in atTop, R ≤ turningProfile f₀ c d t := by
  let A := (c+d)/2
  let B := f₀-d
  let C := (d-c)/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hform (t : ℝ) : turningProfile f₀ c d t = A*Real.exp t+B+C*Real.exp (-t) := by
    dsimp [turningProfile,A,B,C]
    rw [Real.sinh_eq,Real.cosh_eq]
    ring
  filter_upwards [eventually_ge_atTop (0:ℝ),
    Real.tendsto_exp_atTop.eventually_ge_atTop ((R+|B|+|C|)/A)] with t ht hLarge
  have hC : |C*Real.exp (-t)| ≤ |C| := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-t) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_of_le_one_right (abs_nonneg C) he
  have hl := (div_le_iff₀ hA).mp hLarge
  rw [hform]
  linarith [neg_le_abs B,(abs_le.mp hC).1]

theorem exists_turning_match {f₀ c d μ length : ℝ} (hμ : 0 ≤ μ) (hcd : 0 < c+d)
    (hLength : ∀ t ≥ 1, turningPotential f₀ c d μ t = 1 → t ≤ length) :
    Nonempty (TurningMatch (turningPotential f₀ c d μ) length) := by
  let Q := turningPotential f₀ c d μ
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr
    (fun t => (turning_potential_deriv f₀ c d μ t).continuousAt)
  by_cases hQ₁ : 1 ≤ Q 1
  · let F := fun t : ℝ => t^2*Q t
    have hFc : Continuous F := (continuous_id.pow 2).mul hQc
    have hF : (1:ℝ) ∈ Icc (F 0) (F 1) := by simp [F,hQ₁]
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hFc.continuousOn hF
    change a^2*Q a = 1 at he
    have ha' : 0 < a := lt_of_le_of_ne ha.1 (by
      intro hh
      subst a
      norm_num at he)
    let H := a⁻¹
    have hH : 1 ≤ H := (one_le_inv₀ ha').mpr ha.2
    have hval : Q a = H^2 := by
      dsimp [H]
      rw [inv_pow,← one_div,eq_div_iff (pow_ne_zero _ ha'.ne')]
      rwa [mul_comm]
    exact ⟨⟨a,H,ha',hH,hval,Or.inl ⟨ha.2,mul_inv_cancel₀ ha'.ne'⟩⟩⟩
  · obtain ⟨t,ht,hF⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (turning_profile_eventual_large (f₀ := f₀) hcd (μ+1))).exists
    have hQt : 1 ≤ Q t := by
      have hh := pow_le_pow_left₀ (show 0 ≤ μ+1 by positivity) hF 2
      dsimp [Q,turningPotential]
      nlinarith
    have hQ : (1:ℝ) ∈ Icc (Q 1) (Q t) := ⟨le_of_not_ge hQ₁,hQt⟩
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc ht hQc.continuousOn hQ
    exact ⟨⟨a,1,zero_lt_one.trans_le ha.1,le_rfl,by simpa only [one_pow] using he,
      Or.inr ⟨ha.1,rfl,hLength a ha.1 he⟩⟩⟩

namespace TurningMatch

theorem point_inverse_le {Q : ℝ → ℝ} {length : ℝ} (m : TurningMatch Q length) :
    m.scale⁻¹ ≤ m.point := by
  have h : 0 < m.scale := zero_lt_one.trans_le m.scale_ge
  rcases m.location with hm|hm
  · rw [← one_div]
    exact ((eq_div_iff h.ne').mpr hm.2 : m.point = 1/m.scale).ge
  · simpa only [hm.2.1,inv_one] using hm.1

theorem point_le_length {Q : ℝ → ℝ} {length : ℝ} (m : TurningMatch Q length) (hL : 1 ≤ length) :
    m.point ≤ length :=
  m.location.elim (fun h => h.1.trans hL) (fun h => h.2.2)

theorem coefficient_bounds {f₀ c d μ length : ℝ}
    (m : TurningMatch (turningPotential f₀ c d μ) length)
    (hμ : 0 ≤ μ) (hf : μ ≤ f₀) (hc : 0 ≤ c) (hcd : 0 ≤ c+d)
    (hfcd : c+max d 0 ≤ 8*f₀) :
    f₀*c ≤ 2*m.scale^3 ∧ f₀*max d 0 ≤ 2*m.scale^4 := by
  let H := m.scale
  let a := H⁻¹
  let Q := turningPotential f₀ c d μ
  have hH : 0 < H := zero_lt_one.trans_le m.scale_ge
  have ha : 0 < a := inv_pos.mpr hH
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ m.scale_ge
  have hM := turning_potential_monotone hμ hf hc hcd hfcd
  have hqa : Q a ≤ H^2 := (hM ha.le m.point_pos.le m.point_inverse_le).trans_eq m.value
  have hq₀ : 0 ≤ Q 0 := by
    simp only [Q,turningPotential,turningProfile,Real.sinh_zero,Real.cosh_zero,sub_self,mul_zero,add_zero]
    exact sub_nonneg.mpr (pow_le_pow_left₀ hμ hf 2)
  have h := (turning_near_potential hμ hf hc hcd hfcd ha.le ha₁).1
  change (Q 0+f₀*(c*a+max d 0*a^2))/2 ≤ Q a at h
  have h₁ : f₀*c*a ≤ 2*H^2 := by nlinarith [mul_nonneg (hμ.trans hf) (show 0 ≤ max d 0*a^2 by positivity)]
  have h₂ : f₀*max d 0*a^2 ≤ 2*H^2 := by nlinarith [mul_nonneg (hμ.trans hf) (mul_nonneg hc ha.le)]
  constructor
  · have hh := mul_le_mul_of_nonneg_right h₁ hH.le
    have he : a*H = 1 := inv_mul_cancel₀ hH.ne'
    rw [mul_assoc,he,mul_one] at hh
    nlinarith
  · have hh := mul_le_mul_of_nonneg_right h₂ (sq_nonneg H)
    have he : a^2*H^2 = 1 := by dsimp [a]; rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hH.ne')]
    rw [mul_assoc,he,mul_one] at hh
    nlinarith

theorem scale_le_at_turning {μ c d length : ℝ} (m : TurningMatch (turningPotential μ c d μ) length)
    (hμ : 0 ≤ μ) (hc : 0 ≤ c) (hcd : 0 ≤ c+d) (hfcd : c+max d 0 ≤ 8*μ) :
    m.scale ≤ 30*(1+μ) := by
  rcases m.location with hm|hm
  · have h := (turning_near_potential hμ le_rfl hc hcd hfcd m.point_pos.le hm.1).2.1
    simp only [turningPotential,turningProfile,Real.sinh_zero,Real.cosh_zero,sub_self,
      mul_zero,add_zero,zero_add] at h
    have hQ : turningPotential μ c d μ m.point ≤ 100*(μ*(c*m.point+max d 0*m.point^2)) := h
    have hpt : m.point^2 ≤ 1 :=
      (pow_le_pow_left₀ m.point_pos.le hm.1 2).trans_eq (one_pow _)
    have hh : c*m.point+max d 0*m.point^2 ≤ 8*μ :=
      (by nlinarith [mul_le_mul_of_nonneg_left hm.1 hc,
        mul_le_mul_of_nonneg_left hpt (le_max_right d 0)] : _ ≤ c+max d 0).trans hfcd
    have hq := m.value
    have hb : m.scale^2 ≤ (30*(1+μ))^2 := by nlinarith [mul_le_mul_of_nonneg_left hh hμ,sq_nonneg μ]
    have hsc : 0 ≤ m.scale := zero_le_one.trans m.scale_ge
    simpa only [abs_of_nonneg hsc,abs_of_nonneg (show 0 ≤ 30*(1+μ) by positivity)] using sq_le_sq.mp hb
  · rw [hm.2.1]
    linarith

end TurningMatch

end
end ExtremalKerr.Radial.Entire
