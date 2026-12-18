import ExtremalKerr.TurningTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Taylor-scale bounds for the scalar oscillatory potential near its turning point. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

theorem small_hyperbolic_bounds {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ≤ Real.sinh t ∧ Real.sinh t ≤ 3*t ∧
    t^2/2 ≤ Real.cosh t-1 ∧ Real.cosh t-1 ≤ 3*t^2 ∧
    Real.cosh t ≤ 3 ∧ t/3 ≤ 1-Real.exp (-t) ∧ 1-Real.exp (-t) ≤ t := by
  have hcosh (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : Real.cosh x ≤ 3 := by
    have h₁ := Real.exp_le_exp.mpr hx₁
    have h₂ := Real.exp_le_exp.mpr (show -x ≤ 1 by linarith)
    rw [Real.cosh_eq]
    linarith [Real.exp_one_lt_three]
  have hs₁ (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : Real.sinh x ≤ 3*x := by
    rcases hx₀.eq_or_lt with h|h
    · simp [← h]
    obtain ⟨u,hu,hder⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh h
      (fun y _ => (Real.hasDerivAt_sinh y).continuousAt.continuousWithinAt)
      (fun y _ => Real.hasDerivAt_sinh y)
    have hc := hcosh u hu.1.le (hu.2.le.trans hx₁)
    rw [hder,Real.sinh_zero,sub_zero,sub_zero] at hc
    exact (div_le_iff₀ h).mp hc
  have hc₁ : Real.cosh t-1 ≤ 3*t^2 := by
    rcases ht₀.eq_or_lt with h|h
    · simp [← h]
    obtain ⟨u,hu,hder⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh h
      (fun y _ => (Real.hasDerivAt_cosh y).continuousAt.continuousWithinAt)
      (fun y _ => Real.hasDerivAt_cosh y)
    have hs := (hs₁ u hu.1.le (hu.2.le.trans ht₁)).trans (show 3*u ≤ 3*t by linarith [hu.2])
    rw [hder,Real.cosh_zero,sub_zero] at hs
    have hh := (div_le_iff₀ h).mp hs
    nlinarith
  have hc₀ : t^2/2 ≤ Real.cosh t-1 := by
    have hr : 0 ≤ t/2 := by positivity
    have hs := Real.self_le_sinh_iff.mpr hr
    have hs₂ := pow_le_pow_left₀ hr hs 2
    rw [show t = 2*(t/2) by ring,Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (t/2)]
  have hexp : t/3 ≤ 1-Real.exp (-t) ∧ 1-Real.exp (-t) ≤ t := by
    rcases ht₀.eq_or_lt with h|h
    · simp [← h]
    have d (y : ℝ) : HasDerivAt (fun u : ℝ => 1-Real.exp (-u)) (Real.exp (-y)) y := by
      have hh := (hasDerivAt_const y (1:ℝ)).sub (Real.hasDerivAt_exp (-y) |>.comp y ((hasDerivAt_id y).neg))
      convert hh using 1
      · rfl
      · ring
    obtain ⟨u,hu,hder⟩ := exists_hasDerivAt_eq_slope (fun y => 1-Real.exp (-y))
      (fun y => Real.exp (-y)) h (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => d y)
    have hL : 1/3 ≤ Real.exp (-u) :=
      (by linarith [Real.exp_neg_one_gt_d9] : 1/3 ≤ Real.exp (-1)).trans
        (Real.exp_le_exp.mpr (by linarith [hu.2]))
    have hR : Real.exp (-u) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hu.1])
    rw [hder] at hL hR
    simp only [neg_zero,Real.exp_zero,sub_self,sub_zero] at hL hR
    exact ⟨by have hh := (le_div_iff₀ h).mp hL; linarith,
      by have hh := (div_le_iff₀ h).mp hR; linarith⟩
  exact ⟨Real.self_le_sinh_iff.mpr ht₀,hs₁ t ht₀ ht₁,hc₀,hc₁,hcosh t ht₀ ht₁,hexp⟩

theorem turning_near_geometry {f₀ c d t : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ c+d)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (c*t+max d 0*t^2)/3 ≤ turningProfile f₀ c d t-f₀ ∧
    turningProfile f₀ c d t-f₀ ≤ 3*(c*t+max d 0*t^2) ∧
    0 ≤ turningSlope c d t ∧ turningSlope c d t ≤ 3*(c+max d 0*t) ∧
    |turningCurvature c d t| ≤ 3*(c+max d 0) := by
  obtain ⟨hs₀,hs₁,hcos₀,hcos₁,hcos,he₀,he₁⟩ := small_hyperbolic_bounds ht₀ ht₁
  have hs : 0 ≤ Real.sinh t := ht₀.trans hs₀
  have hco : 0 < Real.cosh t := Real.cosh_pos _
  rcases le_or_gt 0 d with hd|hd
  · rw [max_eq_left hd]
    unfold turningProfile turningSlope turningCurvature
    have h₀' := mul_le_mul_of_nonneg_left hs₀ hc
    have h₁' := mul_le_mul_of_nonneg_left hcos₀ hd
    have h₂' := mul_le_mul_of_nonneg_left hs₁ hc
    have h₃' := mul_le_mul_of_nonneg_left hcos₁ hd
    have h₄' := mul_le_mul_of_nonneg_left hs₁ hd
    have h₅' := mul_le_mul_of_nonneg_left hcos hc
    have h₆' := mul_le_mul_of_nonneg_left hcos hd
    refine ⟨?_,?_,by positivity,?_,?_⟩
    · nlinarith [mul_nonneg hc ht₀,mul_nonneg hd (sq_nonneg t)]
    · linarith
    · linarith
    · rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left ht₁ hc]
  · rw [max_eq_right hd.le]
    let A := c+d
    let B := -d
    have ha : 0 ≤ A := hcd
    have hB : 0 ≤ B := neg_nonneg.mpr hd.le
    have hsum : A+B = c := by simp [A,B]
    have hg : turningProfile f₀ c d t-f₀ = A*Real.sinh t+B*(1-Real.exp (-t)) := by
      dsimp [turningProfile,A,B]
      rw [Real.cosh_eq,Real.sinh_eq]
      ring
    have hp : turningSlope c d t = A*Real.cosh t+B*Real.exp (-t) := by
      dsimp [turningSlope,A,B]
      rw [Real.cosh_eq,Real.sinh_eq]
      ring
    have hh : turningCurvature c d t = A*Real.sinh t-B*Real.exp (-t) := by
      dsimp [turningCurvature,A,B]
      rw [Real.cosh_eq,Real.sinh_eq]
      ring
    have he : Real.exp (-t) ≤ 1 := by linarith [he₀]
    have he' : Real.exp (-t) ≤ 3 := he.trans (by norm_num)
    have hu : Real.sinh t ≤ 3 := hs₁.trans (by linarith)
    rw [hg,hp,hh,← hsum]
    refine ⟨?_,?_,by positivity [Real.cosh_pos t],?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hs₀ hcd,mul_le_mul_of_nonneg_left he₀ hB,mul_nonneg hcd ht₀]
    · nlinarith [mul_le_mul_of_nonneg_left hs₁ hcd,mul_le_mul_of_nonneg_left he₁ hB,mul_nonneg hB ht₀]
    · simp only [zero_mul,add_zero]
      nlinarith [mul_le_mul_of_nonneg_left hcos hcd,mul_le_mul_of_nonneg_left he' hB]
    · have hs := abs_sub (A*Real.sinh t) (B*Real.exp (-t))
      rw [abs_of_nonneg (mul_nonneg ha (ht₀.trans hs₀)),abs_of_nonneg (mul_nonneg hB (Real.exp_nonneg _))] at hs
      simp only [add_zero]
      nlinarith [mul_le_mul_of_nonneg_left hu hcd,mul_le_mul_of_nonneg_left he' hB]

theorem turning_near_potential {f₀ c d μ t : ℝ} (hμ : 0 ≤ μ) (hf₀ : μ ≤ f₀)
    (hc : 0 ≤ c) (hcd : 0 ≤ c+d) (hfcd : c+max d 0 ≤ 8*f₀) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (turningPotential f₀ c d μ 0+f₀*(c*t+max d 0*t^2))/2 ≤ turningPotential f₀ c d μ t ∧
    turningPotential f₀ c d μ t ≤ 100*(turningPotential f₀ c d μ 0+f₀*(c*t+max d 0*t^2)) ∧
    0 ≤ turningPotentialSlope f₀ c d t ∧ turningPotentialSlope f₀ c d t ≤ 150*f₀*(c+max d 0*t) ∧
    |turningPotentialCurvature f₀ c d t| ≤ 400*f₀*(c+max d 0) := by
  let f := turningProfile f₀ c d t
  let p := turningSlope c d t
  let r := turningCurvature c d t
  let D := max d 0
  let P := c*t+D*t^2
  have hD : 0 ≤ D := le_max_right _ _
  have hP : 0 ≤ P := by positivity
  have hf₀' := hμ.trans hf₀
  have hsq := pow_le_pow_left₀ hμ hf₀ 2
  obtain ⟨hlo,hhi,hp,hp',hr⟩ := turning_near_geometry (f₀ := f₀) hc hcd ht₀ ht₁
  have hf : f₀ ≤ f := by change P/3 ≤ f-f₀ at hlo; linarith
  have hf' : 0 ≤ f := hf₀'.trans hf
  have hPbig : P ≤ 8*f₀ := by
    have ht₂ : t^2 ≤ 1 := (pow_le_pow_left₀ ht₀ ht₁ 2).trans_eq (one_pow _)
    dsimp [P]
    nlinarith [mul_le_mul_of_nonneg_left ht₁ hc,mul_le_mul_of_nonneg_left ht₂ hD]
  have hfb : f ≤ 25*f₀ := by change f-f₀ ≤ 3*P at hhi; linarith
  have hpbig : p ≤ 24*f₀ := by
    change p ≤ 3*(c+D*t) at hp'
    nlinarith [mul_le_mul_of_nonneg_left ht₁ hD]
  have hP' : 0 ≤ c+D*t := by positivity
  have hd' : 0 ≤ c+D := add_nonneg hc hD
  have hpt : c+D*t ≤ c+D := by nlinarith [mul_le_mul_of_nonneg_left ht₁ hD]
  simp only [turningPotential,turningProfile,Real.sinh_zero,Real.cosh_zero,sub_self,mul_zero,add_zero]
  change (f₀^2-μ^2+f₀*P)/2 ≤ f^2-μ^2 ∧ f^2-μ^2 ≤ 100*(f₀^2-μ^2+f₀*P) ∧
    0 ≤ 2*f*p ∧ 2*f*p ≤ 150*f₀*(c+D*t) ∧ |2*p^2+2*f*r| ≤ 400*f₀*(c+D)
  refine ⟨?_,?_,by positivity,?_,?_⟩
  · change P/3 ≤ f-f₀ at hlo
    have hh := mul_le_mul hlo (show 2*f₀ ≤ f+f₀ by linarith) (by positivity) (by positivity)
    nlinarith [mul_nonneg hf₀' hP]
  · change f-f₀ ≤ 3*P at hhi
    have hh := mul_le_mul hhi (show f+f₀ ≤ 26*f₀ by linarith) (by positivity [show 0 ≤ f-f₀ by linarith]) (by positivity)
    nlinarith [mul_nonneg hf₀' hP]
  · have hh := mul_le_mul hfb hp' (show 0 ≤ p from hp) (by positivity)
    nlinarith
  · have hh := abs_add_le (2*p^2) (2*f*r)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*p^2),abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*f)] at hh
    have hp₁ : p ≤ 3*(c+D) := hp'.trans (mul_le_mul_of_nonneg_left hpt (by norm_num))
    have hp₂ := mul_le_mul hpbig hp₁ (show 0 ≤ p from hp) (by positivity)
    have hr₁ := mul_le_mul hfb hr (abs_nonneg r) (by positivity)
    nlinarith [mul_nonneg hf₀' hd']

theorem turning_potential_monotone {f₀ c d μ : ℝ} (hμ : 0 ≤ μ) (hf₀ : μ ≤ f₀)
    (hc : 0 ≤ c) (hcd : 0 ≤ c+d) (hfcd : c+max d 0 ≤ 8*f₀) :
    MonotoneOn (turningPotential f₀ c d μ) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (turning_potential_deriv f₀ c d μ t).continuousAt.continuousWithinAt)
    (fun t _ => (turning_potential_deriv f₀ c d μ t).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(turning_potential_deriv f₀ c d μ t).deriv]
  rcases le_total t 1 with h|h
  · exact (turning_near_potential hμ hf₀ hc hcd hfcd (interior_subset ht) h).2.2.1
  · exact (turning_outward_potential hμ hf₀ hc hcd h).1

end
end ExtremalKerr.Radial.Entire
