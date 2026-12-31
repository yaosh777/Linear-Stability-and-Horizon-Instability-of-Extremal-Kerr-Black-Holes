import ExtremalKerr.AllowedTailEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Uniform coefficient estimates on the outward part of an oscillatory region. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Filter

def turningProfile (f₀ c d t : ℝ) := f₀+c*Real.sinh t+d*(Real.cosh t-1)
def turningSlope (c d t : ℝ) := c*Real.cosh t+d*Real.sinh t
def turningCurvature (c d t : ℝ) := c*Real.sinh t+d*Real.cosh t

theorem turning_profile_deriv (f₀ c d t : ℝ) :
    HasDerivAt (turningProfile f₀ c d) (turningSlope c d t) t := by
  have h := (((Real.hasDerivAt_sinh t).const_mul c).const_add f₀).add
    (((Real.hasDerivAt_cosh t).sub_const 1).const_mul d)
  exact h

theorem turning_slope_deriv (c d t : ℝ) :
    HasDerivAt (turningSlope c d) (turningCurvature c d t) t :=
  ((Real.hasDerivAt_cosh t).const_mul c).add ((Real.hasDerivAt_sinh t).const_mul d)

theorem turning_outward_geometry {f₀ c d t : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ c+d) (ht : 1 ≤ t) :
    f₀ ≤ turningProfile f₀ c d t ∧ 0 ≤ turningSlope c d t ∧
    turningSlope c d t ≤ 3*(turningProfile f₀ c d t-f₀) ∧
    |turningCurvature c d t| ≤ 2*turningSlope c d t := by
  have hE : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hE₀ := Real.exp_pos t
  have hE' : Real.exp (-t) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hE
  have hh₁ : Real.sinh t ≤ Real.cosh t := by
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  have hh₂ : Real.cosh t ≤ 2*Real.sinh t := by
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith
  have hh₃ : Real.sinh t ≤ 3*(Real.cosh t-1) := by
    rw [Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
    apply (mul_le_mul_iff_right₀ hE₀).mp
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ Real.exp t-1 by linarith) (show 0 ≤ Real.exp t-2 by linarith)]
  have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr (by linarith)
  have hcos : 0 ≤ Real.cosh t-1 := sub_nonneg.mpr (Real.one_le_cosh _)
  unfold turningProfile turningSlope turningCurvature
  rcases le_or_gt 0 d with hd|hd
  · have hm : 0 ≤ c*Real.cosh t+d*Real.sinh t := by positivity [Real.cosh_pos t]
    refine ⟨?_,hm,?_,?_⟩
    · linarith [mul_nonneg hc hs,mul_nonneg hd hcos]
    · have h₁ := mul_le_mul_of_nonneg_left hh₂ hc
      have h₂ := mul_le_mul_of_nonneg_left hh₃ hd
      nlinarith [mul_nonneg hc hs]
    · have hn : 0 ≤ c*Real.sinh t+d*Real.cosh t := by positivity [Real.cosh_pos t]
      rw [abs_of_nonneg hn]
      nlinarith [mul_le_mul_of_nonneg_left hh₁ hc,mul_le_mul_of_nonneg_left hh₂ hd,
        mul_nonneg hc (Real.cosh_pos t).le]
  · let a := c+d
    let B := -d
    have ha : 0 ≤ a := hcd
    have hB : 0 < B := neg_pos.mpr hd
    have hg : f₀+c*Real.sinh t+d*(Real.cosh t-1)-f₀ =
        a*Real.sinh t+B*(1-Real.exp (-t)) := by
      dsimp [a,B]
      rw [Real.cosh_eq,Real.sinh_eq]
      ring
    have hD : c*Real.cosh t+d*Real.sinh t = a*Real.cosh t+B*Real.exp (-t) := by
      dsimp [a,B]
      rw [Real.cosh_eq,Real.sinh_eq]
      ring
    have hDD : c*Real.sinh t+d*Real.cosh t = a*Real.sinh t-B*Real.exp (-t) := by
      dsimp [a,B]
      rw [Real.cosh_eq,Real.sinh_eq]
      ring
    have hX : 0 ≤ a*Real.cosh t+B*Real.exp (-t) := by positivity [Real.cosh_pos t]
    refine ⟨?_,?_,?_,?_⟩
    · linarith [mul_nonneg ha hs,mul_nonneg hB.le (show 0 ≤ 1-Real.exp (-t) by linarith)]
    · rwa [hD]
    · rw [hD,hg]
      nlinarith [mul_le_mul_of_nonneg_left hh₂ ha,
        mul_le_mul_of_nonneg_left (show Real.exp (-t) ≤ 1-Real.exp (-t) by linarith) hB.le,
        mul_nonneg ha hs,mul_nonneg hB.le (show 0 ≤ 1-Real.exp (-t) by linarith)]
    · rw [hDD,hD]
      have h := abs_sub (a*Real.sinh t) (B*Real.exp (-t))
      rw [abs_of_nonneg (mul_nonneg ha hs),abs_of_nonneg (by positivity : 0 ≤ B*Real.exp (-t))] at h
      nlinarith [mul_le_mul_of_nonneg_left hh₁ ha]

def turningPotential (f₀ c d μ t : ℝ) := turningProfile f₀ c d t^2-μ^2
def turningPotentialSlope (f₀ c d t : ℝ) := 2*turningProfile f₀ c d t*turningSlope c d t
def turningPotentialCurvature (f₀ c d t : ℝ) :=
  2*turningSlope c d t^2+2*turningProfile f₀ c d t*turningCurvature c d t

theorem turning_potential_deriv (f₀ c d μ t : ℝ) :
    HasDerivAt (turningPotential f₀ c d μ) (turningPotentialSlope f₀ c d t) t := by
  apply (((turning_profile_deriv f₀ c d t).pow 2).sub_const (μ^2)).congr_deriv
  simp [turningPotentialSlope]

theorem turning_potential_slope_deriv (f₀ c d t : ℝ) :
    HasDerivAt (turningPotentialSlope f₀ c d) (turningPotentialCurvature f₀ c d t) t := by
  apply (((turning_profile_deriv f₀ c d t).const_mul 2).mul (turning_slope_deriv c d t)).congr_deriv
  unfold turningPotentialCurvature
  ring

theorem turning_outward_potential {f₀ c d μ t : ℝ} (hμ : 0 ≤ μ) (hf : μ ≤ f₀)
    (hc : 0 ≤ c) (hcd : 0 ≤ c+d) (ht : 1 ≤ t) :
    0 ≤ turningPotentialSlope f₀ c d t ∧
    turningPotentialSlope f₀ c d t ≤ 8*turningPotential f₀ c d μ t ∧
    |turningPotentialCurvature f₀ c d t| ≤ 8*turningPotentialSlope f₀ c d t := by
  let f := turningProfile f₀ c d t
  let g := turningSlope c d t
  let h := turningCurvature c d t
  obtain ⟨hf₀,hg,hbound,hcurv⟩ := turning_outward_geometry (f₀ := f₀) hc hcd ht
  have hfp : 0 ≤ f := hμ.trans (hf.trans hf₀)
  have hf₀p : 0 ≤ f₀ := hμ.trans hf
  have hfg : f*(f-f₀) ≤ f^2-μ^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show f₀ ≤ f from hf₀) hf₀p,
      pow_le_pow_left₀ hμ hf 2]
  have hgf : g ≤ 3*f := by change g ≤ 3*(f-f₀) at hbound; linarith
  change 0 ≤ 2*f*g ∧ 2*f*g ≤ 8*(f^2-μ^2) ∧ |2*g^2+2*f*h| ≤ 8*(2*f*g)
  refine ⟨by positivity,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hbound hfp
    change f*g ≤ f*(3*(f-f₀)) at hh
    nlinarith [mul_nonneg hfp (show 0 ≤ f-f₀ by linarith)]
  · have he := abs_add_le (2*g^2) (2*f*h)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*g^2),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*f)] at he
    have h₁ := mul_le_mul_of_nonneg_right hgf (show 0 ≤ g from hg)
    have h₂ := mul_le_mul_of_nonneg_left (show |h| ≤ 2*g from hcurv) hfp
    nlinarith [mul_nonneg hfp (show 0 ≤ g from hg)]

theorem turning_outward_energy {f₀ c d μ a E : ℝ} (hμ : 0 ≤ μ) (hf : μ ≤ f₀)
    (hc : 0 ≤ c) (hcd : 0 ≤ c+d) (ha : 1 ≤ a)
    (hQ : ∀ t ≥ a, 0 < turningPotential f₀ c d μ t)
    {w v : ℝ → ℂ} (hw : Solves (fun t => (turningPotential f₀ c d μ t:ℂ)) w v)
    (hfar : ∀ᶠ t in atTop,
      tailEnergy (fun t => Real.sqrt (turningPotential f₀ c d μ t))
        (fun t => turningPotentialSlope f₀ c d t/(4*turningPotential f₀ c d μ t)) w v t ≤ E) :
    tailEnergy (fun t => Real.sqrt (turningPotential f₀ c d μ t))
      (fun t => turningPotentialSlope f₀ c d t/(4*turningPotential f₀ c d μ t)) w v a ≤
      E*Real.exp (16/Real.sqrt (turningPotential f₀ c d μ a)) := by
  have hB t (ht : a ≤ t) := turning_outward_potential hμ hf hc hcd (ha.trans ht)
  have hb := monotone_oscillatory_energy hw (K := 8) (by norm_num) hQ (fun _ _ => rfl)
    (fun t _ => turning_potential_deriv _ _ _ _ t)
    (fun t _ => turning_potential_slope_deriv _ _ _ t)
    (fun t ht => (hB t ht).1) (fun t ht => (hB t ht).2.1)
    (fun t ht => (hB t ht).2.2) hfar
  convert hb using 1
  norm_num

end
end ExtremalKerr.Radial.Entire
