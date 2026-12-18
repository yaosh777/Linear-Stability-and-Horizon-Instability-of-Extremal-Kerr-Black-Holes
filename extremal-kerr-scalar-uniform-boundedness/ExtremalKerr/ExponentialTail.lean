import ExtremalKerr.OscillatoryTail

/-! Uniform far-zone energy for the exponential profile of either Kerr end. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set Filter
open scoped Topology

def expProfile (A B C y : ℝ) := A*Real.exp y+B+C*Real.exp (-y)

def expSlope (A C y : ℝ) := A*Real.exp y-C*Real.exp (-y)

theorem exp_profile_deriv (A B C y : ℝ) :
    HasDerivAt (expProfile A B C) (expSlope A C y) y := by
  have h := (((Real.hasDerivAt_exp y).const_mul A).add_const B).add
    (((hasDerivAt_id y).neg.exp).const_mul C)
  apply h.congr_deriv
  change A*Real.exp y + C*(Real.exp (-y)*(-1)) = expSlope A C y
  unfold expSlope
  ring

theorem exp_slope_deriv (A B C y : ℝ) :
    HasDerivAt (expSlope A C) (expProfile A B C y-B) y := by
  have h := ((Real.hasDerivAt_exp y).const_mul A).sub
    (((hasDerivAt_id y).neg.exp).const_mul C)
  apply h.congr_deriv
  change A*Real.exp y - C*(Real.exp (-y)*(-1)) = expProfile A B C y-B
  unfold expProfile
  ring

theorem exp_slope_square (A B C y : ℝ) :
    expSlope A C y ^ 2 = (expProfile A B C y-B)^2-4*A*C := by
  have he : Real.exp y*Real.exp (-y) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold expSlope expProfile
  linear_combination -4*A*C*he

def expWaveNumber (A B C μ y : ℝ) := Real.sqrt (expProfile A B C y^2-μ^2)

def expCorrection (A B C μ y : ℝ) :=
  expProfile A B C y*expSlope A C y/(2*(expProfile A B C y^2-μ^2))

def expCorrectionDeriv (A B C μ y : ℝ) :=
  (expSlope A C y^2+expProfile A B C y*(expProfile A B C y-B))/
      (2*(expProfile A B C y^2-μ^2)) -
    (expProfile A B C y*expSlope A C y)^2/(expProfile A B C y^2-μ^2)^2

theorem exp_coefficients {A B C μ : ℝ} (hA : 0 < A) (hC : C < 0) (hμ : 12 ≤ μ)
    (hB : |B| ≤ 2*μ) (hAC : -4*A*C ≤ 2*μ^2)
    {y : ℝ} (hy : 5*μ ≤ expProfile A B C y) :
    let F := expProfile A B C
    let D := expSlope A C
    let p := expWaveNumber A B C μ
    let s := expCorrection A B C μ
    let d := expCorrectionDeriv A B C μ
    (F y)^2-μ^2 = p y ^ 2 ∧ F y/2 ≤ p y ∧ p y ≤ F y ∧
    |s y| ≤ 2 ∧ HasDerivAt p (2*p y*s y) y ∧ HasDerivAt s (d y) y ∧
    |d y-s y^2|/p y ≤ -( -(128*D y)/(F y)^2 ) := by
  dsimp only
  let F := expProfile A B C y
  let D := expSlope A C y
  let Q := F^2-μ^2
  let p := expWaveNumber A B C μ y
  let s := expCorrection A B C μ y
  let d := expCorrectionDeriv A B C μ y
  change Q = p^2 ∧ F/2 ≤ p ∧ p ≤ F ∧ |s| ≤ 2 ∧
    HasDerivAt (expWaveNumber A B C μ) (2*p*s) y ∧
    HasDerivAt (expCorrection A B C μ) d y ∧ |d-s^2|/p ≤ -(-(128*D)/F^2)
  change 5*μ ≤ F at hy
  have hF : 0 < F := by linarith
  have hQ : F^2/2 ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (show 0 ≤ F-5*μ by linarith) (show 0 ≤ F+5*μ by linarith),sq_nonneg μ]
  have hQ' : 0 < Q := (by positivity : 0 < F^2/2).trans_le hQ
  have hp : p^2 = Q := Real.sq_sqrt hQ'.le
  have hp' : 0 < p := Real.sqrt_pos.mpr hQ'
  have hpL : F/2 ≤ p := by
    have hh : (F/2)^2 ≤ p^2 := by rw [hp]; linarith
    simpa [abs_of_pos hF,abs_of_pos hp',abs_of_pos (half_pos hF)] using sq_le_sq.mp hh
  have hpR : p ≤ F := by
    have hh : p^2 ≤ F^2 := by rw [hp]; dsimp [Q]; linarith [sq_nonneg μ]
    simpa [abs_of_pos hF,abs_of_pos hp'] using sq_le_sq.mp hh
  have hdb := abs_le.mp hB
  have hfb : F/2 ≤ F-B := by linarith [hdb.2]
  have hfbR : F-B ≤ 3*F/2 := by linarith [hdb.1]
  have hD : 0 < D := by
    unfold D expSlope
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hC (Real.exp_pos _)).trans
      (mul_pos hA (Real.exp_pos _)))
  have hDs : D^2 = (F-B)^2-4*A*C := exp_slope_square A B C y
  have hgap : 0 ≤ -4*A*C := mul_nonneg_of_nonpos_of_nonpos (by linarith) hC.le
  have hDL : F/2 ≤ D := by
    have h1 := pow_le_pow_left₀ (half_pos hF).le hfb 2
    have h2 : (F/2)^2 ≤ D^2 := by linarith
    simpa [abs_of_pos hD,abs_of_pos (half_pos hF)] using sq_le_sq.mp h2
  have hDR : D ≤ 2*F := by
    have h1 := pow_le_pow_left₀ ((half_pos hF).le.trans hfb) hfbR 2
    have h2 : D^2 ≤ (2*F)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ F-5*μ by linarith) (show 0 ≤ F+5*μ by linarith)]
    simpa [abs_of_pos hD, abs_of_pos (show 0 < 2*F by positivity)] using sq_le_sq.mp h2
  have hFD : F*D ≤ 2*F^2 := by nlinarith [mul_le_mul_of_nonneg_left hDR hF.le]
  have hss : s = F*D/(2*Q) := rfl
  have hs' : 0 ≤ s := by rw [hss]; positivity
  have hs : |s| ≤ 2 := by
    rw [abs_of_nonneg hs',hss,div_le_iff₀ (by positivity : 0 < 2*Q)]
    linarith
  have hFder := exp_profile_deriv A B C y
  have hDder := exp_slope_deriv A B C y
  have hQder : HasDerivAt (fun t => expProfile A B C t^2-μ^2) (2*F*D) y := by
    convert (hFder.pow 2).sub_const (μ^2) using 1
    simp [F,D]
  have hP : HasDerivAt (expWaveNumber A B C μ) (2*p*s) y := by
    have h := hQder.sqrt hQ'.ne'
    apply h.congr_deriv
    change (2*F*D)/(2*p) = 2*p*s
    rw [hss,← hp]
    field_simp [hp'.ne']
  have hS : HasDerivAt (expCorrection A B C μ) d y := by
    have h := (hFder.mul hDder).div (hQder.const_mul 2) (by
      change 2*Q ≠ 0; positivity)
    apply h.congr_deriv
    change ((D*D+F*(F-B))*(2*Q)-F*D*(2*(2*F*D)))/(2*Q)^2 = d
    change _ = (D^2+F*(F-B))/(2*Q) - (F*D)^2/Q^2
    field_simp [hQ'.ne']
  have h1 : 0 ≤ (D^2+F*(F-B))/(2*Q) := by
    apply div_nonneg _ (by positivity)
    exact add_nonneg (sq_nonneg _) (mul_nonneg hF.le ((half_pos hF).le.trans hfb))
  have h2 : (D^2+F*(F-B))/(2*Q) ≤ 6 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*Q)).mpr
    nlinarith [pow_le_pow_left₀ hD.le hDR 2,mul_le_mul_of_nonneg_left hfbR hF.le]
  have h3 : (F*D)^2/Q^2 ≤ 16 := by
    rw [← div_pow]
    have hle : F*D/Q ≤ 4 := (div_le_iff₀ hQ').mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (by norm_num)
  have hd : |d| ≤ 22 := by
    change |(D^2+F*(F-B))/(2*Q)-(F*D)^2/Q^2| ≤ 22
    exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ (F*D)^2/Q^2 by positivity]⟩
  have hr : |d-s^2| ≤ 26 := by
    have hh := abs_sub d (s^2)
    rw [abs_of_nonneg (sq_nonneg s)] at hh
    have hssq : s^2 ≤ 2^2 := sq_le_sq.mpr (by simpa only [abs_of_pos (by norm_num : 0 < (2:ℝ))] using hs)
    linarith
  refine ⟨hp.symm,hpL,hpR,hs,hP,hS,?_⟩
  apply (div_le_iff₀ hp').mpr
  rw [neg_div,neg_neg,div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hF)).mpr
  have hprod := mul_le_mul hDL hpL (half_pos hF).le hD.le
  have hrr := mul_le_mul_of_nonneg_right hr (sq_nonneg F)
  nlinarith

end
end ExtremalKerr.Radial.Entire
