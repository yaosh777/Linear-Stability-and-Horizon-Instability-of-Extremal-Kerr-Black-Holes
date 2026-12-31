import ExtremalKerr.RayHeight
import ExtremalKerr.CurrentEnds

/-! Signed currents and the Kerr flux density on the common ray. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex
open scoped ComplexConjugate

def rayQ (M m E S : ℝ) (ζ : ℂ) (y : ℝ) :=
  logQ M m E S ζ (line (angle ζ (kappa M m ζ)) y)

def currentRate (γ : ℂ) (q w v : ℝ → ℂ) (y : ℝ) :=
  γ.im*‖v y‖^2 - (γ*q y).im*‖w y‖^2

theorem has_currentRate {q w v : ℝ → ℂ} (hf : Solves q w v) (γ : ℂ) (y : ℝ) :
    HasDerivAt (fun t => current γ (w t) (v t)) (currentRate γ q w v y) y := by
  simpa only [currentRate,normSq_eq_norm_sq] using current_deriv hf γ y

theorem phase_mean_sq (ζ κ : ℂ) :
    Radial.phase (meanAngle ζ κ)^2 = Radial.phase ζ.arg * Radial.phase κ.arg := by
  rw [sq,← phase_add,← phase_add]
  congr 1
  unfold meanAngle
  ring

theorem rayQ_im (M m E S : ℝ) (ζ : ℂ) (y : ℝ) :
    let κ := kappa M m ζ
    let a := rayA ζ κ y
    (conj (Radial.phase ζ.arg)*rayQ M m E S ζ y).im =
      a^2*Real.sin κ.arg + 4*M*‖ζ‖*a*height ζ κ +
        ((4-S)*M^2*‖ζ‖^2+E+1/4)*Real.sin ζ.arg := by
  unfold rayQ
  rw [logQ_along,potential_along,ray_identity _ _ _ _ _ _ (phase_unit _) (phase_mean_sq _ _)]
  simp only [height,Radial.phase,exp_ofReal_mul_I_im]

theorem ray_density (M m E S : ℝ) (ζ : ℂ) (w v : ℝ → ℂ) (y : ℝ) :
    let κ := kappa M m ζ
    let a := rayA ζ κ y
    (-currentRate (conj (Radial.phase ζ.arg)) (rayQ M m E S ζ) w v y) =
      Real.sin ζ.arg*‖v y‖^2 +
      (a^2*Real.sin κ.arg+4*M*‖ζ‖*a*height ζ κ +
        ((4-S)*M^2*‖ζ‖^2+E+1/4)*Real.sin ζ.arg)*‖w y‖^2 := by
  unfold currentRate
  rw [rayQ_im,conj_im,Radial.phase,exp_ofReal_mul_I_im]
  ring

theorem real_current_rate (q w v : ℝ → ℂ) (y : ℝ) :
    currentRate (-I) q w v y = -‖v y‖^2+(q y).re*‖w y‖^2 := by
  unfold currentRate
  simp only [neg_im,I_im,neg_re,I_re,mul_im,neg_zero,zero_mul,neg_one_mul,zero_add]
  ring

theorem rayQ_re (M m E S : ℝ) (ζ : ℂ) (y : ℝ) :
    let κ := kappa M m ζ
    let a := rayA ζ κ y
    rayQ M m E S ζ y =
      Radial.phase (2*meanAngle ζ κ)*(a:ℂ)^2 +
        4*M*ζ*(a:ℂ)*Radial.phase (meanAngle ζ κ) +
        (4-S)*M^2*ζ^2+2*M*m*ζ-E-1/4 := by
  let U := Radial.phase (meanAngle ζ (kappa M m ζ))
  let a := rayA ζ (kappa M m ζ) y
  have hU : Radial.phase (2*meanAngle ζ (kappa M m ζ)) = U^2 := by
    unfold U
    rw [two_mul,phase_add,sq]
  unfold rayQ
  rw [logQ_along,potential_along]
  change rayPotential M m E S ‖ζ‖ a (Radial.phase ζ.arg) U = _
  rw [hU]
  unfold rayPotential
  rw [polar]
  unfold angularValue
  ring

end
end ExtremalKerr.Radial.Entire
