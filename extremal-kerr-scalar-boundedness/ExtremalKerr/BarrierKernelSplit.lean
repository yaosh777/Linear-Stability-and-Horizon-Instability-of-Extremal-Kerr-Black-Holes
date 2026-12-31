import ExtremalKerr.DirichletBarrier
import ExtremalKerr.RadialGreen

/-! Splitting the outgoing Green kernel into a Dirichlet term and boundary data. -/

namespace ExtremalKerr.Radial.Entire.DirichletBasis
noncomputable section
open Complex Set

variable {V : ℝ → ℝ} {a b : ℝ} (D : DirichletBasis V a b)
  {q H dH G dG : ℝ → ℂ} (hq : ∀ t, q t = ((-V t:ℝ):ℂ))

include hq

theorem wr_left_endpoint {u du : ℝ → ℂ} (hu : Solves q u du) (y : ℝ) :
    wr (D.left y:ℂ) (D.dleft y:ℂ) (u y) (du y) = -u a := by
  have h := D.solvesLeft.cast hq
  rw [wronskian_constant h hu y a,wr,D.leftValue,D.leftSlope]
  simp

theorem wr_right_endpoint {u du : ℝ → ℂ} (hu : Solves q u du) (y : ℝ) :
    wr (u y) (du y) (D.right y:ℂ) (D.dright y:ℂ) = -u b := by
  have h := D.solvesRight.cast hq
  rw [wronskian_constant hu h y b,wr,D.rightValue,D.rightSlope]
  simp

theorem boundary_interpolation {u du : ℝ → ℂ} (hu : Solves q u du) (y : ℝ) :
    u y = (D.leftPoisson y:ℂ)*u a + (D.rightPoisson y:ℂ)*u b := by
  have hL := D.wr_left_endpoint hq hu y
  have hR := D.wr_right_endpoint hq hu y
  have hd := congrArg (fun x : ℝ => (x:ℂ)) (D.determinant y)
  unfold wr at hL hR
  push_cast at hd
  unfold leftPoisson rightPoisson
  push_cast
  field_simp [ofReal_ne_zero.mpr D.denom_pos.ne']
  linear_combination -(u y)*hd - (D.right y:ℂ)*hL - (D.left y:ℂ)*hR

theorem cross_from_right (hH : Solves q H dH) (hG : Solves q G dG) (z : ℝ) :
    H b*G z-H z*G b = -(D.right z:ℂ)*wr (H z) (dH z) (G z) (dG z) := by
  have h₁ := D.wr_right_endpoint hq hH z
  have h₂ := D.wr_right_endpoint hq hG z
  unfold wr at *
  linear_combination G z*h₁-H z*h₂

theorem cross_from_left (hH : Solves q H dH) (hG : Solves q G dG) (z : ℝ) :
    H z*G a-H a*G z = -(D.left z:ℂ)*wr (H z) (dH z) (G z) (dG z) := by
  have h₁ := D.wr_left_endpoint hq hH z
  have h₂ := D.wr_left_endpoint hq hG z
  unfold wr at *
  linear_combination H z*h₂-G z*h₁

theorem green_barrier_split (hH : Solves q H dH) (hG : Solves q G dG)
    {W : ℂ} (hW : W ≠ 0) (hconst : ∀ t, wr (H t) (dH t) (G t) (dG t) = W)
    {y z : ℝ} (hy : y ∈ Icc a b) :
    greenKernel H G W y z =
      -(if z ∈ Icc a b then (D.green y z:ℂ) else 0) +
      (D.leftPoisson y:ℂ)*greenKernel H G W a z +
      (D.rightPoisson y:ℂ)*greenKernel H G W b z := by
  classical
  by_cases hz : z ∈ Icc a b
  · rw [ite_eq_left hz,kernel_on_left hz.1,kernel_on_right hz.2]
    rcases le_total y z with hyz|hzy
    · rw [kernel_on_left hyz,D.boundary_interpolation hq hH y,green,min_eq_left hyz,max_eq_right hyz]
      have he := D.cross_from_right hq hH hG z
      rw [hconst] at he
      unfold leftPoisson rightPoisson
      push_cast
      field_simp [ofReal_ne_zero.mpr D.denom_pos.ne',hW]
      linear_combination (D.left y:ℂ)*he
    · rw [kernel_on_right hzy,D.boundary_interpolation hq hG y,green,min_eq_right hzy,max_eq_left hzy]
      have he := D.cross_from_left hq hH hG z
      rw [hconst] at he
      unfold leftPoisson rightPoisson
      push_cast
      field_simp [ofReal_ne_zero.mpr D.denom_pos.ne',hW]
      linear_combination (D.right y:ℂ)*he
  · rw [ite_eq_right hz,neg_zero,zero_add]
    rcases lt_or_ge z a with hza|hza
    · rw [kernel_on_right (hza.le.trans hy.1),kernel_on_right hza.le,
        kernel_on_right (hza.le.trans D.ordered.le),D.boundary_interpolation hq hG y]
      ring
    · have hzb : b ≤ z := le_of_not_ge (fun h => hz ⟨hza,h⟩)
      rw [kernel_on_left (hy.2.trans hzb),kernel_on_left (D.ordered.le.trans hzb),
        kernel_on_left hzb,D.boundary_interpolation hq hH y]
      ring

end
end ExtremalKerr.Radial.Entire.DirichletBasis
