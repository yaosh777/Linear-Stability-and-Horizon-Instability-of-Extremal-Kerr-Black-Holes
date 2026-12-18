import ExtremalKerr.TurningGeometry

/-! The real weighted Green estimate follows from estimates on oscillatory pairs. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex

def profilePotential (A b C μ : ℝ) (Y : ℂ) :=
  ((A:ℂ)*exp Y+(b:ℂ)+(C:ℂ)*exp (-Y))^2-(μ:ℂ)^2

theorem profile_potential_on_axis (A b C μ y : ℝ) :
    profilePotential A b C μ (y:ℂ) = ((expProfile A b C y^2-μ^2:ℝ):ℂ) := by
  unfold profilePotential expProfile
  push_cast
  rfl

theorem weighted_kernel_from_oscillatory {A b C μ : ℝ} (hA : 0 < A) (hC : C ≠ 0)
    (hb : 0 ≤ b) (hμ : 0 < μ) (hn : C < 0 → b ≤ 2*μ ∧ 4*A*|C| ≤ 2*μ^2)
    {H dH G dG : ℝ → ℂ}
    (hH : Solves (fun t => ((expProfile A b C t^2-μ^2:ℝ):ℂ)) H dH)
    (hG : Solves (fun t => ((expProfile A b C t^2-μ^2:ℝ):ℂ)) G dG)
    {W : ℂ} (hW : W ≠ 0) (hconst : ∀ t, wr (H t) (dH t) (G t) (dG t) = W)
    {E : ℝ} (hE : 0 ≤ E)
    (hOut : ∀ y x, μ ≤ |expProfile A b C y| → μ ≤ |expProfile A b C x| →
      Real.sqrt (1+radialWeight A C y)*‖greenKernel H G W y x‖ ≤ E*barrierLogFactor A C μ^2)
    (y x : ℝ) :
    (1+Real.sqrt (radialWeight A C y)+Real.sqrt (radialWeight A C x))*‖greenKernel H G W y x‖ ≤
      3*(7*dirichletWeightConstant+(2+4*poissonWeightConstant)*E)*barrierLogFactor A C μ^2 := by
  rcases profile_turning_partition hA hC hb hμ with hAll|⟨a,z,haz,hI,hExt,hEnds⟩
  · let B := radialWeight A C
    let K := greenKernel H G W
    let L := barrierLogFactor A C μ
    let P := 7*dirichletWeightConstant+(2+4*poissonWeightConstant)*E
    have hsym : K x y = K y x := by dsimp [K,greenKernel]; rw [min_comm,max_comm]
    have hObs := hOut y x (hAll y) (hAll x)
    have hSrc := hOut x y (hAll x) (hAll y)
    change Real.sqrt (1+B x)*‖K x y‖ ≤ E*L^2 at hSrc
    rw [hsym] at hSrc
    have hB₀ : 0 ≤ B y := (radial_weight_pos hA).le
    have hObs₁ : 1 ≤ Real.sqrt (1+B y) := Real.sqrt_one.ge.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right hB₀))
    have hObs₂ : Real.sqrt (B y) ≤ Real.sqrt (1+B y) := Real.sqrt_le_sqrt (by linarith)
    have hSrc₂ : Real.sqrt (B x) ≤ Real.sqrt (1+B x) := Real.sqrt_le_sqrt (by linarith)
    have hPE : E ≤ P := by
      dsimp [P]
      linarith [dirichlet_weight_constant_pos,mul_nonneg poisson_weight_constant_pos.le hE]
    change (1+Real.sqrt (B y)+Real.sqrt (B x))*‖K y x‖ ≤ 3*P*L^2
    calc
      _ ≤ (Real.sqrt (1+B y)+Real.sqrt (1+B y)+Real.sqrt (1+B x))*‖K y x‖ :=
        mul_le_mul_of_nonneg_right (add_le_add (add_le_add hObs₁ hObs₂) hSrc₂) (norm_nonneg _)
      _ ≤ 3*E*L^2 := by
        change Real.sqrt (1+B y)*‖K y x‖ ≤ E*L^2 at hObs
        linarith only [hObs,hSrc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
  · have hHol : Differentiable ℂ (profilePotential A b C μ) := by unfold profilePotential; fun_prop
    have hQ := profile_potential_on_axis A b C μ
    have hhH : Solves (fun t : ℝ => profilePotential A b C μ t) H dH := by simpa only [hQ] using hH
    have hhG : Solves (fun t : ℝ => profilePotential A b C μ t) G dG := by simpa only [hQ] using hG
    exact weighted_kernel_across_barrier hA hC hb hμ hn haz hI hEnds hHol hQ hhH hhG hW hconst
      hE (fun y x hy hx => hOut y x (hExt y hy) (hExt x hx)) y x

end
end ExtremalKerr.Radial.Entire
