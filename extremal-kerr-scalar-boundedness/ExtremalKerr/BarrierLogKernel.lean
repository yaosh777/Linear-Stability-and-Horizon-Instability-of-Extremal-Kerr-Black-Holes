import ExtremalKerr.WeightedBarrierKernel

/-! Extending the real weighted Green estimate across both turning points. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set

def barrierLogFactor (A C μ : ℝ) := 1+Real.log (1+μ/Real.sqrt (A*|C|))

theorem barrier_log_factor_ge_one {A C μ : ℝ} (hA : 0 < A) (hC : C ≠ 0) (hμ : 0 ≤ μ) :
    1 ≤ barrierLogFactor A C μ := by
  unfold barrierLogFactor
  exact le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem profile_barrier_length {A b C μ a z : ℝ} (hA : 0 < A) (hC : C ≠ 0)
    (hb : 0 ≤ b) (hμ : 0 < μ) (hn : C < 0 → b ≤ 2*μ ∧ 4*A*|C| ≤ 2*μ^2)
    (ha : |expProfile A b C a| ≤ μ) (hz : |expProfile A b C z| ≤ μ) :
    1+(z-a) ≤ 7*barrierLogFactor A C μ := by
  have hB (y : ℝ) (hy : |expProfile A b C y| ≤ μ) : radialWeight A C y ≤ 4*μ := by
    rcases lt_or_ge C 0 with hc|hc
    · exact radial_weight_le_four_height hμ hb (hn hc).1 (hn hc).2 hy
    · have he : radialWeight A C y = expProfile A b C y-b := by
        simp only [radialWeight,expProfile,abs_of_nonneg hc]
        ring
      rw [he]
      linarith [(abs_le.mp hy).2]
  have hWidth := radial_weight_width hA hC (by positivity : 0 < 4*μ) (hB a ha) (hB z hz)
  let k := Real.sqrt (A*|C|)
  have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos hA (abs_pos.mpr hC))
  have ht : 0 < μ/k := div_pos hμ hk
  have hl₁ : Real.log (μ/k) ≤ Real.log (1+μ/k) := Real.log_le_log ht (by linarith)
  have hl₂ : Real.log (4:ℝ) ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (show 0 < (4:ℝ) by norm_num)]
  have hn₀ : 0 ≤ Real.log (1+μ/k) := Real.log_nonneg (by linarith)
  change z-a ≤ 2*Real.log (4*μ/k) at hWidth
  rw [mul_div_assoc,Real.log_mul (by norm_num) ht.ne'] at hWidth
  change _ ≤ 7*(1+Real.log (1+μ/k))
  linarith

theorem weighted_kernel_across_barrier {A b C μ a z : ℝ} (hA : 0 < A) (hC : C ≠ 0)
    (hb : 0 ≤ b) (hμ : 0 < μ) (hn : C < 0 → b ≤ 2*μ ∧ 4*A*|C| ≤ 2*μ^2)
    (haz : a < z) (hProfile : ∀ t ∈ Icc a z, |expProfile A b C t| ≤ μ)
    (hEnds : 0 ≤ C → expProfile A b C a = μ ∧ expProfile A b C z = μ)
    {Q : ℂ → ℂ} (hHol : Differentiable ℂ Q)
    (hQ : ∀ t : ℝ, Q t = ((expProfile A b C t^2-μ^2:ℝ):ℂ))
    {H dH G dG : ℝ → ℂ} (hH : Solves (fun t => Q t) H dH) (hG : Solves (fun t => Q t) G dG)
    {W : ℂ} (hW : W ≠ 0) (hconst : ∀ t, wr (H t) (dH t) (G t) (dG t) = W)
    {E : ℝ} (hE : 0 ≤ E)
    (hOut : ∀ y x, barrierExterior a z y → barrierExterior a z x →
      Real.sqrt (1+radialWeight A C y)*‖greenKernel H G W y x‖ ≤ E*barrierLogFactor A C μ^2)
    (y x : ℝ) :
    (1+Real.sqrt (radialWeight A C y)+Real.sqrt (radialWeight A C x))*‖greenKernel H G W y x‖ ≤
      3*(7*dirichletWeightConstant+(2+4*poissonWeightConstant)*E)*barrierLogFactor A C μ^2 := by
  let F := expProfile A b C
  let B := radialWeight A C
  let V := fun t => μ^2-F t^2
  let K := greenKernel H G W
  let L := barrierLogFactor A C μ
  have hVq (t : ℝ) : Q t = ((-V t:ℝ):ℂ) := by rw [hQ]; congr 1; dsimp [V,F]; ring
  have hV₀ (t : ℝ) (ht : t ∈ Icc a z) : 0 ≤ V t := by
    have hh := sq_le_sq.mpr ((hProfile t ht).trans_eq (abs_of_pos hμ).symm)
    exact sub_nonneg.mpr hh
  obtain ⟨D⟩ := exists_dirichlet_basis hHol hVq haz hV₀
  have hLen := profile_barrier_length hA hC hb hμ hn
    (hProfile a (left_mem_Icc.mpr haz.le)) (hProfile z (right_mem_Icc.mpr haz.le))
  have hL : 1 ≤ L := barrier_log_factor_ge_one hA hC hμ.le
  have hLsq : L ≤ L^2 := by nlinarith
  have hDC := dirichlet_weight_constant_pos.le
  let P := 7*dirichletWeightConstant+(2+4*poissonWeightConstant)*E
  have hMain (s t : ℝ) : Real.sqrt (1+B s)*‖K s t‖ ≤ P*L^2 := by
    have hh := profile_weighted_kernel_of_exterior hA hb hμ (V := V) (fun _ => rfl) D
      hEnds hVq hH hG hW hconst (mul_nonneg hE (sq_nonneg L)) hOut s t
    calc
      _ ≤ dirichletWeightConstant*(1+(z-a))+(2+4*poissonWeightConstant)*(E*L^2) := hh
      _ ≤ dirichletWeightConstant*(7*L^2)+(2+4*poissonWeightConstant)*(E*L^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hLen.trans (mul_le_mul_of_nonneg_left hLsq (by norm_num))) hDC) le_rfl
      _ = _ := by dsimp [P]; ring
  have hsym : K x y = K y x := by dsimp [K,greenKernel]; rw [min_comm,max_comm]
  have hObs := hMain y x
  have hSrc := hMain x y
  rw [hsym] at hSrc
  have hB₀ : 0 ≤ B y := (radial_weight_pos hA).le
  have hObs₁ : 1 ≤ Real.sqrt (1+B y) := Real.sqrt_one.ge.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right hB₀))
  have hObs₂ : Real.sqrt (B y) ≤ Real.sqrt (1+B y) := Real.sqrt_le_sqrt (by linarith)
  have hSrc₂ : Real.sqrt (B x) ≤ Real.sqrt (1+B x) := Real.sqrt_le_sqrt (by linarith)
  change (1+Real.sqrt (B y)+Real.sqrt (B x))*‖K y x‖ ≤ 3*P*L^2
  calc
    _ ≤ (Real.sqrt (1+B y)+Real.sqrt (1+B y)+Real.sqrt (1+B x))*‖K y x‖ :=
      mul_le_mul_of_nonneg_right (add_le_add (add_le_add hObs₁ hObs₂) hSrc₂) (norm_nonneg _)
    _ ≤ _ := by linarith only [hObs,hSrc]

end
end ExtremalKerr.Radial.Entire
