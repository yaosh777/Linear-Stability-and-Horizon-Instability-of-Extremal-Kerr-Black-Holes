import ExtremalKerr.BarrierKernelSplit
import ExtremalKerr.WeightedPoisson

/-! The weighted real Green estimate on the barrier from its exterior estimate. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set

def barrierExterior (a b y : ℝ) : Prop := y ≤ a ∨ b ≤ y

theorem DirichletBasis.green_exterior_poisson {V : ℝ → ℝ} {a b : ℝ}
    (D : DirichletBasis V a b) {q H dH G dG : ℝ → ℂ}
    (hq : ∀ t, q t = ((-V t:ℝ):ℂ)) (hH : Solves q H dH) (hG : Solves q G dG)
    {W : ℂ} (hW : W ≠ 0) (hconst : ∀ t, wr (H t) (dH t) (G t) (dG t) = W)
    {y z : ℝ} (hy : y ∈ Icc a b) (hz : barrierExterior a b z) :
    greenKernel H G W y z =
      (D.leftPoisson y:ℂ)*greenKernel H G W a z + (D.rightPoisson y:ℂ)*greenKernel H G W b z := by
  classical
  have h := D.green_barrier_split hq hH hG hW hconst (z := z) hy
  have he : (if z ∈ Icc a b then (D.green y z:ℂ) else 0) = 0 := by
    by_cases hZ : z ∈ Icc a b
    · rw [ite_eq_left hZ]
      rcases hz with ha|hb
      · rw [le_antisymm ha hZ.1,green,min_eq_right hy.1,max_eq_left hy.1,D.leftValue]
        simp
      · rw [le_antisymm hZ.2 hb,green,min_eq_left hy.2,max_eq_right hy.2,D.rightValue]
        simp
    · exact ite_eq_right hZ
  simpa only [he,neg_zero,zero_add] using h

theorem profile_weighted_kernel_of_exterior {A b C μ a z : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hμ : 0 < μ) {V : ℝ → ℝ} (hV : ∀ t, V t = μ^2-expProfile A b C t^2)
    (D : DirichletBasis V a z) (hEnds : 0 ≤ C → expProfile A b C a = μ ∧ expProfile A b C z = μ)
    {q H dH G dG : ℝ → ℂ} (hq : ∀ t, q t = ((-V t:ℝ):ℂ)) (hH : Solves q H dH)
    (hG : Solves q G dG) {W : ℂ} (hW : W ≠ 0)
    (hconst : ∀ t, wr (H t) (dH t) (G t) (dG t) = W)
    {E : ℝ} (hE : 0 ≤ E)
    (hOut : ∀ y x, barrierExterior a z y → barrierExterior a z x →
      Real.sqrt (1+radialWeight A C y)*‖greenKernel H G W y x‖ ≤ E) (y x : ℝ) :
    Real.sqrt (1+radialWeight A C y)*‖greenKernel H G W y x‖ ≤
      dirichletWeightConstant*(1+(z-a))+(2+4*poissonWeightConstant)*E := by
  classical
  let B := radialWeight A C
  let w := fun y => Real.sqrt (1+B y)
  let K := greenKernel H G W
  have hw t : 0 ≤ w t := Real.sqrt_nonneg _
  have hsym (y x : ℝ) : K y x = K x y := by dsimp [K,greenKernel]; rw [min_comm,max_comm]
  have ha : barrierExterior a z a := Or.inl le_rfl
  have hz : barrierExterior a z z := Or.inr le_rfl
  have hInside {t : ℝ} (ht : ¬barrierExterior a z t) : t ∈ Icc a z :=
    ⟨(lt_of_not_ge (fun h => ht (Or.inl h))).le,(lt_of_not_ge (fun h => ht (Or.inr h))).le⟩
  have hExt (y x : ℝ) (hy : barrierExterior a z y) : w y*‖K y x‖ ≤ 2*E := by
    by_cases hx : barrierExterior a z x
    · exact (hOut y x hy hx).trans (by linarith)
    have hi := hInside hx
    have hs := D.green_exterior_poisson hq hH hG hW hconst hi hy
    change K x y = (D.leftPoisson x:ℂ)*K a y + (D.rightPoisson x:ℂ)*K z y at hs
    rw [hsym x y,hsym a y,hsym z y] at hs
    obtain ⟨hl,hl',hr,hr'⟩ := D.poisson_bounds hi
    have hsum := norm_add_le ((D.leftPoisson x:ℂ)*K y a) ((D.rightPoisson x:ℂ)*K y z)
    rw [← hs,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg hr] at hsum
    calc
      _ ≤ w y*(D.leftPoisson x*‖K y a‖+D.rightPoisson x*‖K y z‖) :=
        mul_le_mul_of_nonneg_left hsum (hw y)
      _ = D.leftPoisson x*(w y*‖K y a‖)+D.rightPoisson x*(w y*‖K y z‖) := by ring
      _ ≤ E+E := add_le_add
        ((mul_le_of_le_one_left (mul_nonneg (hw y) (norm_nonneg _)) hl').trans (hOut y a hy ha))
        ((mul_le_of_le_one_left (mul_nonneg (hw y) (norm_nonneg _)) hr').trans (hOut y z hy hz))
      _ = _ := by ring
  have hp : 0 < poissonWeightConstant := poisson_weight_constant_pos
  have hdiag₀ : 0 ≤ dirichletWeightConstant*(1+(z-a)) :=
    mul_nonneg dirichlet_weight_constant_pos.le (by linarith [D.ordered])
  have hrem : 2*E ≤ dirichletWeightConstant*(1+(z-a))+(2+4*poissonWeightConstant)*E := by
    linarith [mul_nonneg hp.le hE]
  change w y*‖K y x‖ ≤ _
  by_cases hy : barrierExterior a z y
  · exact (hExt y x hy).trans hrem
  have yi := hInside hy
  let J := if x ∈ Icc a z then D.green y x else 0
  have hJ : 0 ≤ J := by
    by_cases hx : x ∈ Icc a z
    · simpa only [J,ite_eq_left hx] using (D.green_le_diagonal yi hx).1
    · simp only [J,ite_eq_right hx,le_refl]
  have hd : w y*J ≤ dirichletWeightConstant*(1+(z-a)) := by
    by_cases hx : x ∈ Icc a z
    · simpa only [J,ite_eq_left hx] using weighted_green_dirichlet hA hb hμ hV D yi hx
    · simpa only [J,ite_eq_right hx,mul_zero] using hdiag₀
  have hsplit := D.green_barrier_split hq hH hG hW hconst (z := x) yi
  have hcJ : ((J:ℝ):ℂ) = if x ∈ Icc a z then (D.green y x:ℂ) else 0 := by
    by_cases hx : x ∈ Icc a z <;> simp [J,hx]
  rw [← hcJ] at hsplit
  change K y x = -(J:ℂ)+(D.leftPoisson y:ℂ)*K a x+(D.rightPoisson y:ℂ)*K z x at hsplit
  obtain ⟨hl,_,hr,_⟩ := D.poisson_bounds yi
  obtain ⟨hPl,hPr⟩ := weighted_barrier_poisson hA hμ hV D hEnds yi
  have hs : ‖K y x‖ ≤ J+D.leftPoisson y*‖K a x‖+D.rightPoisson y*‖K z x‖ := by
    rw [hsplit]
    apply (norm_add_le _ _).trans
    have h₁ := norm_add_le (-(J:ℂ)) ((D.leftPoisson y:ℂ)*K a x)
    simp only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hJ,
      abs_of_nonneg hl,abs_of_nonneg hr] at *
    exact add_le_add h₁ le_rfl
  have hLeft : (w y*D.leftPoisson y)*‖K a x‖ ≤ poissonWeightConstant*(2*E) := calc
    _ ≤ (poissonWeightConstant*w a)*‖K a x‖ := mul_le_mul_of_nonneg_right hPl (norm_nonneg _)
    _ = poissonWeightConstant*(w a*‖K a x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hExt a x ha) hp.le
  have hRight : (w y*D.rightPoisson y)*‖K z x‖ ≤ poissonWeightConstant*(2*E) := calc
    _ ≤ (poissonWeightConstant*w z)*‖K z x‖ := mul_le_mul_of_nonneg_right hPr (norm_nonneg _)
    _ = poissonWeightConstant*(w z*‖K z x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hExt z x hz) hp.le
  calc
    _ ≤ w y*(J+D.leftPoisson y*‖K a x‖+D.rightPoisson y*‖K z x‖) :=
      mul_le_mul_of_nonneg_left hs (hw y)
    _ = w y*J+(w y*D.leftPoisson y)*‖K a x‖+(w y*D.rightPoisson y)*‖K z x‖ := by ring
    _ ≤ _ := by linarith only [hd,hLeft,hRight,hE]

end
end ExtremalKerr.Radial.Entire
