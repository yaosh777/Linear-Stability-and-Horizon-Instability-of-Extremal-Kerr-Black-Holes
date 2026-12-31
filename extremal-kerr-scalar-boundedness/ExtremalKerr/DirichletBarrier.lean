import ExtremalKerr.FiniteBarrier

/-! Explicit Dirichlet and Poisson kernels on the forbidden interval. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

structure DirichletBasis (V : ℝ → ℝ) (a b : ℝ) where
  ordered : a < b
  nonnegative : ∀ y ∈ Icc a b, 0 ≤ V y
  left : ℝ → ℝ
  dleft : ℝ → ℝ
  right : ℝ → ℝ
  dright : ℝ → ℝ
  solvesLeft : RealSolves V left dleft
  solvesRight : RealSolves V right dright
  leftValue : left a = 0
  leftSlope : dleft a = 1
  rightValue : right b = 0
  rightSlope : dright b = -1

theorem exists_dirichlet_basis {q : ℂ → ℂ} (hq : Differentiable ℂ q)
    {V : ℝ → ℝ} (hV : ∀ y : ℝ, q y = ((-V y:ℝ):ℂ)) {a b : ℝ}
    (hab : a < b) (hn : ∀ y ∈ Icc a b, 0 ≤ V y) :
    Nonempty (DirichletBasis V a b) := by
  obtain ⟨L,dL,hL,hL₀,hL₁⟩ := real_axis_initial_value hq hV a 0 1
  obtain ⟨R,dR,hR,hR₀,hR₁⟩ := real_axis_initial_value hq hV b 0 (-1)
  exact ⟨⟨hab,hn,L,dL,R,dR,hL,hR,hL₀,hL₁,hR₀,hR₁⟩⟩

namespace DirichletBasis

variable {V : ℝ → ℝ} {a b : ℝ} (D : DirichletBasis V a b)

def denom := D.right a

def leftPoisson (y : ℝ) := D.right y/D.denom

def rightPoisson (y : ℝ) := D.left y/D.denom

def green (y z : ℝ) := D.left (min y z)*D.right (max y z)/D.denom

theorem left_bounds :
    MonotoneOn D.left (Icc a b) ∧ MonotoneOn D.dleft (Icc a b) ∧
    ∀ y ∈ Icc a b, 1 ≤ D.dleft y ∧ y-a ≤ D.left y ∧ D.left y ≤ (y-a)*D.dleft y :=
  D.solvesLeft.positive_left D.ordered.le D.nonnegative D.leftValue D.leftSlope

theorem right_bounds :
    AntitoneOn D.right (Icc a b) ∧ MonotoneOn D.dright (Icc a b) ∧
    ∀ y ∈ Icc a b, D.dright y ≤ -1 ∧ b-y ≤ D.right y ∧ D.right y ≤ (b-y)*(-D.dright y) :=
  D.solvesRight.positive_right D.ordered.le D.nonnegative D.rightValue D.rightSlope

theorem left_nonneg {y : ℝ} (hy : y ∈ Icc a b) : 0 ≤ D.left y :=
  (sub_nonneg.mpr hy.1).trans (D.left_bounds.2.2 y hy).2.1

theorem right_nonneg {y : ℝ} (hy : y ∈ Icc a b) : 0 ≤ D.right y :=
  (sub_nonneg.mpr hy.2).trans (D.right_bounds.2.2 y hy).2.1

theorem denom_pos : 0 < D.denom :=
  (sub_pos.mpr D.ordered).trans_le
    (D.right_bounds.2.2 a (left_mem_Icc.mpr D.ordered.le)).2.1

theorem determinant (y : ℝ) :
    D.dleft y*D.right y-D.left y*D.dright y = D.denom := by
  have d t : HasDerivAt (fun x => D.dleft x*D.right x-D.left x*D.dright x) 0 t := by
    apply (((D.solvesLeft.second t).mul (D.solvesRight.first t)).sub
      ((D.solvesLeft.first t).mul (D.solvesRight.second t))).congr_deriv
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) y a
  simpa only [D.leftValue,D.leftSlope,one_mul,zero_mul,sub_zero,denom] using h

theorem denom_eq_left : D.denom = D.left b := by
  rw [← D.determinant b,D.rightValue,D.rightSlope,mul_zero,mul_neg_one,zero_sub,neg_neg]

theorem poisson_bounds {y : ℝ} (hy : y ∈ Icc a b) :
    0 ≤ D.leftPoisson y ∧ D.leftPoisson y ≤ 1 ∧
    0 ≤ D.rightPoisson y ∧ D.rightPoisson y ≤ 1 := by
  refine ⟨div_nonneg (D.right_nonneg hy) D.denom_pos.le,?_ ,
    div_nonneg (D.left_nonneg hy) D.denom_pos.le,?_⟩
  · apply (div_le_one D.denom_pos).mpr
    exact D.right_bounds.1 (left_mem_Icc.mpr D.ordered.le) hy hy.1
  · apply (div_le_one D.denom_pos).mpr
    rw [D.denom_eq_left]
    exact D.left_bounds.1 hy (right_mem_Icc.mpr D.ordered.le) hy.2

theorem green_symm (y z : ℝ) : D.green y z = D.green z y := by rw [green,green,min_comm,max_comm]

theorem green_le_diagonal {y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    0 ≤ D.green y z ∧ D.green y z ≤ D.green y y := by
  rcases le_total y z with h|h
  · simp only [green,min_eq_left h,max_eq_right h,min_self,max_self]
    exact ⟨div_nonneg (mul_nonneg (D.left_nonneg hy) (D.right_nonneg hz)) D.denom_pos.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (D.right_bounds.1 hy hz h)
        (D.left_nonneg hy)) D.denom_pos.le⟩
  · simp only [green,min_eq_right h,max_eq_left h,min_self,max_self]
    exact ⟨div_nonneg (mul_nonneg (D.left_nonneg hz) (D.right_nonneg hy)) D.denom_pos.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (D.left_bounds.1 hz hy h)
        (D.right_nonneg hy)) D.denom_pos.le⟩

theorem green_le_end_distances {y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    D.green y z ≤ min (y-a) (b-y) := by
  have h₁ := D.green_le_diagonal hy hz
  have hD₁ : D.dleft y*D.right y ≤ D.denom := by
    rw [← D.determinant y]
    have h := mul_nonpos_of_nonneg_of_nonpos (D.left_nonneg hy)
      ((D.right_bounds.2.2 y hy).1.trans (by norm_num))
    linarith
  have hD₂ : D.left y*(-D.dright y) ≤ D.denom := by
    rw [← D.determinant y]
    have h := mul_nonneg (show 0 ≤ D.dleft y from zero_le_one.trans (D.left_bounds.2.2 y hy).1)
      (D.right_nonneg hy)
    nlinarith
  refine h₁.2.trans (le_min ?_ ?_)
  · simp only [green,min_self,max_self]
    apply (div_le_iff₀ D.denom_pos).mpr
    calc
      _ ≤ ((y-a)*D.dleft y)*D.right y :=
        mul_le_mul_of_nonneg_right (D.left_bounds.2.2 y hy).2.2 (D.right_nonneg hy)
      _ = (y-a)*(D.dleft y*D.right y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD₁ (sub_nonneg.mpr hy.1)
  · simp only [green,min_self,max_self]
    apply (div_le_iff₀ D.denom_pos).mpr
    calc
      _ ≤ D.left y*((b-y)*(-D.dright y)) :=
        mul_le_mul_of_nonneg_left (D.right_bounds.2.2 y hy).2.2 (D.left_nonneg hy)
      _ = (b-y)*(D.left y*(-D.dright y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD₂ (sub_nonneg.mpr hy.2)

theorem green_le_of_left_potential {y z k e : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hk : 0 < k) (he : 0 < e) (ha : a ≤ y-e)
    (hV : ∀ t ∈ Icc (y-e) y, k^2 ≤ V t) :
    D.green y z ≤ Real.cosh (k*e)/(k*Real.sinh (k*e)) := by
  have hsub (t : ℝ) (ht : t ∈ Icc (y-e) y) : t ∈ Icc a b := ⟨ha.trans ht.1,ht.2.trans hy.2⟩
  have hye : y-e ≤ y := by linarith
  have hd : 0 ≤ D.dleft (y-e) :=
    zero_le_one.trans (D.left_bounds.2.2 _ (hsub _ (left_mem_Icc.mpr hye))).1
  obtain ⟨_,hg⟩ := hyperbolic_comparison hye hk hd D.solvesLeft.first D.solvesLeft.second
    (fun t ht => mul_le_mul_of_nonneg_right (hV t ht) (D.left_nonneg (hsub t ht)))
  have hye' : y-(y-e) = e := by ring
  rw [hye'] at hg
  have hden : D.dleft y*D.right y ≤ D.denom := by
    rw [← D.determinant y]
    have h := mul_nonpos_of_nonneg_of_nonpos (D.left_nonneg hy)
      ((D.right_bounds.2.2 y hy).1.trans (by norm_num))
    linarith
  have hs : 0 < Real.sinh (k*e) := Real.sinh_pos_iff.mpr (mul_pos hk he)
  apply (D.green_le_diagonal hy hz).2.trans
  apply (le_div_iff₀ (mul_pos hk hs)).mpr
  simp only [green,min_self,max_self]
  apply (mul_le_mul_iff_right₀ D.denom_pos).mp
  calc
    _ = (k*D.left y*Real.sinh (k*e))*D.right y := by
      field_simp [D.denom_pos.ne'] <;> ring
    _ ≤ (D.dleft y * Real.cosh (k*e))*D.right y :=
      mul_le_mul_of_nonneg_right hg (D.right_nonneg hy)
    _ = (D.dleft y*D.right y)*Real.cosh (k*e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hden (Real.cosh_pos _).le

end DirichletBasis

end
end ExtremalKerr.Radial.Entire
