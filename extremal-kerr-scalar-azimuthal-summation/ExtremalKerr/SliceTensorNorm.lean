import ExtremalKerr.SliceCartesian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Norms of covariant tensors in the induced orthonormal frame. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section

abbrev CartesianCovariantTensor (k : ℕ) := (Fin k → Fin 3) → ℝ

/-- Evaluate the covariant tensor represented by its Cartesian components. -/
def cartesianTensorEval {k : ℕ} (T : CartesianCovariantTensor k)
    (v : Fin k → SliceCartesian) : ℝ :=
  ∑ i : Fin k → Fin 3, T i*(∏ j, v j (i j))

theorem cartesianTensorEval_basis {k : ℕ} (T : CartesianCovariantTensor k)
    (a : Fin k → Fin 3) : cartesianTensorEval T (fun j => cartesianBasis (a j)) = T a := by
  classical
  unfold cartesianTensorEval
  rw [Finset.sum_eq_single a]
  · simp [cartesianBasis]
  · intro i _ hi
    have hn : ∃ j, i j ≠ a j := Function.ne_iff.mp hi
    obtain ⟨j,hj⟩ := hn
    have he : (∏ l, cartesianBasis (a l) (i l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cartesianBasis,Ne.symm hj])
    rw [he,mul_zero]
  · simp

/-- The squared norm of a rank-`k` covariant tensor in the exact induced
metric, evaluated in the orthonormal frame of the Cartesian slice chart. -/
def cartesianTensorNormSq (M : ℝ) (x : SliceCartesian) {k : ℕ}
    (T : CartesianCovariantTensor k) : ℝ :=
  ∑ i : Fin k → Fin 3, (cartesianTensorEval T (fun j => cartesianOrthonormalFrame M x (i j)))^2

theorem cartesianTensorNormSq_nonneg (M : ℝ) (x : SliceCartesian) {k : ℕ}
    (T : CartesianCovariantTensor k) : 0 ≤ cartesianTensorNormSq M x T :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem product_of_coordinate_sums {k : ℕ} (A : Fin k → Fin 3 → ℝ) :
    (∏ i, ∑ j, A i j) = ∑ a : Fin k → Fin 3, ∏ i, A i (a i) := by
  classical
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin 3))) A)

private theorem cartesianTensorEval_frame_expansion {M : ℝ} (hM : 0 < M)
    {x : SliceCartesian} (hx : x ∈ positiveRadius) {k : ℕ}
    (T : CartesianCovariantTensor k) (v : Fin k → SliceCartesian) :
    cartesianTensorEval T v =
      ∑ a : Fin k → Fin 3, (∏ j, cartesianMetric M x (cartesianOrthonormalFrame M x (a j)) (v j))*
        cartesianTensorEval T (fun j => cartesianOrthonormalFrame M x (a j)) := by
  let e := cartesianOrthonormalFrame M x
  let w := fun j a => cartesianMetric M x (e a) (v j)
  have h (j : Fin k) (b : Fin 3) : v j b = ∑ a, w j a*e a b := by
    have he := congrFun (cartesianOrthonormalFrame_expansion hM hx (v j)).symm b
    simpa only [w,e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he
  unfold cartesianTensorEval
  change _ = ∑ a : Fin k → Fin 3, (∏ j, w j (a j))*(∑ i : Fin k → Fin 3, T i*(∏ j, e (a j) (i j)))
  calc
    _ = ∑ i : Fin k → Fin 3, ∑ a : Fin k → Fin 3,
        (∏ j, w j (a j))*(T i*(∏ j, e (a j) (i j))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [h,product_of_coordinate_sums,Finset.mul_sum,Finset.prod_mul_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- Pointwise Cauchy–Schwarz in the induced metric for covariant tensors
of any finite rank. -/
theorem cartesianTensorEval_sq_le {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) {k : ℕ} (T : CartesianCovariantTensor k) (v : Fin k → SliceCartesian) :
    (cartesianTensorEval T v)^2 ≤ (∏ j, cartesianMetric M x (v j) (v j))*cartesianTensorNormSq M x T := by
  let e := cartesianOrthonormalFrame M x
  let w := fun j a => cartesianMetric M x (e a) (v j)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : Fin k → Fin 3 => ∏ j, w j (a j))
    (fun a : Fin k → Fin 3 => cartesianTensorEval T (fun j => e (a j)))
  rw [cartesianTensorEval_frame_expansion hM hx]
  change _ ≤ _*(∑ a : Fin k → Fin 3, (cartesianTensorEval T (fun j => e (a j)))^2)
  refine h.trans_eq ?_
  congr 1
  simp_rw [← Finset.prod_pow]
  rw [← product_of_coordinate_sums (fun j a => w j a ^ 2)]
  apply Finset.prod_congr rfl
  intro j _
  simp_rw [w,e,cartesianOrthonormalFrame_components hM hx,← cartesianToOrthonormal_metric hM hx]
  simp [cartesianDot,pow_two]

end
end ExtremalKerr.Chart.Energy.Frame
