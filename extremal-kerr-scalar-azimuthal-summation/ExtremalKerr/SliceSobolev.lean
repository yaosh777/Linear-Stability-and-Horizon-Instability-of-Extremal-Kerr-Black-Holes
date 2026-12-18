import ExtremalKerr.SliceConnection
import ExtremalKerr.SliceTensorNorm

/-! Comparison of ordinary Cartesian partial derivatives with the induced
Sobolev densities of orders two and three. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set
open scoped ContDiff

def cartesianSliceShell (M R : ℝ) : Set SliceCartesian :=
  {x | cartesianRadius x ∈ Icc M R}

theorem cartesianSliceShell_compact (M R : ℝ) : IsCompact (cartesianSliceShell M R) := by
  have hClosed : IsClosed (cartesianSliceShell M R) := isClosed_Icc.preimage cartesianRadius_continuous
  refine (isCompact_Icc : IsCompact (Icc (fun _ : Fin 3 => -R) (fun _ : Fin 3 => R))).of_isClosed_subset hClosed ?_
  intro x hx
  have hr : cartesianRadius x ≤ R := hx.2
  have h (j : Fin 3) : |x j| ≤ R := by
    have hs : (x j)^2 ≤ cartesianDot x x := by
      unfold cartesianDot
      rw [pow_two]
      exact Finset.single_le_sum (f := fun i : Fin 3 => x i*x i)
        (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ j)
    exact (Real.abs_le_sqrt hs).trans hr
  exact ⟨fun j => (abs_le.mp (h j)).1,fun j => (abs_le.mp (h j)).2⟩

def cartesianGradientTensor (F : SliceCartesian → ℝ) (x : SliceCartesian) :
    CartesianCovariantTensor 1 :=
  fun a => cartesianPartial (a 0) F x

def cartesianHessianTensor (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) :
    CartesianCovariantTensor 2 :=
  fun a => cartesianHessian M F (a 0) (a 1) x

def cartesianThirdTensor (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) :
    CartesianCovariantTensor 3 :=
  fun a => cartesianThird M F (a 0) (a 1) (a 2) x

/-- The scalar plus the covariant derivatives through order two, with
tensor norms taken in the induced metric. -/
def cartesianSobolevDensity₂ (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) : ℝ :=
  (F x)^2+cartesianTensorNormSq M x (cartesianGradientTensor F x)+
    cartesianTensorNormSq M x (cartesianHessianTensor M F x)

/-- The scalar plus the covariant derivatives through order three. -/
def cartesianSobolevDensity₃ (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) : ℝ :=
  cartesianSobolevDensity₂ M F x+cartesianTensorNormSq M x (cartesianThirdTensor M F x)

theorem cartesianSobolevDensity₂_nonneg (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) :
    0 ≤ cartesianSobolevDensity₂ M F x :=
  add_nonneg (add_nonneg (sq_nonneg _) (cartesianTensorNormSq_nonneg ..))
    (cartesianTensorNormSq_nonneg ..)

theorem cartesianSobolevDensity₃_nonneg (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) :
    0 ≤ cartesianSobolevDensity₃ M F x :=
  add_nonneg (cartesianSobolevDensity₂_nonneg ..) (cartesianTensorNormSq_nonneg ..)

private theorem cartesianHessian_smooth {M : ℝ} (hM : 0 < M) {F : SliceCartesian → ℝ}
    (hF : ContDiffOn ℝ ∞ F positiveRadius) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (cartesianHessian M F i j) positiveRadius := by
  unfold cartesianHessian
  apply (cartesianPartial_smooth i (cartesianPartial_smooth j hF)).sub
  apply ContDiffOn.sum
  intro k _
  exact ((contDiffOn_pi.mp (cartesianChristoffel_smooth hM i j)) k).mul
    (cartesianPartial_smooth k hF)

private theorem cartesianThird_smooth {M : ℝ} (hM : 0 < M) {F : SliceCartesian → ℝ}
    (hF : ContDiffOn ℝ ∞ F positiveRadius) (i j k : Fin 3) :
    ContDiffOn ℝ ∞ (cartesianThird M F i j k) positiveRadius := by
  unfold cartesianThird
  apply (cartesianPartial_smooth i (cartesianHessian_smooth hM hF j k)).sub
  apply ContDiffOn.add
  · apply ContDiffOn.sum
    intro l _
    exact ((contDiffOn_pi.mp (cartesianChristoffel_smooth hM i j)) l).mul
      (cartesianHessian_smooth hM hF l k)
  · apply ContDiffOn.sum
    intro l _
    exact ((contDiffOn_pi.mp (cartesianChristoffel_smooth hM i k)) l).mul
      (cartesianHessian_smooth hM hF j l)

private theorem cartesianTensorNormSq_continuousOn {M : ℝ} (hM : 0 < M) {k : ℕ}
    {T : SliceCartesian → CartesianCovariantTensor k}
    (hT : ∀ i, ContinuousOn (fun x => T x i) positiveRadius) :
    ContinuousOn (fun x => cartesianTensorNormSq M x (T x)) positiveRadius := by
  unfold cartesianTensorNormSq cartesianTensorEval
  apply continuousOn_finsetSum Finset.univ
  intro i _
  apply ContinuousOn.pow _ 2
  apply continuousOn_finsetSum Finset.univ
  intro a _
  apply (hT a).mul
  apply continuousOn_finsetProd Finset.univ
  intro j _
  exact ((contDiffOn_pi.mp (cartesianOrthonormalFrame_smooth hM (i j))) (a j)).continuousOn

theorem cartesianSobolevDensity₂_continuousOn {M : ℝ} (hM : 0 < M)
    {F : SliceCartesian → ℝ} (hF : ContDiffOn ℝ ∞ F positiveRadius) :
    ContinuousOn (cartesianSobolevDensity₂ M F) positiveRadius := by
  unfold cartesianSobolevDensity₂
  exact ((hF.continuousOn.pow 2).add
    (cartesianTensorNormSq_continuousOn hM fun i => (cartesianPartial_smooth (i 0) hF).continuousOn)).add
    (cartesianTensorNormSq_continuousOn hM fun i => (cartesianHessian_smooth hM hF (i 0) (i 1)).continuousOn)

theorem cartesianSobolevDensity₃_continuousOn {M : ℝ} (hM : 0 < M)
    {F : SliceCartesian → ℝ} (hF : ContDiffOn ℝ ∞ F positiveRadius) :
    ContinuousOn (cartesianSobolevDensity₃ M F) positiveRadius := by
  unfold cartesianSobolevDensity₃
  exact (cartesianSobolevDensity₂_continuousOn hM hF).add
    (cartesianTensorNormSq_continuousOn hM fun i =>
      (cartesianThird_smooth hM hF (i 0) (i 1) (i 2)).continuousOn)

private def cartesianCovariantDerivative (M : ℝ) {k : ℕ}
    (T : SliceCartesian → CartesianCovariantTensor k) (x : SliceCartesian) :
    CartesianCovariantTensor (k+1) := fun a =>
  let tail : Fin k → Fin 3 := fun i => a i.succ
  cartesianPartial (a 0) (fun y => T y tail) x -
    ∑ i, ∑ j, cartesianChristoffel M (a 0) (tail i) x j*T x (Function.update tail i j)

private theorem cartesianCovariantDerivative_smooth {M : ℝ} (hM : 0 < M) {k : ℕ}
    {T : SliceCartesian → CartesianCovariantTensor k}
    (hT : ∀ a, ContDiffOn ℝ ∞ (fun x => T x a) positiveRadius) (a : Fin (k+1) → Fin 3) :
    ContDiffOn ℝ ∞ (fun x => cartesianCovariantDerivative M T x a) positiveRadius := by
  unfold cartesianCovariantDerivative
  apply (cartesianPartial_smooth (a 0) (hT (fun i => a i.succ))).sub
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact ((contDiffOn_pi.mp (cartesianChristoffel_smooth hM (a 0) (a i.succ))) j).mul
    (hT (Function.update (fun i => a i.succ) i j))

private def cartesianFourthTensor (M : ℝ) (F : SliceCartesian → ℝ) :
    SliceCartesian → CartesianCovariantTensor 4 :=
  cartesianCovariantDerivative M (cartesianThirdTensor M F)

private def cartesianFifthTensor (M : ℝ) (F : SliceCartesian → ℝ) :
    SliceCartesian → CartesianCovariantTensor 5 :=
  cartesianCovariantDerivative M (cartesianFourthTensor M F)

private theorem cartesianFourthTensor_smooth {M : ℝ} (hM : 0 < M) {F : SliceCartesian → ℝ}
    (hF : ContDiffOn ℝ ∞ F positiveRadius) (a : Fin 4 → Fin 3) :
    ContDiffOn ℝ ∞ (fun x => cartesianFourthTensor M F x a) positiveRadius :=
  cartesianCovariantDerivative_smooth hM
    (fun i => cartesianThird_smooth hM hF (i 0) (i 1) (i 2)) a

/-- The induced squared Sobolev density through order four. -/
def cartesianSobolevDensity₄ (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) : ℝ :=
  cartesianSobolevDensity₃ M F x+cartesianTensorNormSq M x (cartesianFourthTensor M F x)

/-- The induced squared Sobolev density through order five. -/
def cartesianSobolevDensity₅ (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) : ℝ :=
  cartesianSobolevDensity₄ M F x+cartesianTensorNormSq M x (cartesianFifthTensor M F x)

theorem cartesianSobolevDensity₂_le_four (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) :
    cartesianSobolevDensity₂ M F x ≤ cartesianSobolevDensity₄ M F x := by
  calc
    _ ≤ cartesianSobolevDensity₃ M F x :=
      le_add_of_nonneg_right (cartesianTensorNormSq_nonneg ..)
    _ ≤ _ := le_add_of_nonneg_right (cartesianTensorNormSq_nonneg ..)

theorem cartesianSobolevDensity₃_le_five (M : ℝ) (F : SliceCartesian → ℝ) (x : SliceCartesian) :
    cartesianSobolevDensity₃ M F x ≤ cartesianSobolevDensity₅ M F x := by
  calc
    _ ≤ cartesianSobolevDensity₄ M F x :=
      le_add_of_nonneg_right (cartesianTensorNormSq_nonneg ..)
    _ ≤ _ := le_add_of_nonneg_right (cartesianTensorNormSq_nonneg ..)

theorem cartesianSobolevDensity₄_continuousOn {M : ℝ} (hM : 0 < M)
    {F : SliceCartesian → ℝ} (hF : ContDiffOn ℝ ∞ F positiveRadius) :
    ContinuousOn (cartesianSobolevDensity₄ M F) positiveRadius :=
  (cartesianSobolevDensity₃_continuousOn hM hF).add
    (cartesianTensorNormSq_continuousOn hM fun i => (cartesianFourthTensor_smooth hM hF i).continuousOn)

theorem cartesianSobolevDensity₅_continuousOn {M : ℝ} (hM : 0 < M)
    {F : SliceCartesian → ℝ} (hF : ContDiffOn ℝ ∞ F positiveRadius) :
    ContinuousOn (cartesianSobolevDensity₅ M F) positiveRadius :=
  (cartesianSobolevDensity₄_continuousOn hM hF).add
    (cartesianTensorNormSq_continuousOn hM fun i =>
      (cartesianCovariantDerivative_smooth hM (cartesianFourthTensor_smooth hM hF) i).continuousOn)

private theorem finiteContinuous_abs_bound {ι : Type*} [Fintype ι]
    {K : Set SliceCartesian} (hK : IsCompact K) {F : ι → SliceCartesian → ℝ}
    (hF : ∀ i, ContinuousOn (F i) K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, ∀ i, |F i x| ≤ B := by
  classical
  choose D hD using fun i : ι => hK.exists_bound_of_continuousOn (hF i)
  refine ⟨1+∑ j, |D j|,le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _)),?_⟩
  intro x hx i
  have he : |D i| ≤ ∑ j, |D j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (D j)) (Finset.mem_univ i)
  exact ((Real.norm_eq_abs _ ▸ hD i x hx).trans (le_abs_self _)).trans
    (he.trans (le_add_of_nonneg_left zero_le_one))

/-- All coefficient functions needed to compare third partial derivatives
with third covariant derivatives are bounded on the closed slice collar. -/
theorem cartesianConnection_coefficients_bound {M R : ℝ} (hM : 0 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ cartesianSliceShell M R,
      (∀ i, cartesianMetricComponent M i i x ≤ B) ∧
      (∀ i j k, |cartesianChristoffel M i j x k| ≤ B) ∧
      (∀ a i j k, |cartesianPartial a (fun y => cartesianChristoffel M i j y k) x| ≤ B) := by
  have hK := cartesianSliceShell_compact M R
  have hs : cartesianSliceShell M R ⊆ positiveRadius :=
    fun _ hx => hM.trans_le hx.1
  have hΓ (i j k : Fin 3) :
      ContDiffOn ℝ ∞ (fun x => cartesianChristoffel M i j x k) positiveRadius :=
    (contDiffOn_pi.mp (cartesianChristoffel_smooth hM i j)) k
  obtain ⟨A,hA,h₁⟩ := finiteContinuous_abs_bound (F := fun i x => cartesianMetricComponent M i i x)
    hK (fun i => ((cartesianMetricComponent_smooth M i i).mono hs).continuousOn)
  obtain ⟨C,hC,h₂⟩ := finiteContinuous_abs_bound
    (F := fun p : Fin 3 × Fin 3 × Fin 3 => fun x => cartesianChristoffel M p.1 p.2.1 x p.2.2)
    hK (fun p => ((hΓ p.1 p.2.1 p.2.2).mono hs).continuousOn)
  obtain ⟨D,hD,h₃⟩ := finiteContinuous_abs_bound
    (F := fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
      cartesianPartial p.1 (fun x => cartesianChristoffel M p.2.1 p.2.2.1 x p.2.2.2))
    hK (fun p => ((cartesianPartial_smooth p.1 (hΓ p.2.1 p.2.2.1 p.2.2.2)).mono hs).continuousOn)
  refine ⟨A+C+D,by linarith only [hA,hC,hD],fun x hx => ⟨?_,?_,?_⟩⟩
  · intro i
    exact ((le_abs_self _).trans (h₁ x hx i)).trans (by linarith only [hC,hD])
  · intro i j k
    exact (h₂ x hx (i,j,k)).trans (by linarith only [hA,hD])
  · intro a i j k
    exact (h₃ x hx (a,i,j,k)).trans (by linarith only [hA,hC])

private theorem cartesianTensor_entry_abs_le {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) {k : ℕ} (hk : k ≤ 3) (T : CartesianCovariantTensor k)
    {B E : ℝ} (hB : 1 ≤ B) (hG : ∀ i, cartesianMetricComponent M i i x ≤ B)
    (hE : cartesianTensorNormSq M x T ≤ E) (a : Fin k → Fin 3) :
    |T a| ≤ B^2*√E := by
  have hE₀ := (cartesianTensorNormSq_nonneg M x T).trans hE
  have h := cartesianTensorEval_sq_le hM hx T (fun j => cartesianBasis (a j))
  rw [cartesianTensorEval_basis] at h
  have hi (j : Fin k) : 0 ≤ cartesianMetricComponent M (a j) (a j) x := by
    have he : cartesianBasis (a j) ≠ 0 := by
      intro he
      have h1 := congrFun he (a j)
      simp [cartesianBasis] at h1
    exact (cartesianMetric_positive hM hx he).le
  have hp : (∏ j, cartesianMetricComponent M (a j) (a j) x) ≤ B^4 := by
    calc
      _ ≤ ∏ _ : Fin k, B := Finset.prod_le_prod₀ (fun j _ => hi j) (fun j _ => hG (a j))
      _ = B^k := by simp
      _ ≤ _ := pow_le_pow_right₀ hB (by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hE₀,← pow_mul]
  exact h.trans (mul_le_mul hp hE (cartesianTensorNormSq_nonneg M x T) (by positivity))

private theorem abs_sum_fin_three {F : Fin 3 → ℝ} {C : ℝ} (h : ∀ i, |F i| ≤ C) :
    |∑ i, F i| ≤ 3*C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_)
  simp [nsmul_eq_mul]

private theorem cartesianPartial_two_bounds {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (F : SliceCartesian → ℝ)
    {B E : ℝ} (hB : 1 ≤ B) (hG : ∀ i, cartesianMetricComponent M i i x ≤ B)
    (hΓ : ∀ i j k, |cartesianChristoffel M i j x k| ≤ B)
    (hD : cartesianTensorNormSq M x (cartesianGradientTensor F x) ≤ E)
    (hH : cartesianTensorNormSq M x (cartesianHessianTensor M F x) ≤ E) :
    (∀ i, |cartesianPartial i F x| ≤ B^2*√E) ∧
    (∀ i j, |cartesianPartial i (cartesianPartial j F) x| ≤ (1+3*B)*(B^2*√E)) := by
  have h₁ (i : Fin 3) : |cartesianPartial i F x| ≤ B^2*√E :=
    cartesianTensor_entry_abs_le hM hx (by decide) (cartesianGradientTensor F x) hB hG hD ![i]
  have h₂ (i j : Fin 3) : |cartesianHessian M F i j x| ≤ B^2*√E :=
    cartesianTensor_entry_abs_le hM hx (by decide) (cartesianHessianTensor M F x) hB hG hH ![i,j]
  refine ⟨h₁,?_⟩
  intro i j
  let D := B^2*√E
  have hs : |∑ l, cartesianChristoffel M i j x l*cartesianPartial l F x| ≤ 3*(B*D) :=
    abs_sum_fin_three (fun l => by
      rw [abs_mul]
      exact mul_le_mul (hΓ i j l) (h₁ l) (abs_nonneg _) (by linarith only [hB]))
  rw [cartesianPartial_second M F i j x]
  exact ((abs_add_le _ _).trans (add_le_add (h₂ i j) hs)).trans_eq (by dsimp only [D]; ring)


/-- Ordinary derivatives through order two are controlled by the induced
order-two Sobolev density, with a constant uniform on the collar. -/
theorem cartesianPartial_sobolev_two {M R : ℝ} (hM : 0 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : SliceCartesian → ℝ) x, x ∈ cartesianSliceShell M R →
      |F x| ≤ √(cartesianSobolevDensity₂ M F x) ∧
      (∀ i, |cartesianPartial i F x| ≤ B^2*√(cartesianSobolevDensity₂ M F x)) ∧
      (∀ i j, |cartesianPartial i (cartesianPartial j F) x| ≤
        (1+3*B)*(B^2*√(cartesianSobolevDensity₂ M F x))) := by
  obtain ⟨B,hB,h⟩ := cartesianConnection_coefficients_bound (R := R) hM
  refine ⟨B,hB,fun F x hx => ?_⟩
  obtain ⟨hG,hΓ,_⟩ := h x hx
  have hx' : x ∈ positiveRadius := hM.trans_le hx.1
  have hD₀ := cartesianTensorNormSq_nonneg M x (cartesianGradientTensor F x)
  have hH₀ := cartesianTensorNormSq_nonneg M x (cartesianHessianTensor M F x)
  have ha : (F x)^2 ≤ cartesianSobolevDensity₂ M F x := by
    unfold cartesianSobolevDensity₂
    linarith only [hD₀,hH₀]
  have hD : cartesianTensorNormSq M x (cartesianGradientTensor F x) ≤ cartesianSobolevDensity₂ M F x := by
    unfold cartesianSobolevDensity₂
    linarith only [sq_nonneg (F x),hH₀]
  have hH : cartesianTensorNormSq M x (cartesianHessianTensor M F x) ≤ cartesianSobolevDensity₂ M F x := by
    unfold cartesianSobolevDensity₂
    linarith only [sq_nonneg (F x),hD₀]
  exact ⟨Real.abs_le_sqrt ha,cartesianPartial_two_bounds hM hx' F hB hG hΓ hD hH⟩

/-- Ordinary derivatives through order three are controlled by the induced
order-three Sobolev density. The differentiated Christoffel symbols occur
only in coefficients bounded uniformly on the collar. -/
theorem cartesianPartial_sobolev_three {M R : ℝ} (hM : 0 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : SliceCartesian → ℝ), ContDiffOn ℝ ∞ F positiveRadius →
      ∀ x ∈ cartesianSliceShell M R,
      |F x| ≤ √(cartesianSobolevDensity₃ M F x) ∧
      (∀ i, |cartesianPartial i F x| ≤ B^2*√(cartesianSobolevDensity₃ M F x)) ∧
      (∀ i j, |cartesianPartial i (cartesianPartial j F) x| ≤
        (1+3*B)*(B^2*√(cartesianSobolevDensity₃ M F x))) ∧
      (∀ i j k, |cartesianPartial i (cartesianPartial j (cartesianPartial k F)) x| ≤
        (1+12*B+9*B^2)*(B^2*√(cartesianSobolevDensity₃ M F x))) := by
  obtain ⟨B,hB,h⟩ := cartesianConnection_coefficients_bound (R := R) hM
  refine ⟨B,hB,fun F hF x hx => ?_⟩
  obtain ⟨hG,hΓ,hDiffGamma⟩ := h x hx
  have hx' : x ∈ positiveRadius := hM.trans_le hx.1
  let E := cartesianSobolevDensity₃ M F x
  let D := B^2*√E
  have hD₀ := cartesianTensorNormSq_nonneg M x (cartesianGradientTensor F x)
  have hH₀ := cartesianTensorNormSq_nonneg M x (cartesianHessianTensor M F x)
  have hT₀ := cartesianTensorNormSq_nonneg M x (cartesianThirdTensor M F x)
  have ha : (F x)^2 ≤ E := by
    dsimp only [E,cartesianSobolevDensity₃,cartesianSobolevDensity₂]
    linarith only [hD₀,hH₀,hT₀]
  have hD : cartesianTensorNormSq M x (cartesianGradientTensor F x) ≤ E := by
    dsimp only [E,cartesianSobolevDensity₃,cartesianSobolevDensity₂]
    linarith only [sq_nonneg (F x),hH₀,hT₀]
  have hH : cartesianTensorNormSq M x (cartesianHessianTensor M F x) ≤ E := by
    dsimp only [E,cartesianSobolevDensity₃,cartesianSobolevDensity₂]
    linarith only [sq_nonneg (F x),hD₀,hT₀]
  have hT : cartesianTensorNormSq M x (cartesianThirdTensor M F x) ≤ E := by
    dsimp only [E,cartesianSobolevDensity₃,cartesianSobolevDensity₂]
    linarith only [sq_nonneg (F x),hD₀,hH₀]
  obtain ⟨h₁,h₂⟩ := cartesianPartial_two_bounds hM hx' F hB hG hΓ hD hH
  refine ⟨Real.abs_le_sqrt ha,h₁,h₂,?_⟩
  intro i j k
  have hcov : |cartesianThird M F i j k x| ≤ D :=
    cartesianTensor_entry_abs_le hM hx' (by decide) (cartesianThirdTensor M F x) hB hG hT ![i,j,k]
  have ha₁ (m n : Fin 3) : |cartesianHessian M F m n x| ≤ D :=
    cartesianTensor_entry_abs_le hM hx' (by decide) (cartesianHessianTensor M F x) hB hG hH ![m,n]
  have hB₀ : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 1).trans hB
  have hsum₁ : |∑ l, cartesianChristoffel M i j x l*cartesianHessian M F l k x| ≤ 3*(B*D) :=
    abs_sum_fin_three (fun l => by
      rw [abs_mul]
      exact mul_le_mul (hΓ i j l) (ha₁ l k) (abs_nonneg _) hB₀)
  have hsum₂ : |∑ l, cartesianChristoffel M i k x l*cartesianHessian M F j l x| ≤ 3*(B*D) :=
    abs_sum_fin_three (fun l => by
      rw [abs_mul]
      exact mul_le_mul (hΓ i k l) (ha₁ j l) (abs_nonneg _) hB₀)
  have hsum₃ : |∑ l, (cartesianPartial i (fun y => cartesianChristoffel M j k y l) x*cartesianPartial l F x+
      cartesianChristoffel M j k x l*cartesianPartial i (cartesianPartial l F) x)| ≤
      3*(B*D+B*((1+3*B)*D)) := by
    apply abs_sum_fin_three
    intro l
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hDiffGamma i j k l) (h₁ l) (abs_nonneg _) hB₀
    · rw [abs_mul]
      exact mul_le_mul (hΓ j k l) (h₂ i l) (abs_nonneg _) hB₀
  rw [cartesianPartial_third hM hF hx']
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hcov hsum₁)) hsum₂))
    hsum₃)).trans_eq (by dsimp only [D]; ring)

end
end ExtremalKerr.Chart.Energy.Frame
