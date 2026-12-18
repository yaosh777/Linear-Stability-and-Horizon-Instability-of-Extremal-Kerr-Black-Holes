import ExtremalKerr.Geometry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt

/-! The induced metric and volume on the ingoing time slices. -/

namespace ExtremalKerr
noncomputable section
open Real

/-- The induced metric in radial, polar, and normalized azimuthal directions. -/
def sliceMetric (M r θ v_r v_θ v_φ : ℝ) : ℝ :=
  lapseInvSq M r θ*(v_r-M*sin θ*v_φ)^2+rho2 M r θ*(v_θ^2+v_φ^2)

/-- The comparison metric `dr² + M² γ` in the same directions. -/
def sliceProductMetric (M v_r v_θ v_φ : ℝ) : ℝ :=
  v_r^2+M^2*(v_θ^2+v_φ^2)

theorem sliceMetric_ingoing (M r θ u p w : ℝ) :
    ingoingMetric M r θ u u p w = sliceMetric M r θ u p (sin θ*w) := by
  unfold ingoingMetric sliceMetric lapseInvSq
  have h : r^2+M^2 = rho2 M r θ+M^2*sin θ^2 := by
    unfold rho2
    nlinarith only [congrArg (fun x : ℝ => M^2*x) (sin_sq_add_cos_sq θ)]
  rw [h]
  ring

private theorem sliceMetric_coefficients {M r R : ℝ} (hM : 0 < M) (hr : M ≤ r) (hR : r ≤ R) (θ : ℝ) :
    M^2 ≤ rho2 M r θ ∧ rho2 M r θ ≤ R^2+M^2 ∧ 1 ≤ lapseInvSq M r θ ∧ lapseInvSq M r θ ≤ 3 := by
  have hr₀ := hM.trans_le hr
  have hrr : r^2 ≤ rho2 M r θ :=
    le_add_of_nonneg_right (by positivity)
  have hρ := rho2_pos hr₀ M θ
  refine ⟨(pow_le_pow_left₀ hM.le hr 2).trans hrr,?_,?_,?_⟩
  · unfold rho2
    exact add_le_add (pow_le_pow_left₀ hr₀.le hR 2)
      (mul_le_of_le_one_right (sq_nonneg M) (cos_sq_le_one θ))
  · exact le_add_of_nonneg_right (cross_pos hM hr₀ θ).le
  · have hc : cross M r θ ≤ 2 := by
      unfold cross
      apply (div_le_iff₀ hρ).2
      nlinarith only [hrr,mul_le_mul_of_nonneg_right hr hr₀.le]
    unfold lapseInvSq
    linarith only [hc]

/-- Uniform comparison of the induced and product quadratic forms on a closed radial collar. -/
theorem sliceMetric_compare {M r R : ℝ} (hM : 0 < M) (hr : M ≤ r) (hR : r ≤ R)
    (θ u p q : ℝ) :
    sliceProductMetric M u p q ≤ 3*sliceMetric M r θ u p q ∧
      sliceMetric M r θ u p q ≤ (7+R^2/M^2)*sliceProductMetric M u p q := by
  obtain ⟨hρ,hρ',hA,hA'⟩ := sliceMetric_coefficients hM hr hR θ
  have hsin : (M*sin θ*q)^2 ≤ M^2*q^2 := by
    rw [mul_pow,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg q) (sin_sq_le_one θ)) (sq_nonneg M)
  have hradlo : u^2 ≤ 2*(u-M*sin θ*q)^2+2*M^2*q^2 := by
    nlinarith only [hsin,sq_nonneg (u-2*M*sin θ*q)]
  have hradhi : (u-M*sin θ*q)^2 ≤ 2*u^2+2*M^2*q^2 := by
    nlinarith only [hsin,sq_nonneg (u+M*sin θ*q)]
  constructor
  · unfold sliceProductMetric sliceMetric
    linarith only [hradlo,mul_le_mul_of_nonneg_right hA (sq_nonneg (u-M*sin θ*q)),
      mul_le_mul_of_nonneg_right hρ (add_nonneg (sq_nonneg p) (sq_nonneg q)),
      sq_nonneg (u-M*sin θ*q),mul_nonneg (sq_nonneg M) (sq_nonneg p)]
  · have he : (7+R^2/M^2)*sliceProductMetric M u p q =
        (7+R^2/M^2)*u^2+(R^2+7*M^2)*(p^2+q^2) := by
      unfold sliceProductMetric
      field_simp [hM.ne']
      ring
    rw [he]
    unfold sliceMetric
    have hu : 6*u^2 ≤ (7+R^2/M^2)*u^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [div_nonneg (sq_nonneg R) (sq_nonneg M)]
    linarith only [hradhi,hu,mul_le_mul_of_nonneg_right hA' (sq_nonneg (u-M*sin θ*q)),
      mul_le_mul_of_nonneg_right hρ' (add_nonneg (sq_nonneg p) (sq_nonneg q)),
      mul_nonneg (sq_nonneg M) (sq_nonneg p)]

/-- The determinant in the normalized spatial coframe is `(1+cross) ρ⁴`.
This function is the ratio of its volume density to that of the product metric. -/
def sliceVolumeRatio (M r θ : ℝ) : ℝ :=
  rho2 M r θ/M^2*√(lapseInvSq M r θ)

theorem sliceMetric_det (M r θ : ℝ) :
    let A := lapseInvSq M r θ
    let s := M*sin θ
    let P := rho2 M r θ
    Matrix.det !![A, 0, -A*s; 0, P, 0; -A*s, 0, P+A*s^2] = A*P^2 := by
  dsimp only
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
    Matrix.cons_val_fin_one,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem sliceVolumeRatio_compare {M r R : ℝ} (hM : 0 < M) (hr : M ≤ r) (hR : r ≤ R) (θ : ℝ) :
    1 ≤ sliceVolumeRatio M r θ ∧ sliceVolumeRatio M r θ ≤
      ((R^2+M^2)/M^2)*√(3:ℝ) := by
  obtain ⟨hρ,hρ',hA,hA'⟩ := sliceMetric_coefficients hM hr hR θ
  have hM₂ := pow_pos hM 2
  unfold sliceVolumeRatio
  exact ⟨by
    rw [← one_mul (1:ℝ)]
    exact mul_le_mul ((le_div_iff₀ hM₂).2 (by simpa only [one_mul] using hρ))
      (Real.one_le_sqrt.mpr hA) (by norm_num)
      (div_nonneg ((rho2_pos (hM.trans_le hr) M θ).le) hM₂.le),
    mul_le_mul (div_le_div_of_nonneg_right hρ' hM₂.le) (Real.sqrt_le_sqrt hA')
      (Real.sqrt_nonneg _) (by positivity)⟩

/-- The induced inverse metric, in the dual of the normalized spatial coframe. -/
def sliceCovectorMetric (M r θ ξ η ζ : ℝ) : ℝ :=
  ξ^2/lapseInvSq M r θ+(η^2+(ζ+M*sin θ*ξ)^2)/rho2 M r θ

/-- Applying the inverse metric to the covector obtained by lowering the
vector index recovers the induced metric on that vector. -/
theorem sliceCovectorMetric_lower {M r : ℝ} (_hM : 0 < M) (hr : 0 < r) (θ u p q : ℝ) :
    let A := lapseInvSq M r θ
    let P := rho2 M r θ
    let s := M*sin θ
    sliceCovectorMetric M r θ (A*(u-s*q)) (P*p) (P*q-A*s*(u-s*q)) =
      sliceMetric M r θ u p q := by
  dsimp only
  unfold sliceCovectorMetric sliceMetric
  field_simp [(lapse_pos _hM hr θ).ne',(rho2_pos hr M θ).ne']
  ring

/-- Uniform comparison for first derivatives evaluated as covectors. -/
theorem sliceCovectorMetric_compare {M r R : ℝ} (hM : 0 < M) (hr : M ≤ r) (hR : r ≤ R)
    (θ ξ η ζ : ℝ) :
    ξ^2+(η^2+ζ^2)/M^2 ≤ (9+2*(R^2+M^2)/M^2)*sliceCovectorMetric M r θ ξ η ζ ∧
      sliceCovectorMetric M r θ ξ η ζ ≤ 3*(ξ^2+(η^2+ζ^2)/M^2) := by
  obtain ⟨hP,hP',hA,hA'⟩ := sliceMetric_coefficients hM hr hR θ
  let A := lapseInvSq M r θ
  let P := rho2 M r θ
  let s := M*sin θ
  let z := ζ+s*ξ
  have hm₂ : 0 < M^2 := pow_pos hM 2
  have hA₀ : 0 < A := lt_of_lt_of_le one_pos hA
  have hP₀ : 0 < P := hm₂.trans_le hP
  have hs : (s*ξ)^2 ≤ M^2*ξ^2 := by
    dsimp only [s]
    rw [mul_pow,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg ξ) (sin_sq_le_one θ)) (sq_nonneg M)
  have hz : z^2 ≤ 2*ζ^2+2*M^2*ξ^2 := by
    dsimp only [z]
    nlinarith only [hs,sq_nonneg (ζ-s*ξ)]
  have hζ : ζ^2 ≤ 2*z^2+2*M^2*ξ^2 := by
    dsimp only [z]
    nlinarith only [hs,sq_nonneg (ζ+2*s*ξ)]
  have hB₀ : 0 ≤ (η^2+z^2)/P := by positivity
  have hC₀ : 0 ≤ ξ^2/A := by positivity
  change _ ≤ _*(ξ^2/A+(η^2+z^2)/P) ∧ (ξ^2/A+(η^2+z^2)/P) ≤ _
  constructor
  · have ha : 3*ξ^2 ≤ 9*(ξ^2/A) := by
      rw [← mul_div_assoc,le_div_iff₀ hA₀]
      nlinarith only [mul_le_mul_of_nonneg_left hA' (sq_nonneg ξ)]
    have hb : (η^2+2*z^2)/M^2 ≤ (2*(R^2+M^2)/M^2)*((η^2+z^2)/P) := by
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ hm₂ (mul_pos hm₂ hP₀)).2
      calc
        _ ≤ 2*(η^2+z^2)*(M^2*P) := mul_le_mul_of_nonneg_right
          (by linarith only [sq_nonneg η]) (mul_nonneg hm₂.le hP₀.le)
        _ = (2*(η^2+z^2)*M^2)*P := by ring
        _ ≤ (2*(η^2+z^2)*M^2)*(R^2+M^2) :=
          mul_le_mul_of_nonneg_left hP' (by positivity)
        _ = _ := by ring
    have hc : (η^2+ζ^2)/M^2 ≤ (η^2+2*z^2+2*M^2*ξ^2)/M^2 :=
      div_le_div_of_nonneg_right (by linarith only [hζ]) hm₂.le
    conv at hc =>
      rhs
      rw [add_div,show (2*M^2*ξ^2)/M^2 = 2*ξ^2 by field_simp]
    linarith only [ha,hb,hc,mul_nonneg (by positivity : 0 ≤ 2*(R^2+M^2)/M^2) hC₀,hB₀]
  · have ha : ξ^2/A ≤ ξ^2 := div_le_self (sq_nonneg _) hA
    have hb : (η^2+z^2)/P ≤ (η^2+z^2)/M^2 :=
      div_le_div_of_nonneg_left (by positivity) hm₂ hP
    have hc : (η^2+z^2)/M^2 ≤ (η^2+2*ζ^2+2*M^2*ξ^2)/M^2 :=
      div_le_div_of_nonneg_right (by linarith only [hz]) hm₂.le
    conv at hc =>
      rhs
      rw [add_div,show (2*M^2*ξ^2)/M^2 = 2*ξ^2 by field_simp]
    have hd : (η^2+2*ζ^2)/M^2 ≤ 3*((η^2+ζ^2)/M^2) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by linarith only [sq_nonneg η,sq_nonneg ζ]) hm₂.le
    linarith only [ha,hb,hc,hd]

end
end ExtremalKerr
