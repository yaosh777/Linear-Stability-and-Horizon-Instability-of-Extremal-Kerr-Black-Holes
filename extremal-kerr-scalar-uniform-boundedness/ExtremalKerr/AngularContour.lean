import ExtremalKerr.AngularResolvent
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Spherical spectral cutoffs and the perturbation estimate on isolating circles. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set
open scoped Classical Real

def normalizedCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (c : ℂ) (r : ℝ) : E :=
  (2*π*I : ℂ)⁻¹ • circleIntegral f c r

theorem normalizedCircle_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F)
    {f : ℂ → E} {c : ℂ} {r : ℝ} (hf : CircleIntegrable f c r) :
    L (normalizedCircle f c r) = normalizedCircle (fun z => L (f z)) c r := by
  unfold normalizedCircle circleIntegral
  rw [map_smul,← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

theorem normalizedCircle_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (he : EqOn f g (sphere c r)) :
    normalizedCircle f c r = normalizedCircle g c r := by
  rw [normalizedCircle,normalizedCircle,circleIntegral.integral_congr hr he]

theorem normalizedCircle_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ∉ sphere c r) (v : E) :
    normalizedCircle (fun z => (z-w)⁻¹ • v) c r = if w ∈ ball c r then v else 0 := by
  unfold normalizedCircle
  rw [circleIntegral.integral_smul_const]
  by_cases hb : w ∈ ball c r
  · rw [ite_eq_left hb,circleIntegral.integral_sub_inv_of_mem_ball hb,← mul_smul,inv_mul_cancel₀,one_smul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  · rw [ite_eq_right hb]
    have hc : w ∉ closedBall c r := by
      intro hwc
      have hf := mem_closedBall.mp hwc
      exact hf.lt_or_eq.elim (fun hlt => hb (mem_ball.mpr hlt)) (fun he => hw (mem_sphere.mpr he))
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z-w)⁻¹) (closedBall c r) :=
      (differentiableOn_id.sub_const w).inv (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hc))
    rw [(hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,
      zero_smul,smul_zero]

def coordinateProjection (s : Set ℕ) : CoefficientEnd :=
  multiplier (fun j => if j ∈ s then 1 else 0) zero_le_one (fun j => by split <;> simp)

@[simp] theorem coordinateProjection_apply (s : Set ℕ) (u : AngularCoefficients) (j : ℕ) :
    coordinateProjection s u j = if j ∈ s then u j else 0 := by
  unfold coordinateProjection
  rw [multiplier_apply]
  split <;> simp

theorem freeContour_eq_coordinate (m : ℤ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z) :
    normalizedCircle (freeResolvent m) c r =
      coordinateProjection {j | (sphericalValue m j : ℂ) ∈ ball c r} := by
  apply coefficientEnd_ext
  intro u j
  let L : CoefficientEnd →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp
    (ContinuousLinearMap.apply ℂ AngularCoefficients u)
  have hi : CircleIntegrable (freeResolvent m) c r :=
    ((freeResolvent_hol m).continuousOn.mono hSep).circleIntegrable hr.le
  change L (normalizedCircle (freeResolvent m) c r) = _
  rw [normalizedCircle_map L hi]
  have he : EqOn (fun z => L (freeResolvent m z))
      (fun z => (z-(sphericalValue m j : ℂ))⁻¹ • u j) (sphere c r) := by
    intro z hz
    exact freeResolvent_apply (hSep z hz) u j
  rw [normalizedCircle_congr hr.le he]
  have hn : (sphericalValue m j : ℂ) ∉ sphere c r := fun hj =>
    (separated_iff _ _).mp (hSep _ hj) j rfl
  rw [normalizedCircle_inv_smul hr hn,coordinateProjection_apply]
  rfl

theorem angularContour_comparison (m : ℤ) (V : CoefficientEnd) {c : ℂ} {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d)
    (hGap : ∀ z ∈ sphere c r, ∀ n, d ≤ ‖z-(sphericalValue m n : ℂ)‖)
    (hSmall : ‖V‖*d⁻¹ ≤ 1/2) :
    ‖normalizedCircle (angularResolvent m V) c r - normalizedCircle (freeResolvent m) c r‖ ≤
      r*(2*‖V‖*(d⁻¹)^2) := by
  have hSep (z : ℂ) (hz : z ∈ sphere c r) : uniformlySeparated m z := ⟨d,hd,hGap z hz⟩
  have hR (z : ℂ) (hz : z ∈ sphere c r) : ‖freeResolvent m z‖ ≤ d⁻¹ :=
    freeResolvent_bound hd (hGap z hz)
  have hN (z : ℂ) (hz : z ∈ sphere c r) : ‖V*freeResolvent m z‖ ≤ 1/2 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg _)).trans hSmall)
  have hF : CircleIntegrable (freeResolvent m) c r :=
    ((freeResolvent_hol m).continuousOn.mono hSep).circleIntegrable hr.le
  have hG : CircleIntegrable (angularResolvent m V) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    exact (angularResolvent_differentiableAt (ν := id) (V := fun _ => V)
      differentiableAt_id (differentiableAt_const V) (hSep z hz)
      (neumannFactor_unit ((hN z hz).trans_lt (by norm_num)))).continuousAt.continuousWithinAt
  unfold normalizedCircle
  rw [← smul_sub,← circleIntegral.integral_sub hG hF]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
  intro z hz
  exact (angularResolvent_perturbation (hN z hz)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR z hz) 2) (by positivity))

def isolationRadius (m : ℤ) (n : ℕ) : ℝ := ((m.natAbs : ℝ)+n+1)/2

theorem isolationRadius_pos (m : ℤ) (n : ℕ) : 0 < isolationRadius m n := by
  unfold isolationRadius
  positivity

theorem sphericalValue_gap (m : ℤ) (n j : ℕ) (h : j ≠ n) :
    2*isolationRadius m n ≤ |sphericalValue m j - sphericalValue m n| := by
  have hMono := (sphericalValue_strictMono m).monotone
  unfold isolationRadius
  rcases lt_or_gt_of_ne h with hlt|hgt
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
    have hle := hMono (Nat.le_of_lt_succ hlt)
    have hnn := hMono hlt.le
    rw [abs_of_nonpos (sub_nonpos.mpr hnn)]
    have he := sphericalValue_succ m n
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m.natAbs,Nat.cast_nonneg (α := ℝ) n]
  · have hle := hMono (Nat.succ_le_of_lt hgt)
    have hnn := hMono hgt.le
    rw [abs_of_nonneg (sub_nonneg.mpr hnn)]
    linarith [sphericalValue_succ m n,Nat.cast_nonneg (α := ℝ) m.natAbs,Nat.cast_nonneg (α := ℝ) n]

theorem isolationCircle_gap (m : ℤ) (n : ℕ) {z : ℂ}
    (hz : z ∈ sphere (sphericalValue m n : ℂ) (isolationRadius m n)) (j : ℕ) :
    isolationRadius m n ≤ ‖z-(sphericalValue m j : ℂ)‖ := by
  rw [mem_sphere,dist_eq_norm] at hz
  by_cases he : j = n
  · subst j
    exact hz.ge
  · have ht := norm_sub_le_norm_sub_add_norm_sub (sphericalValue m n : ℂ) z (sphericalValue m j : ℂ)
    rw [norm_sub_rev (sphericalValue m n : ℂ) z,hz,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_sub_comm] at ht
    linarith [sphericalValue_gap m n j he]

def isolatedModeContour (m : ℤ) (V : CoefficientEnd) (n : ℕ) : CoefficientEnd :=
  normalizedCircle (angularResolvent m V) (sphericalValue m n : ℂ) (isolationRadius m n)

theorem isolatedModeContour_close (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : ‖V‖*(isolationRadius m n)⁻¹ ≤ 1/2) :
    ‖isolatedModeContour m V n-coordinateProjection {n}‖ ≤ 2*‖V‖/(isolationRadius m n) := by
  let r := isolationRadius m n
  have hr := isolationRadius_pos m n
  have hGap (z : ℂ) (hz : z ∈ sphere (sphericalValue m n : ℂ) r) :=
    isolationCircle_gap m n hz
  have hSel : {j | (sphericalValue m j : ℂ) ∈ ball (sphericalValue m n : ℂ) r} = {n} := by
    ext j
    simp only [mem_ofPred_eq,mem_singleton_iff,mem_ball,dist_eq_norm,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    constructor
    · intro hj
      by_contra hn
      linarith [sphericalValue_gap m n j hn]
    · rintro rfl
      simpa using hr
  have hf := freeContour_eq_coordinate m hr (fun z hz => ⟨r,hr,hGap z hz⟩)
  rw [hSel] at hf
  unfold isolatedModeContour
  rw [← hf]
  apply (angularContour_comparison m V hr hr hGap hSmall).trans_eq
  field_simp [ne_of_gt hr]

end
end ExtremalKerr.AngularSpectral
