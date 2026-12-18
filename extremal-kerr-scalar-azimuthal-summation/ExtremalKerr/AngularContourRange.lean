import ExtremalKerr.AngularContourInterior
import Mathlib.Topology.MetricSpace.Thickening

/-! Holomorphic vector sources give contour responses in the Riesz range. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set

theorem angularContour_outer_annulus {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z)) :
    ∃ R : ℝ, r < R ∧ ∀ z ∈ closedBall c R \ ball c r,
      uniformlySeparated m z ∧ IsUnit (neumannFactor m V z) := by
  let S := {z : ℂ | uniformlySeparated m z}
  let O := S ∩ (neumannFactor m V) ⁻¹' {T | IsUnit T}
  have hN : ContinuousOn (neumannFactor m V) S :=
    continuousOn_const.sub (continuousOn_const.mul (freeResolvent_hol m).continuousOn)
  have hO : IsOpen O := hN.isOpen_inter_preimage (uniformlySeparated_open m) Units.isOpen
  obtain ⟨ε,hε,hεO⟩ := (isCompact_sphere c r).exists_thickening_subset_open hO
    (fun z hz => ⟨hSep z hz,hUnit z hz⟩)
  refine ⟨r+ε/2,by linarith,fun z hz => hεO (mem_thickening_iff.mpr ?_)⟩
  have hLow : r ≤ ‖z-c‖ := by simpa [mem_ball,dist_eq_norm,not_lt] using hz.2
  have hHigh : ‖z-c‖ ≤ r+ε/2 := by simpa [dist_eq_norm] using hz.1
  let t := r / ‖z-c‖
  have ht₀ : 0 ≤ t := div_nonneg hr.le (norm_nonneg _)
  have ht₁ : t ≤ 1 := (div_le_one (hr.trans_le hLow)).mpr hLow
  have htr : t * ‖z-c‖ = r := div_mul_cancel₀ _ (hr.trans_le hLow).ne'
  let z' := c+(t:ℂ) • (z-c)
  have hz' : z' ∈ sphere c r := by
    rw [mem_sphere,dist_eq_norm]
    change ‖c+(t:ℂ) • (z-c)-c‖ = r
    rw [add_sub_cancel_left,norm_smul,norm_real,Real.norm_of_nonneg ht₀,htr]
  refine ⟨z',hz',?_⟩
  have he : z-z' = (1-(t:ℂ)) • (z-c) := by change z-(c+(t:ℂ)*(z-c)) = (1-(t:ℂ))*(z-c); ring
  rw [dist_eq_norm,he,norm_smul,← ofReal_one,← ofReal_sub,norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ht₁),sub_mul,one_mul,htr]
  linarith

/-- Multiplication by a holomorphic vector source preserves the Riesz range after contour integration. -/
theorem angularContour_holomorphicSource_mem_range {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r : ℝ}
    {B : ℂ → AngularCoefficients} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hB : DiffContOnCl ℂ B (ball c r)) :
    let F := angularResolvent m V
    let P := normalizedCircle F c r
    normalizedCircle (fun z => F z (B z)) c r ∈ LinearMap.range P.toLinearMap := by
  let F := angularResolvent m V
  let P := normalizedCircle F c r
  let u := normalizedCircle (fun z => F z (B z)) c r
  obtain ⟨R,hR,hAnn⟩ := angularContour_outer_annulus hr hSep hUnit
  have hR₀ : 0 < R := hr.trans hR
  have hRings (w : ℂ) (hw : w ∈ sphere c R) :
      uniformlySeparated m w ∧ IsUnit (neumannFactor m V w) :=
    hAnn w ⟨sphere_subset_closedBall hw,fun hw' => (mem_ball.mp hw').not_ge
      ((mem_sphere.mp hw).ge.trans' hR.le)⟩
  have hDiff (z : ℂ) (hz : uniformlySeparated m z) (hU : IsUnit (neumannFactor m V z)) :
      DifferentiableAt ℂ F z :=
    angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) hz hU
  have hP : normalizedCircle F c R = P :=
    normalizedCircle_annulus hr hR.le (fun z hz => hDiff z (hAnn z hz).1 (hAnn z hz).2)
  let Q := fun z => normalizedCircle (fun w => (w-z)⁻¹ • F w) c R
  have hFc : ContinuousOn F (sphere c R) :=
    fun z hz => (hDiff z (hRings z hz).1 (hRings z hz).2).continuousAt.continuousWithinAt
  have hneq (z w : ℂ) (hz : z ∈ ball c R) (hw : w ∈ sphere c R) : w-z ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hw fun h => (mem_ball.mp hz).ne (mem_sphere.mp h))
  have hQ : DifferentiableOn ℂ Q (ball c R) := by
    apply normalizedCircle_parameter_hol isOpen_ball hR₀.le
    · exact (((continuous_snd.sub continuous_fst).continuousOn).inv₀
        (fun p hp => hneq p.1 p.2 hp.1 hp.2)).smul
        (hFc.comp continuous_snd.continuousOn (fun _ hp => hp.2))
    · intro w hw
      exact (((differentiableOn_const w).sub differentiableOn_id).inv
        (fun z hz => hneq z w hz hw)).smul (differentiableOn_const (F w))
  have hQB : DiffContOnCl ℂ (fun z => Q z (B z)) (ball c r) := by
    have hcl : closure (ball c r) ⊆ ball c R :=
      fun z hz => closedBall_subset_ball hR (closure_ball_subset_closedBall hz)
    refine ⟨(hQ.mono (ball_subset_ball hR.le)).clm_apply hB.1,
      (hQ.continuousOn.mono hcl).clm_apply hB.2⟩
  have hEq : EqOn (fun z => F z (B z)-P (F z (B z))) (fun z => Q z (B z)) (sphere c r) := by
    intro z hz
    have hzR : z ∈ ball c R := closedBall_subset_ball hR (sphere_subset_closedBall hz)
    have h := (angularContour_complement hzR (fun w hw => (hRings w hw).1)
        (fun w hw => (hRings w hw).2)).2 (F z (B z)) (angularResolvent_domain (hSep z hz) (B z))
    rw [angularResolvent_right (hSep z hz) (hUnit z hz),hP] at h
    exact h.symm
  have hFB : ContinuousOn (fun z => F z (B z)) (sphere c r) := by
    have hf : ContinuousOn F (sphere c r) :=
      fun z hz => (hDiff z (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
    apply hf.clm_apply (hB.2.mono ?_)
    rw [closure_ball c hr.ne']
    exact sphere_subset_closedBall
  have hU := hFB.circleIntegrable hr.le
  have hPU : CircleIntegrable (fun z => P (F z (B z))) c r :=
    (P.continuous.comp_continuousOn hFB).circleIntegrable hr.le
  have h0 : u-P u = 0 := by
    dsimp only [u]
    rw [normalizedCircle_map P hU,normalizedCircle_sub hU hPU,
      normalizedCircle_congr hr.le hEq,normalizedCircle,hQB.circleIntegral_eq_zero hr.le,smul_zero]
  change u ∈ LinearMap.range P.toLinearMap
  exact ⟨u,(sub_eq_zero.mp h0).symm⟩

end
end ExtremalKerr.AngularSpectral
