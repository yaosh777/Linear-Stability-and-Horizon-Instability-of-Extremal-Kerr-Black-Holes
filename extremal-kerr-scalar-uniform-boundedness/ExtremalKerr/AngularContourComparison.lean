import ExtremalKerr.AngularContourRange

/-! Products of angular projections on disjoint and nested spectral circles. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set

theorem angularContour_projection {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z)) :
    let P := normalizedCircle (angularResolvent m V) c r
    P*P = P := by
  obtain ⟨s,hrs,ha⟩ := angularContour_outer_annulus hr hSep hUnit
  have hEq : normalizedCircle (angularResolvent m V) c r =
      normalizedCircle (angularResolvent m V) c s := (normalizedCircle_annulus hr hrs.le
    (fun z hz => angularResolvent_differentiableAt (ν := id) (V := fun _ => V)
      differentiableAt_id (differentiableAt_const V) (ha z hz).1 (ha z hz).2)).symm
  dsimp only
  rw [hEq]
  exact angularContour_idempotent hr hrs ha

private theorem angularResolvent_circleContinuous {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r : ℝ}
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z)) :
    ContinuousOn (angularResolvent m V) (sphere c r) :=
  fun z hz => (angularResolvent_differentiableAt (ν := id) (V := fun _ => V)
      differentiableAt_id (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt

theorem angularContour_commute {m : ℤ} {V : CoefficientEnd} {c d : ℂ} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hSep₁ : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit₁ : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hSep₂ : ∀ w ∈ sphere d s, uniformlySeparated m w)
    (hUnit₂ : ∀ w ∈ sphere d s, IsUnit (neumannFactor m V w)) :
    let F := angularResolvent m V
    let P := normalizedCircle F c r
    let Q := normalizedCircle F d s
    P * Q = Q * P := by
  let F := angularResolvent m V
  let P := normalizedCircle F c r
  let Q := normalizedCircle F d s
  let L := ContinuousLinearMap.compL ℂ AngularCoefficients AngularCoefficients AngularCoefficients
  have hF := (angularResolvent_circleContinuous hSep₂ hUnit₂).circleIntegrable hs
  calc
    P * Q = normalizedCircle (fun w => P * F w) d s := normalizedCircle_map (L P) hF
    _ = normalizedCircle (fun w => F w * P) d s := normalizedCircle_congr hs
      (fun w hw => angularContour_resolvent_commute hr hSep₁ hUnit₁ (hSep₂ w hw) (hUnit₂ w hw))
    _ = Q * P := (normalizedCircle_map (L.flip P) hF).symm

set_option maxHeartbeats 500000 in
private theorem angularContour_mul_of_side {m : ℤ} {V : CoefficientEnd} {c d : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hSep₁ : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit₁ : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hSep₂ : ∀ w ∈ sphere d s, uniformlySeparated m w)
    (hUnit₂ : ∀ w ∈ sphere d s, IsUnit (neumannFactor m V w))
    (hAvoid : ∀ w ∈ closedBall d s, w ∉ sphere c r) (inside : Bool)
    (hSide : ∀ w ∈ sphere d s, w ∈ ball c r ↔ inside = true) :
    let F := angularResolvent m V
    let P := normalizedCircle F c r
    let Q := normalizedCircle F d s
    P * Q = if inside then Q else 0 := by
  classical
  let F := angularResolvent m V
  let P := normalizedCircle F c r
  let Q := normalizedCircle F d s
  let L := ContinuousLinearMap.compL ℂ AngularCoefficients AngularCoefficients AngularCoefficients
  let H := fun w => normalizedCircle (fun z => (z-w)⁻¹ • F z) c r
  let U : Set ℂ := (sphere c r)ᶜ
  let G := fun w => if inside then F w else 0
  have hf := angularResolvent_circleContinuous hSep₁ hUnit₁
  have hg := angularResolvent_circleContinuous hSep₂ hUnit₂
  have hNe (w : ℂ) (hw : w ∈ U) (z : ℂ) (hz : z ∈ sphere c r) : z-w ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw)
  have hHol : DifferentiableOn ℂ H U := by
    apply normalizedCircle_parameter_hol isClosed_sphere.isOpen_compl hr.le
    · exact (((continuous_snd.sub continuous_fst).continuousOn).inv₀
        (fun p hp => hNe p.1 hp.1 p.2 hp.2)).smul
        (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2))
    · intro z hz
      exact (((differentiableOn_const z).sub differentiableOn_id).inv
        (fun w hw => hNe w hw z hz)).smul (differentiableOn_const (F z))
  have hDU : closedBall d s ⊆ U := fun w hw => hAvoid w hw
  have hZ : DiffContOnCl ℂ H (ball d s) :=
    ⟨hHol.mono (ball_subset_closedBall.trans hDU),
      hHol.continuousOn.mono (fun _ hw => hDU (closure_ball_subset_closedBall hw))⟩
  have hEq : EqOn (fun w => P * F w) (fun w => G w - H w) (sphere d s) := by
    intro w hw
    have hwU := hDU (sphere_subset_closedBall hw)
    let J := fun z : ℂ => (z-w)⁻¹ • F w
    let K := fun z : ℂ => (z-w)⁻¹ • F z
    have hPole : ContinuousOn (fun z : ℂ => (z-w)⁻¹) (sphere c r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ (hNe w hwU)
    have hId : EqOn (fun z => F z * F w) (fun z => J z-K z) (sphere c r) := by
      intro z hz
      have h := angularResolvent_identity (hSep₁ z hz) (hSep₂ w hw) (hUnit₁ z hz) (hUnit₂ w hw)
      change F z - F w = (w-z) • (F z * F w) at h
      change F z * F w = (z-w)⁻¹ • F w - (z-w)⁻¹ • F z
      calc
        _ = (z-w)⁻¹ • (z-w) • (F z * F w) := by
          rw [smul_smul,inv_mul_cancel₀ (hNe w hwU z hz),one_smul]
        _ = (z-w)⁻¹ • (F w - F z) := by
          congr 1
          rw [← neg_sub (F z) (F w),h]
          simpa only [neg_sub] using (neg_smul (w-z) (F z * F w))
        _ = _ := smul_sub ((z-w)⁻¹) (F w) (F z)
    have hMap : P * F w = normalizedCircle (fun z => F z * F w) c r :=
      normalizedCircle_map (L.flip (F w)) (hf.circleIntegrable hr.le)
    have hJc : CircleIntegrable J c r := (hPole.smul (continuousOn_const (c := F w))).circleIntegrable hr.le
    have hKc : CircleIntegrable K c r := (hPole.smul hf).circleIntegrable hr.le
    change P * F w = G w - H w
    rw [hMap,normalizedCircle_congr hr.le hId,← normalizedCircle_sub hJc hKc]
    change normalizedCircle (fun z => (z-w)⁻¹ • F w) c r-H w = G w-H w
    rw [normalizedCircle_inv_smul hr hwU]
    simp only [G,hSide w hw]
  have hG : CircleIntegrable G d s := by
    cases inside
    · simp [G]
    · simpa [G] using hg.circleIntegrable hs
  have hH : CircleIntegrable H d s := (hHol.continuousOn.mono
    (fun _ hw => hDU (sphere_subset_closedBall hw))).circleIntegrable hs
  have hZero : normalizedCircle H d s = 0 := by
    unfold normalizedCircle
    rw [hZ.circleIntegral_eq_zero hs,smul_zero]
  change P * Q = _
  calc
    _ = normalizedCircle (fun w => P * F w) d s := normalizedCircle_map (L P) (hg.circleIntegrable hs)
    _ = normalizedCircle G d s := by
      rw [normalizedCircle_congr hs hEq,← normalizedCircle_sub hG hH,hZero,sub_zero]
    _ = _ := by
      cases inside
      · exact normalizedCircle_const_zero (0:CoefficientEnd) d hs
      · rfl

theorem angularContour_mul_of_disjoint_disks {m : ℤ} {V : CoefficientEnd} {c d : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hSep₁ : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit₁ : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hSep₂ : ∀ w ∈ sphere d s, uniformlySeparated m w)
    (hUnit₂ : ∀ w ∈ sphere d s, IsUnit (neumannFactor m V w))
    (h : Disjoint (closedBall c r) (closedBall d s)) :
    normalizedCircle (angularResolvent m V) c r * normalizedCircle (angularResolvent m V) d s = 0 := by
  have hn (w : ℂ) (hw : w ∈ closedBall d s) : w ∉ closedBall c r :=
    fun hw' => Set.disjoint_left.mp h hw' hw
  exact angularContour_mul_of_side hr hs hSep₁ hUnit₁ hSep₂ hUnit₂
    (fun w hw hs' => hn w hw (sphere_subset_closedBall hs')) false
    (fun w hw => iff_of_false (fun hb => hn w (sphere_subset_closedBall hw) (ball_subset_closedBall hb)) (by decide))

theorem angularContour_mul_of_nested_disks {m : ℤ} {V : CoefficientEnd} {c d : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hSep₁ : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit₁ : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hSep₂ : ∀ w ∈ sphere d s, uniformlySeparated m w)
    (hUnit₂ : ∀ w ∈ sphere d s, IsUnit (neumannFactor m V w))
    (h : closedBall d s ⊆ ball c r) :
    normalizedCircle (angularResolvent m V) c r * normalizedCircle (angularResolvent m V) d s =
      normalizedCircle (angularResolvent m V) d s := by
  exact angularContour_mul_of_side hr hs hSep₁ hUnit₁ hSep₂ hUnit₂
    (fun w hw hs' => (mem_ball.mp (h hw)).ne (mem_sphere.mp hs')) true
    (fun w hw => iff_of_true (h (sphere_subset_closedBall hw)) rfl)

end
end ExtremalKerr.AngularSpectral
