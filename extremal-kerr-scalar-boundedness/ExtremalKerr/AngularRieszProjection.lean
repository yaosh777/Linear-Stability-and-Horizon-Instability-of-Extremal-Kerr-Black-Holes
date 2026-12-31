import ExtremalKerr.AngularContour
import Mathlib.MeasureTheory.Integral.Prod

/-! The algebra of angular spectral projections defined by resolvent contours. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex MeasureTheory Metric Set
open scoped Real

theorem normalizedCircle_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {c : ℂ} {r : ℝ} (hf : CircleIntegrable f c r) (hg : CircleIntegrable g c r) :
    normalizedCircle f c r-normalizedCircle g c r = normalizedCircle (fun z => f z-g z) c r := by
  unfold normalizedCircle
  rw [← smul_sub,← circleIntegral.integral_sub hf hg]

private def contourWeight (c : ℂ) (r t : ℝ) : ℂ :=
  (2*π*I : ℂ)⁻¹*deriv (circleMap c r) t

private theorem contourWeight_continuous (c : ℂ) (r : ℝ) : Continuous (contourWeight c r) := by
  change Continuous (fun t => (2*π*I : ℂ)⁻¹*deriv (circleMap c r) t)
  simp_rw [deriv_circleMap]
  exact continuous_const.mul ((continuous_circleMap 0 r).mul continuous_const)

private theorem normalizedCircle_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (c : ℂ) (r : ℝ) :
    normalizedCircle f c r = ∫ t in (0:ℝ)..2*π, contourWeight c r t • f (circleMap c r t) := by
  unfold normalizedCircle circleIntegral contourWeight
  rw [← intervalIntegral.integral_smul]
  simp only [mul_smul]

theorem normalizedCircle_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (c : ℂ) (r : ℝ) :
    normalizedCircle (fun z => -f z) c r = -normalizedCircle f c r := by
  simp only [normalizedCircle_param,smul_neg,intervalIntegral.integral_neg]

theorem normalizedCircle_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → ℂ → E} {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun z : ℂ × ℂ => F z.1 z.2) (sphere c R ×ˢ sphere c r)) :
    normalizedCircle (fun z => normalizedCircle (F z) c r) c R =
      normalizedCircle (fun w => normalizedCircle (fun z => F z w) c R) c r := by
  let W := fun t u => (contourWeight c R t*contourWeight c r u) • F (circleMap c R t) (circleMap c r u)
  have hW : ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2)
      (Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)) := by
    have hc := ((contourWeight_continuous c R).comp continuous_fst).mul
      ((contourWeight_continuous c r).comp continuous_snd)
    have hd := ((continuous_circleMap c R).comp continuous_fst).prodMk
      ((continuous_circleMap c r).comp continuous_snd)
    exact hc.continuousOn.smul (hF.comp hd.continuousOn (fun z _ =>
      ⟨circleMap_mem_sphere c hR z.1,circleMap_mem_sphere c hr z.2⟩))
  have hi : IntegrableOn (Function.uncurry W) (uIoc (0:ℝ) (2*π) ×ˢ uIoc (0:ℝ) (2*π)) := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    exact (hW.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have he := intervalIntegral_intervalIntegral_swap hi
  simp_rw [normalizedCircle_param,← intervalIntegral.integral_smul,smul_smul]
  convert he using 4
  funext t
  dsimp only [W]
  rw [mul_comm]

theorem normalizedCircle_annulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (h : ∀ z ∈ closedBall c R \ ball c r, DifferentiableAt ℂ f z) :
    normalizedCircle f c R = normalizedCircle f c r := by
  unfold normalizedCircle
  congr 1
  exact circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hle countable_empty
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => h z ⟨ball_subset_closedBall hz.1.1,fun hw => hz.1.2 (ball_subset_closedBall hw)⟩)

private theorem sphere_inside_annulus {c z : ℂ} {r R : ℝ} (h : r ≤ R) :
    (z ∈ sphere c R ∨ z ∈ sphere c r) → z ∈ closedBall c R \ ball c r := by
  rintro (hz|hz)
  · have he := mem_sphere.mp hz
    exact ⟨mem_closedBall.mpr he.le,fun hz' => not_lt_of_ge h (he ▸ mem_ball.mp hz')⟩
  · have he := mem_sphere.mp hz
    exact ⟨mem_closedBall.mpr (he.trans_le h),fun hz' => not_lt_of_ge he.ge (mem_ball.mp hz')⟩

theorem angularContour_idempotent {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (h : ∀ z ∈ closedBall c R \ ball c r, uniformlySeparated m z ∧ IsUnit (neumannFactor m V z)) :
    let P := normalizedCircle (angularResolvent m V) c R
    P*P = P := by
  dsimp only
  let F := angularResolvent m V
  let Q := normalizedCircle F c r
  let P := normalizedCircle F c R
  have hR := hr.trans hrR
  have hd (z : ℂ) (hz : z ∈ closedBall c R \ ball c r) : DifferentiableAt ℂ F z :=
    angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (h z hz).1 (h z hz).2
  have hPQ : P = Q := normalizedCircle_annulus hr hrR.le hd
  have hdiff {z w : ℂ} (hz : z ∈ sphere c R) (hw : w ∈ sphere c r) : w-z ≠ 0 := by
    intro he
    have hw' := mem_sphere.mp hw
    have hz' := mem_sphere.mp hz
    rw [sub_eq_zero.mp he] at hw'
    exact hrR.ne (hw'.symm.trans hz')
  have hFR : ContinuousOn F (sphere c R) := fun z hz =>
    (hd z (sphere_inside_annulus hrR.le (Or.inl hz))).continuousAt.continuousWithinAt
  have hFr : ContinuousOn F (sphere c r) := fun z hz =>
    (hd z (sphere_inside_annulus hrR.le (Or.inr hz))).continuousAt.continuousWithinAt
  let M := ContinuousLinearMap.compL ℂ AngularCoefficients AngularCoefficients AngularCoefficients
  have hQR (z : ℂ) : F z*Q = normalizedCircle (fun w => F z*F w) c r :=
    normalizedCircle_map (M (F z)) (hFr.circleIntegrable hr.le)
  have hI : (normalizedCircle F c R)*Q = normalizedCircle (fun z => F z*Q) c R :=
    normalizedCircle_map (M.flip Q) (hFR.circleIntegrable hR.le)
  let K := fun (z w : ℂ) => (w-z)⁻¹ • F w
  have hK : ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (sphere c R ×ˢ sphere c r) := by
    have hS : ContinuousOn (fun p : ℂ × ℂ => p.2-p.1) (sphere c R ×ˢ sphere c r) :=
      (continuous_snd.sub continuous_fst).continuousOn
    exact (hS.inv₀ (fun p hp => hdiff hp.1 hp.2)).smul
      (hFr.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have hInner (z : ℂ) (hz : z ∈ sphere c R) :
      F z*Q = -normalizedCircle (K z) c r := by
    let J := fun w : ℂ => (w-z)⁻¹ • F z
    have hEq : EqOn (fun w => F z*F w) (fun w => J w-K z w) (sphere c r) := by
      intro w hw
      have hId := angularResolvent_identity
        (h z (sphere_inside_annulus hrR.le (Or.inl hz))).1
        (h w (sphere_inside_annulus hrR.le (Or.inr hw))).1
        (h z (sphere_inside_annulus hrR.le (Or.inl hz))).2
        (h w (sphere_inside_annulus hrR.le (Or.inr hw))).2
      change F z-F w = (w-z) • (F z*F w) at hId
      change F z*F w = (w-z)⁻¹ • F z-(w-z)⁻¹ • F w
      apply coefficientEnd_ext
      intro u j
      have he := congrArg (fun T : CoefficientEnd => T u j) hId
      change (F z u-F w u : AngularCoefficients) j =
        ((w-z) • F z (F w u) : AngularCoefficients) j at he
      rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at he
      change F z (F w u) j =
        ((w-z)⁻¹ • F z u-(w-z)⁻¹ • F w u : AngularCoefficients) j
      rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,← mul_sub,he,← mul_assoc,inv_mul_cancel₀ (hdiff hz hw),one_mul]
    have hJ : CircleIntegrable J c r :=
      (((continuousOn_id.sub continuousOn_const).inv₀
        (fun _ hw => hdiff hz hw)).smul continuousOn_const).circleIntegrable hr.le
    have hKz : CircleIntegrable (K z) c r :=
      (hK.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => ⟨hz,hw⟩)).circleIntegrable hr.le
    have hzn : z ∉ sphere c r := fun hw => hdiff hz hw (sub_self z)
    have hzb : z ∉ ball c r := by
      intro hb
      exact (not_lt_of_ge hrR.le) ((mem_sphere.mp hz) ▸ mem_ball.mp hb)
    rw [hQR,normalizedCircle_congr hr.le hEq,← normalizedCircle_sub hJ hKz]
    change normalizedCircle (fun w => (w-z)⁻¹ • F z) c r - _ = _
    rw [normalizedCircle_inv_smul hr hzn,ite_eq_right hzb,zero_sub]
  have hOuter (w : ℂ) (hw : w ∈ sphere c r) :
      normalizedCircle (fun z => K z w) c R = -(F w) := by
    have hws : w ∉ sphere c R := fun hz => hdiff hz hw (sub_self w)
    have hwb : w ∈ ball c R := mem_ball.mpr ((mem_sphere.mp hw).trans_lt hrR)
    have he : EqOn (fun z => K z w) (fun z => -( (z-w)⁻¹ • F w)) (sphere c R) := by
      intro z _
      apply coefficientEnd_ext
      intro u j
      change ((w-z)⁻¹ • F w u : AngularCoefficients) j =
        (-((z-w)⁻¹ • F w u) : AngularCoefficients) j
      rw [lp.coeFn_neg,Pi.neg_apply,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,← neg_mul,← inv_neg,neg_sub]
    rw [normalizedCircle_congr hR.le he,normalizedCircle_neg,normalizedCircle_inv_smul hR hws,
      ite_eq_left hwb]
  change P*P = P
  rw [show P*P = P*Q from congrArg (fun T => P*T) hPQ,hI,
    normalizedCircle_congr hR.le hInner]
  rw [normalizedCircle_neg,normalizedCircle_swap hr.le hR.le hK,
    normalizedCircle_congr hr.le hOuter,normalizedCircle_neg,neg_neg]
  exact hPQ.symm

end
end ExtremalKerr.AngularSpectral
