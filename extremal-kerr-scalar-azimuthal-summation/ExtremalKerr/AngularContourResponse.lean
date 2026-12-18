import ExtremalKerr.AngularContour
import ExtremalKerr.HolomorphicIntegral

/-! Holomorphy of angular contour responses and their value on simple eigenvectors. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology Classical

theorem normalizedCircle_parameter_hol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ → E} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ sphere c r))
    (hHol : ∀ z ∈ sphere c r, DifferentiableOn ℂ (fun p => F p z) U) :
    DifferentiableOn ℂ (fun p => normalizedCircle (F p) c r) U := by
  intro p hp
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let K := closedBall p (d/2) ×ˢ sphere c r
  let V := ball p (d/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKU : K ⊆ U ×ˢ sphere c r := fun z hz =>
    ⟨hball (closedBall_subset_ball (half_lt_self hd) hz.1),hz.2⟩
  have hVU : V ⊆ U := fun w hw =>
    hball (closedBall_subset_ball (half_lt_self hd) (ball_subset_closedBall hw))
  have hKN : K.Nonempty := ⟨(p,circleMap c r 0),mem_closedBall_self (half_pos hd).le,circleMap_mem_sphere c hr 0⟩
  obtain ⟨v,_,hMax⟩ := hK.exists_isMaxOn hKN (hF.norm.mono hKU)
  let g := fun (w : ℂ) (t : ℝ) => if w ∈ U then deriv (circleMap c r) t • F w (circleMap c r t) else 0
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  have hg (w : ℂ) : AEStronglyMeasurable (g w) μ := by
    by_cases hw : w ∈ U
    · have hW : Continuous (fun t => F w (circleMap c r t)) :=
        continuousOn_univ.mp (hF.comp
          (continuous_const.prodMk (continuous_circleMap c r)).continuousOn
          (fun t _ => ⟨hw,circleMap_mem_sphere c hr t⟩))
      have hD : Continuous (fun t : ℝ => deriv (circleMap c r) t) := by
        simp_rw [deriv_circleMap]
        exact (continuous_circleMap 0 r).mul continuous_const
      have hCont : Continuous (fun t => deriv (circleMap c r) t • F w (circleMap c r t)) :=
        hD.smul hW
      rw [show g w = (fun t => deriv (circleMap c r) t • F w (circleMap c r t)) by
        funext t; exact ite_eq_left hw]
      exact hCont.aestronglyMeasurable
    · simp only [g,ite_eq_right hw]
      exact aestronglyMeasurable_const
  have hi : DifferentiableOn ℂ (fun w => ∫ t, g w t ∂μ) V := by
    apply Radial.Endpoint.differentiable_integral isOpen_ball hg (integrable_const (r*‖F v.1 v.2‖))
    apply Eventually.of_forall
    intro t
    have hz := circleMap_mem_sphere c hr t
    constructor
    · apply (((differentiableOn_const (deriv (circleMap c r) t)).smul (hHol _ hz)).mono hVU).congr
      intro w hw
      exact ite_eq_left (hVU hw)
    · intro w hw
      dsimp only [g]
      rw [ite_eq_left (hVU hw),norm_smul,deriv_circleMap,norm_mul,norm_I,mul_one,
        norm_circleMap_zero,abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (hMax (show (w,circleMap c r t) ∈ K from
        ⟨ball_subset_closedBall hw,hz⟩)) hr
  have hI := ((differentiableOn_const ((2*π*I : ℂ)⁻¹)).smul hi).congr
    (f₁ := fun w => normalizedCircle (F w) c r) (by
      intro w hw
      unfold normalizedCircle circleIntegral
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      congr 1
      simp only [g,ite_eq_left (hVU hw),μ])
  exact ((hI.differentiableAt (ball_mem_nhds p (half_pos hd))).differentiableWithinAt)

def angularContourResponse (m : ℤ) (V : ℂ → CoefficientEnd) (F : ℂ → ℂ → ℂ)
    (c : ℂ) (r : ℝ) (ζ : ℂ) : CoefficientEnd :=
  normalizedCircle (fun ν => F ζ ν • angularResolvent m (V ζ) ν) c r

theorem angularContourResponse_hol {U : Set ℂ} (hU : IsOpen U) (m : ℤ) (V : ℂ → CoefficientEnd)
    {F : ℂ → ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hV : DifferentiableOn ℂ V U)
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ζ ∈ U, ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (V ζ) ν))
    (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ sphere c r))
    (hFH : ∀ ν ∈ sphere c r, DifferentiableOn ℂ (fun ζ => F ζ ν) U) :
    DifferentiableOn ℂ (angularContourResponse m V F c r) U := by
  apply normalizedCircle_parameter_hol hU hr
  · apply hF.smul
    intro p hp
    have hv := (hV.differentiableAt (hU.mem_nhds hp.1)).comp p differentiableAt_fst
    exact (angularResolvent_differentiableAt (ν := Prod.snd) (V := V ∘ Prod.fst)
      differentiableAt_snd hv (hSep _ hp.2) (hUnit _ hp.1 _ hp.2)).continuousAt.continuousWithinAt
  · intro ν hν
    apply (hFH ν hν).smul
    intro ζ hζ
    exact (angularResolvent_differentiableAt (ν := fun _ => ν) (V := V) (differentiableAt_const _)
      (hV.differentiableAt (hU.mem_nhds hζ)) (hSep _ hν) (hUnit _ hζ _ hν)).differentiableWithinAt

theorem angularResolvent_eigenvector {m : ℤ} {V : CoefficientEnd} {ν lam : ℂ}
    (hSep : uniformlySeparated m ν) (hUnit : IsUnit (neumannFactor m V ν)) (hn : ν ≠ lam)
    (u : AngularCoefficients) (hu : SphericalDomain m u)
    (hEig : sphericalOperator m u hu+V u = lam • u) :
    angularResolvent m V ν u = (ν-lam)⁻¹ • u := by
  have hP : angularPencil m V ν u hu = (ν-lam) • u := by
    unfold angularPencil
    rw [sub_smul,← hEig]
    abel
  have hh := angularResolvent_left hSep hUnit u hu
  rw [hP,map_smul] at hh
  calc
    _ = (ν-lam)⁻¹ • ((ν-lam) • angularResolvent m V ν u) :=
      (inv_smul_smul₀ (sub_ne_zero.mpr hn) _).symm
    _ = _ := congrArg (fun v : AngularCoefficients => (ν-lam)⁻¹ • v) hh

theorem angularContourResponse_eigenvector (m : ℤ) (V : CoefficientEnd)
    {F : ℂ → ℂ} {c lam : ℂ} {r : ℝ} (hlam : lam ∈ ball c r) (hF : DiffContOnCl ℂ F (ball c r))
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ν ∈ sphere c r, IsUnit (neumannFactor m V ν))
    (u : AngularCoefficients) (hu : SphericalDomain m u)
    (hEig : sphericalOperator m u hu+V u = lam • u) :
    normalizedCircle (fun ν => F ν • angularResolvent m V ν) c r u = F lam • u := by
  have hr : 0 < r := (dist_nonneg).trans_lt (mem_ball.mp hlam)
  have hG : ContinuousOn (angularResolvent m V) (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hFs : ContinuousOn F (sphere c r) :=
    hF.continuousOn.mono (by rw [closure_ball _ hr.ne']; exact sphere_subset_closedBall)
  have hI : CircleIntegrable (fun ν => F ν • angularResolvent m V ν) c r :=
    (hFs.smul hG).circleIntegrable hr.le
  change (ContinuousLinearMap.apply ℂ AngularCoefficients u)
    (normalizedCircle (fun ν => F ν • angularResolvent m V ν) c r) = _
  rw [normalizedCircle_map (ContinuousLinearMap.apply ℂ AngularCoefficients u) hI]
  have hEq : EqOn (fun z => (ContinuousLinearMap.apply ℂ AngularCoefficients u)
      (F z • angularResolvent m V z)) (fun z => ((z-lam)⁻¹ * F z) • u) (sphere c r) := by
    intro z hz
    have hn : z ≠ lam := fun h => not_lt_of_ge (mem_sphere.mp hz).ge (h ▸ mem_ball.mp hlam)
    change F z • angularResolvent m V z u = _
    rw [angularResolvent_eigenvector (hSep z hz) (hUnit z hz) hn u hu hEig,smul_smul,mul_comm]
  rw [normalizedCircle_congr hr.le hEq]
  unfold normalizedCircle
  rw [circleIntegral.integral_smul_const,smul_smul]
  exact congrArg (fun z : ℂ => z • u) (hF.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hlam)

end
end ExtremalKerr.AngularSpectral
