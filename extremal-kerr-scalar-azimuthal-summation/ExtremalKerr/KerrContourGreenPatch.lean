import ExtremalKerr.KerrContourGreenCenter
import ExtremalKerr.AngularContourInterior

/-! Actual radial Green weights on local angular contours, including the ordinary real boundary. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set MeasureTheory Filter
open Radial.Entire
open scoped Real Topology

theorem normalizedCircle_parameter_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set ℂ} (hU : IsCompact U) {F : ℂ → ℂ → E} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ sphere c r)) :
    ContinuousOn (fun p => normalizedCircle (F p) c r) U := by
  by_cases hU' : U.Nonempty
  · have hK := hU.prod (isCompact_sphere c r)
    obtain ⟨p,hp⟩ := hU'
    have hKN : (U ×ˢ sphere c r).Nonempty := ⟨(p,circleMap c r 0),hp,circleMap_mem_sphere c hr 0⟩
    obtain ⟨q,_,hMax⟩ := hK.exists_isMaxOn hKN hF.norm
    let g := fun (p : ℂ) (t : ℝ) => deriv (circleMap c r) t • F p (circleMap c r t)
    let μ := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
    have hD : Continuous (fun t : ℝ => deriv (circleMap c r) t) := by
      simp_rw [deriv_circleMap]
      exact (continuous_circleMap 0 r).mul continuous_const
    have hg (p : ℂ) (hp : p ∈ U) : AEStronglyMeasurable (g p) μ := by
      have hFp : Continuous (fun t => F p (circleMap c r t)) :=
        hF.comp_continuous (continuous_const.prodMk (continuous_circleMap c r))
          (fun t => ⟨hp,circleMap_mem_sphere c hr t⟩)
      exact (hD.smul hFp).aestronglyMeasurable
    have hbound (p : ℂ) (hp : p ∈ U) (t : ℝ) : ‖g p t‖ ≤ r * ‖F q.1 q.2‖ := by
      dsimp [g]
      rw [norm_smul,deriv_circleMap,norm_mul,norm_I,mul_one,norm_circleMap_zero,abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (hMax (show (p,circleMap c r t) ∈ U ×ˢ sphere c r from
        ⟨hp,circleMap_mem_sphere c hr t⟩)) hr
    have hcont (t : ℝ) : ContinuousOn (fun p => g p t) U :=
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp,circleMap_mem_sphere c hr t⟩)).const_smul _
    have hi : ContinuousOn (fun p => ∫ t, g p t ∂μ) U :=
      continuousOn_of_dominated hg (fun p hp => Eventually.of_forall (hbound p hp))
        (integrable_const _) (Eventually.of_forall hcont)
    apply ((continuousOn_const (c := ((2*π*I : ℂ)⁻¹))).smul hi).congr
    intro p _
    change (2*π*I : ℂ)⁻¹ • (∫ t in (0:ℝ)..2*π, g p t) =
      (2*π*I : ℂ)⁻¹ • (∫ t, g p t ∂μ)
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  · exact (not_nonempty_iff_eq_empty.mp hU') ▸ continuousOn_empty _

theorem angularResolvent_joint (m : ℤ) {V : ℂ → CoefficientEnd} (hV : Differentiable ℂ V)
    {U : Set ℂ} {c : ℂ} {r : ℝ}
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ p ∈ U, ∀ z ∈ sphere c r, IsUnit (neumannFactor m (V p) z)) :
    ContinuousOn (fun p : ℂ × ℂ => angularResolvent m (V p.1) p.2) (U ×ˢ sphere c r) :=
  fun p hp =>
    (angularResolvent_differentiableAt (ν := Prod.snd) (V := V ∘ Prod.fst)
      differentiableAt_snd (hV.differentiableAt.comp p differentiableAt_fst)
      (hSep p.2 hp.2) (hUnit p.1 hp.1 p.2 hp.2)).continuousAt.continuousWithinAt

theorem angularContour_persistent {m : ℤ} {V : ℂ → CoefficientEnd} (hV : Continuous V)
    {ζ c : ℂ} {r : ℝ} (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (V ζ) z)) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ ball ζ d, ∀ z ∈ sphere c r,
      IsUnit (neumannFactor m (V p) z) := by
  let S := {z : ℂ | uniformlySeparated m z}
  let F := fun p : ℂ × ℂ => neumannFactor m (V p.1) p.2
  let K := Prod.snd ⁻¹' S ∩ F ⁻¹' {T | IsUnit T}
  have hF : ContinuousOn F (Prod.snd ⁻¹' S) := by
    have hR : ContinuousOn (fun p : ℂ × ℂ => freeResolvent m p.2) (Prod.snd ⁻¹' S) :=
      (freeResolvent_hol m).continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp)
    exact continuousOn_const.sub ((hV.comp continuous_fst).continuousOn.mul hR)
  have hK : IsOpen K := hF.isOpen_inter_preimage ((uniformlySeparated_open m).preimage continuous_snd) Units.isOpen
  have hSub : {ζ} ×ˢ sphere c r ⊆ K := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    have he : p = ζ := mem_singleton_iff.mp (show p ∈ {ζ} from hp)
    subst p
    exact ⟨hSep z hz,hUnit z hz⟩
  obtain ⟨U,W,hU,_,hζ,hW,hUW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere c r) hK hSub
  obtain ⟨d,hd,hdU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hζ (mem_singleton ζ)))
  refine ⟨d,hd,?_⟩
  intro p hp z hz
  have h : (p,z) ∈ K := hUW (show (p,z) ∈ U ×ˢ W from ⟨hdU hp,hW hz⟩)
  exact h.2

/-- The angular projection varies continuously in operator norm near a
frequency where its contour is regular. -/
theorem angularContour_parameter_continuousAt {m : ℤ} {V : ℂ → CoefficientEnd}
    (hV : Differentiable ℂ V) {ζ c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (V ζ) z)) :
    ContinuousAt (fun ω => normalizedCircle (angularResolvent m (V ω)) c r) ζ := by
  obtain ⟨d,hd,hReg⟩ := angularContour_persistent hV.continuous hSep hUnit
  have hU (ω : ℂ) (hω : ω ∈ closedBall ζ (d/2)) :=
    hReg ω (closedBall_subset_ball (half_lt_self hd) hω)
  have hC := normalizedCircle_parameter_continuous (isCompact_closedBall ζ (d/2))
    (F := fun ω z => angularResolvent m (V ω) z) (c := c) hr (angularResolvent_joint m hV hSep hU)
  exact hC.continuousAt (closedBall_mem_nhds _ (half_pos hd))

/-- A local frequency neighborhood with a genuine angular contour about the base eigenvalue. -/
theorem angularContour_kerrGreen_local {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ ν c : ℂ} {r : ℝ}
    (hp : (ζ,ν) ∈ kerrModeParameters M (m:ℝ)) (hν : ν ∈ ball c r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    (hP : let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r; P*P = P)
    (hFin : FiniteDimensional ℂ
      (LinearMap.range (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap))
    (u : AngularCoefficients) (hNorm : ‖u‖ = 1)
    (hu : u ∈ LinearMap.range
      (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap)
    (he : normalizedCircle (fun z => z • angularResolvent m (kerrModePotential M m ζ) z) c r u = ν • u) :
    ∃ d s : ℝ, 0 < d ∧ 0 < s ∧
      (∀ z ∈ sphere ν s, uniformlySeparated m z) ∧
      (∀ ω ∈ closedBall ζ d, ∀ z ∈ sphere ν s, IsUnit (neumannFactor m (kerrModePotential M m ω) z)) ∧
      (∀ ω ∈ closedBall ζ d, ∀ z ∈ closedBall ν s, 0 ≤ ω.im → (ω,z) ∈ kerrModeRegular hM (m:ℝ)) ∧
      ∀ y x : ℝ,
        let W := angularContourResponse m (kerrModePotential M m)
          (fun ω z => kerrModeGreen hM (m:ℝ) y x (ω,z)) ν s
        ContinuousOn W (closedBall ζ d ∩ {ω | 0 ≤ ω.im}) ∧
        DifferentiableOn ℂ W (ball ζ d ∩ {ω | 0 < ω.im}) ∧
        ∀ ω ∈ ball ζ d ∩ {ω | 0 < ω.im},
          DiffContOnCl ℂ (fun z => kerrModeGreen hM (m:ℝ) y x (ω,z)) (ball ν s) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hν)).le
  have hReg := angularContour_kerrModeRegular hM m hp hr hSep hUnit hP u hNorm hu he
  obtain ⟨ε,hε,hεReg⟩ := kerrModeRegular_product hM (m:ℝ) hReg
  obtain ⟨s,hs,hsε,hSep',hUnit'⟩ := angularContour_interior_small_circle hν hε hSep hUnit hP hFin
  have hV : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  obtain ⟨δ,hδ,hδU⟩ := angularContour_persistent hV.continuous hSep' hUnit'
  let d := min ε (δ/2)
  have hd : 0 < d := lt_min hε (half_pos hδ)
  have hAng (ω : ℂ) (hω : ω ∈ closedBall ζ d) (z : ℂ) (hz : z ∈ sphere ν s) :
      IsUnit (neumannFactor m (kerrModePotential M m ω) z) :=
    hδU ω (closedBall_subset_ball ((min_le_right ε (δ/2)).trans_lt (half_lt_self hδ)) hω) z hz
  have hRad (ω : ℂ) (hω : ω ∈ closedBall ζ d) (z : ℂ) (hz : z ∈ closedBall ν s) (hIm : 0 ≤ ω.im) :
      (ω,z) ∈ kerrModeRegular hM (m:ℝ) :=
    hεReg ω (closedBall_subset_closedBall (min_le_left ε _) hω) z (closedBall_subset_closedBall hsε.le hz) hIm
  refine ⟨d,s,hd,hs,hSep',hAng,hRad,?_⟩
  intro y x
  let L := closedBall ζ d ∩ {ω : ℂ | 0 ≤ ω.im}
  let U := ball ζ d ∩ {ω : ℂ | 0 < ω.im}
  let F := fun (ω z : ℂ) => kerrModeGreen hM (m:ℝ) y x (ω,z)
  have hLU : U ⊆ L := by
    intro ω h
    exact ⟨ball_subset_closedBall h.1,(show 0 < ω.im from h.2).le⟩
  have hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (L ×ˢ sphere ν s) :=
    (kerrModeGreen_joint hM (m:ℝ) y x).mono
      (fun p hp => hRad p.1 hp.1.1 p.2 (sphere_subset_closedBall hp.2) hp.1.2)
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  refine ⟨?_,?_,?_⟩
  · exact normalizedCircle_parameter_continuous
      ((isCompact_closedBall ζ d).inter_right (isClosed_le continuous_const Complex.continuous_im)) hs.le
      (hF.smul (angularResolvent_joint m hV hSep' (fun p hp => hAng p hp.1)))
  · apply angularContourResponse_hol hU m (kerrModePotential M m) hs.le hV.differentiableOn hSep'
      (fun p hp => hAng p (hLU hp).1) (hF.mono (prod_mono_left hLU))
    intro z hz
    exact kerrModeGreen_hol_path hM (m:ℝ) y x hU differentiableOn_id (differentiableOn_const z)
      (fun _ hp => hp.2) (fun ω hω => hRad ω (hLU hω).1 z (sphere_subset_closedBall hz) (show 0 < ω.im from hω.2).le)
  · intro ω hω
    refine ⟨?_,?_⟩
    · exact kerrModeGreen_hol_path hM (m:ℝ) y x isOpen_ball (differentiableOn_const ω) differentiableOn_id
        (fun _ _ => hω.2) (fun z hz => hRad ω (hLU hω).1 z (ball_subset_closedBall hz) (show 0 < ω.im from hω.2).le)
    · apply (kerrModeGreen_joint hM (m:ℝ) y x).comp (continuous_const.prodMk continuous_id).continuousOn
      intro z hz
      exact hRad ω (hLU hω).1 z (closure_ball_subset_closedBall hz) (show 0 < ω.im from hω.2).le

end
end ExtremalKerr.AngularSpectral
