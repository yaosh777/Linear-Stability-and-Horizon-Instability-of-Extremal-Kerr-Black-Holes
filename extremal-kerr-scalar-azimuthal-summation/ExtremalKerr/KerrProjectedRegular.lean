import ExtremalKerr.KerrProjectedSource

/-! The contour-projected radial response to compactly supported angular-valued forcing. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set Metric
open Radial.Entire

local instance kerrProjectedRegularRealSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance kerrProjectedRegularScalarTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

/-- The contour action on a jointly continuous angular source is holomorphic
when the source is holomorphic in frequency on the contour. -/
theorem angularContour_vector_regular (m : ℤ) {V : ℂ → CoefficientEnd}
    (hV : Differentiable ℂ V) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K)
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ζ ∈ K, ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (V ζ) ν))
    {B : ℂ → ℂ → AngularCoefficients}
    (hB : ContinuousOn (fun p : ℂ × ℂ => B p.1 p.2) (K ×ˢ sphere c r))
    (hBHol : ∀ ν ∈ sphere c r, DifferentiableOn ℂ (B · ν) U) :
    let W := fun ζ => normalizedCircle (fun ν => angularResolvent m (V ζ) ν (B ζ ν)) c r
    ContinuousOn W K ∧ DifferentiableOn ℂ W U := by
  let F := fun ζ ν => angularResolvent m (V ζ) ν (B ζ ν)
  have hF : ContinuousOn (fun q : ℂ × ℂ => F q.1 q.2) (K ×ˢ sphere c r) :=
    (angularResolvent_joint m hV hSep hUnit).clm_apply hB
  refine ⟨normalizedCircle_parameter_continuous hK hr hF,?_⟩
  apply normalizedCircle_parameter_hol hU hr (hF.mono (prod_mono_left hUK))
  intro ν hν
  have hR : DifferentiableOn ℂ (fun ζ => angularResolvent m (V ζ) ν) U := by
    intro ζ hζ
    exact (angularResolvent_differentiableAt (ν := fun _ => ν) (V := V)
      (differentiableAt_const ν) hV.differentiableAt (hSep ν hν)
      (hUnit ζ (hUK hζ) ν hν)).differentiableWithinAt
  exact hR.clm_apply (hBHol ν hν)

/-- A continuous vector source on a family of regular circles gives a
continuous graph coordinate for the angular part of the contour response. -/
theorem angularContour_vector_graph_action (m : ℤ) {V : ℂ → CoefficientEnd}
    (hV : Differentiable ℂ V) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {K : Set ℂ} (hK : IsCompact K)
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ζ ∈ K, ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (V ζ) ν))
    {B : ℂ → ℂ → AngularCoefficients}
    (hB : ContinuousOn (fun p : ℂ × ℂ => B p.1 p.2) (K ×ˢ sphere c r)) :
    let F := fun ζ ν => angularResolvent m (V ζ) ν (B ζ ν)
    let W := fun ζ => normalizedCircle (F ζ) c r
    let A := fun ζ => normalizedCircle (fun ν => ν • F ζ ν - V ζ (F ζ ν) - B ζ ν) c r
    ContinuousOn A K ∧
      ∀ ζ ∈ K, ∃ hDom : SphericalDomain m (W ζ), sphericalOperator m (W ζ) hDom = A ζ := by
  let F := fun ζ ν => angularResolvent m (V ζ) ν (B ζ ν)
  let G := fun ζ ν => ν • F ζ ν - V ζ (F ζ ν) - B ζ ν
  let W := fun ζ => normalizedCircle (F ζ) c r
  let A := fun ζ => normalizedCircle (G ζ) c r
  have hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (K ×ˢ sphere c r) :=
    (angularResolvent_joint m hV hSep hUnit).clm_apply hB
  have hVT : Continuous (fun p : ℂ × ℂ => V p.1) := hV.continuous.comp continuous_fst
  have hG : ContinuousOn (fun p : ℂ × ℂ => G p.1 p.2) (K ×ˢ sphere c r) :=
    ((continuous_snd.continuousOn.smul hF).sub (hVT.continuousOn.clm_apply hF)).sub hB
  refine ⟨normalizedCircle_parameter_continuous hK hr hG,?_⟩
  intro ζ hζ
  have hSlice : MapsTo (fun ν : ℂ => (ζ,ν)) (sphere c r) (K ×ˢ sphere c r) :=
    fun _ hν => ⟨hζ,hν⟩
  have hC : Continuous (fun ν : ℂ => (ζ,ν)) := continuous_const.prodMk continuous_id
  have hFi : CircleIntegrable (F ζ) c r := (hF.comp hC.continuousOn hSlice).circleIntegrable hr
  have hGi : CircleIntegrable (G ζ) c r := (hG.comp hC.continuousOn hSlice).circleIntegrable hr
  have hEq (j : ℕ) : A ζ j = (sphericalValue m j:ℂ)*W ζ j := by
    let L := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
    have he : EqOn (fun ν => L (G ζ ν)) (fun ν => (sphericalValue m j:ℂ) • L (F ζ ν))
        (sphere c r) := by
      intro ν hν
      have hR := angularResolvent_right (hSep ν hν) (hUnit ζ hζ ν hν) (B ζ ν)
      have hR' := congrArg (fun x : AngularCoefficients => x j) hR
      change (ν • F ζ ν - sphericalOperator m (F ζ ν) _ - V ζ (F ζ ν) :
        AngularCoefficients) j = B ζ ν j at hR'
      change (ν • F ζ ν - V ζ (F ζ ν) - B ζ ν : AngularCoefficients) j =
        (sphericalValue m j:ℂ)*F ζ ν j
      simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
        sphericalOperator_apply] at hR' ⊢
      linear_combination hR'
    change L (normalizedCircle (G ζ) c r) = (sphericalValue m j:ℂ) • L (normalizedCircle (F ζ) c r)
    rw [normalizedCircle_map L hGi,normalizedCircle_congr hr he,normalizedCircle_map L hFi]
    unfold normalizedCircle
    rw [circleIntegral.integral_smul,smul_comm]
  have hd : SphericalDomain m (W ζ) := by
    unfold SphericalDomain
    rw [show (fun j => (sphericalValue m j:ℂ)*W ζ j) = ⇑(A ζ) from funext fun j => (hEq j).symm]
    exact lp.memℓp _
  refine ⟨hd,?_⟩
  apply lp.ext
  exact funext fun j => (hEq j).symm

theorem angularContour_vector_graph (m : ℤ) {V : ℂ → CoefficientEnd}
    (hV : Differentiable ℂ V) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {K : Set ℂ} (hK : IsCompact K)
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ζ ∈ K, ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (V ζ) ν))
    {B : ℂ → ℂ → AngularCoefficients}
    (hB : ContinuousOn (fun p : ℂ × ℂ => B p.1 p.2) (K ×ˢ sphere c r)) :
    let W := fun ζ => normalizedCircle (fun ν => angularResolvent m (V ζ) ν (B ζ ν)) c r
    ∃ A : ℂ → AngularCoefficients, ContinuousOn A K ∧
      ∀ ζ ∈ K, ∃ hDom : SphericalDomain m (W ζ), sphericalOperator m (W ζ) hDom = A ζ :=
  ⟨_,angularContour_vector_graph_action m hV hr hK hSep hUnit hB⟩

set_option maxHeartbeats 1000000 in
/-- Compact radial source integration preserves the regular frequency dependence of a contour. -/
theorem kerrContourSource_regular {M : ℝ} (hM : 0 < M) (m : ℤ) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K)
    (hIm : ∀ ζ ∈ U, 0 < ζ.im)
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ζ ∈ K, ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    (hReg : K ×ˢ sphere c r ⊆ kerrModeRegular hM (m:ℝ))
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (K ×ˢ univ))
    (hJHol : ∀ x : ℝ, DifferentiableOn ℂ (J · x) U) {a b : ℝ}
    (hSupport : ∀ ζ ∈ K, ∀ x ∉ Icc a b, J ζ x = 0) (y : ℝ) :
    ContinuousOn (fun ζ => kerrContourSource hM m c r ζ (J ζ) y) K ∧
    DifferentiableOn ℂ (fun ζ => kerrContourSource hM m c r ζ (J ζ) y) U := by
  let K' := K ×ˢ sphere c r
  let G := fun ζ ν => kerrModeResponse hM (m:ℝ) (ζ,ν) (J ζ) y
  let V := kerrModePotential M m
  have hV : Differentiable ℂ V := kerrAngularPerturbation_hol M _
  have hJ' : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => J q.1.1 q.2) (K' ×ˢ univ) :=
    hJ.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn (fun _ hq => ⟨hq.1.1,hq.2⟩)
  have hJoint : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => kerrModeResponse hM (m:ℝ) p.1 (J p.1.1) p.2)
      (K' ×ˢ {y}) :=
    kerrModeResponse_joint hM (m:ℝ) (hK.prod (isCompact_sphere c r)) isCompact_singleton hReg hJ'
      (fun _ hq => hSupport _ hq.1)
  let atY := fun q : ℂ × ℂ => (q,y)
  have hAtY : Continuous atY := continuous_id.prodMk continuous_const
  have hAtYMaps : MapsTo atY K' (K' ×ˢ {y}) := fun q hq =>
    ⟨hq,mem_singleton y⟩
  have hG : ContinuousOn (fun q : ℂ × ℂ => G q.1 q.2) K' := by
    change ContinuousOn ((fun p : (ℂ × ℂ) × ℝ => kerrModeResponse hM (m:ℝ) p.1 (J p.1.1) p.2) ∘ atY) K'
    exact hJoint.comp hAtY.continuousOn hAtYMaps
  apply angularContour_vector_regular m hV hr hK hU hUK hSep hUnit hG
  intro ν hν
  exact kerrModeResponse_hol_path hM (m:ℝ) y hK hU hUK continuousOn_id continuousOn_const
    differentiableOn_id (differentiableOn_const ν) hIm
    (fun p hp => hReg ⟨hp,hν⟩) hJ hJHol hSupport

end
end ExtremalKerr.AngularSpectral
