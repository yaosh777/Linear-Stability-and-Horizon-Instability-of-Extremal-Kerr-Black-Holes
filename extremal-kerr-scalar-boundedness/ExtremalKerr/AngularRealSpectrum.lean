import ExtremalKerr.AngularContourComparison
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Orthonormal angular modes and the contour response at real frequency. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set MeasureTheory
open scoped InnerProductSpace BigOperators ComplexConjugate

set_option maxHeartbeats 550000 in
/-- A finite regular contour range of a symmetric spherical perturbation
has an orthonormal basis with real eigenvalues inside the contour. -/
theorem angularContour_symmetric_eigenbasis (m : ℤ) (V : CoefficientEnd)
    (hSym : V.toLinearMap.IsSymmetric) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hFinite : FiniteDimensional ℂ
      (LinearMap.range (normalizedCircle (angularResolvent m V) c r).toLinearMap)) :
    let P := normalizedCircle (angularResolvent m V) c r
    let S := LinearMap.range P.toLinearMap
    let d := Module.finrank ℂ S
    ∃ (e : OrthonormalBasis (Fin d) ℂ S) (lam : Fin d → ℝ), ∀ i,
      (lam i:ℂ) ∈ ball c r ∧ ∃ h : SphericalDomain m (e i : AngularCoefficients),
        sphericalOperator m (e i) h + V (e i) = (lam i:ℂ) • (e i : AngularCoefficients) := by
  let P := normalizedCircle (angularResolvent m V) c r
  let S := LinearMap.range P.toLinearMap
  let _ : FiniteDimensional ℂ S := hFinite
  have hP : P*P = P := angularContour_projection hr hSep hUnit
  obtain ⟨A,_,hA⟩ := angularContour_restrict hr.le hSep hUnit hP
  have hAS : A.toLinearMap.IsSymmetric := by
    intro u v
    obtain ⟨hu,he⟩ := hA u
    obtain ⟨hv,he'⟩ := hA v
    change ⟪(A u : AngularCoefficients),(v : AngularCoefficients)⟫_ℂ =
      ⟪(u : AngularCoefficients),(A v : AngularCoefficients)⟫_ℂ
    rw [← he,← he',inner_add_left,inner_add_right,sphericalOperator_inner_symm m _ _ hu hv]
    exact congrArg (fun z => ⟪(u : AngularCoefficients),sphericalOperator m v hv⟫_ℂ+z) (hSym u v)
  let e := hAS.eigenvectorBasis (n := Module.finrank ℂ S) rfl
  let lam := hAS.eigenvalues (n := Module.finrank ℂ S) rfl
  refine ⟨e,lam,?_⟩
  intro i
  obtain ⟨hi,hAi⟩ := hA (e i)
  have hEig : sphericalOperator m (e i) hi+V (e i) = (lam i:ℂ) • (e i : AngularCoefficients) :=
    hAi.trans (congrArg Subtype.val (hAS.apply_eigenvectorBasis rfl i))
  have hNi : ‖(e i : AngularCoefficients)‖ = 1 := e.orthonormal.1 i
  have hne : (e i : AngularCoefficients) ≠ 0 := norm_ne_zero_iff.mp (by rw [hNi]; norm_num)
  exact ⟨angularEigenvector_mem_ball hr hSep hUnit hi hne (projection_fixed hP (e i).property) hEig,hi,hEig⟩

private theorem angularResolvent_inner_eigenvector (m : ℤ) (V : CoefficientEnd)
    (hSym : V.toLinearMap.IsSymmetric) {z : ℂ} {l : ℝ}
    (hSep : uniformlySeparated m z) (hUnit : IsUnit (neumannFactor m V z)) (hne : z ≠ (l:ℂ))
    {e : AngularCoefficients} (he : SphericalDomain m e)
    (hEig : sphericalOperator m e he+V e = (l:ℂ) • e) (B : AngularCoefficients) :
    ⟪e,angularResolvent m V z B⟫_ℂ = (z-(l:ℂ))⁻¹ * ⟪e,B⟫_ℂ := by
  let w := angularResolvent m V z B
  have hw : SphericalDomain m w := angularResolvent_domain hSep B
  have hR : z • w-sphericalOperator m w hw-V w = B := angularResolvent_right hSep hUnit B
  have hS : ⟪e,sphericalOperator m w hw⟫_ℂ+⟪e,V w⟫_ℂ = (l:ℂ)*⟪e,w⟫_ℂ := by
    rw [← sphericalOperator_inner_symm m e w he hw]
    have hV : ⟪e,V w⟫_ℂ = ⟪V e,w⟫_ℂ := (hSym e w).symm
    rw [hV,← inner_add_left,hEig,inner_smul_left,conj_ofReal]
  have h := congrArg (fun x : AngularCoefficients => ⟪e,x⟫_ℂ) hR
  simp only [inner_sub_right,inner_smul_right] at h
  change ⟪e,w⟫_ℂ = (z-(l:ℂ))⁻¹ * ⟪e,B⟫_ℂ
  rw [← div_eq_inv_mul,eq_div_iff (sub_ne_zero.mpr hne)]
  linear_combination h+hS

set_option maxHeartbeats 550000 in
/-- In a symmetric finite spectral subspace, the vector contour integral
is the finite sum of its eigenmode responses. -/
theorem angularContour_symmetric_response (m : ℤ) (V : CoefficientEnd)
    (hSym : V.toLinearMap.IsSymmetric) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ (LinearMap.range (normalizedCircle (angularResolvent m V) c r).toLinearMap))
    (lam : ι → ℝ) (hl : ∀ i, (lam i:ℂ) ∈ ball c r)
    (hEig : ∀ i, ∃ h : SphericalDomain m (e i : AngularCoefficients),
      sphericalOperator m (e i) h+V (e i) = (lam i:ℂ) • (e i : AngularCoefficients))
    {B : ℂ → AngularCoefficients} (hB : DiffContOnCl ℂ B (ball c r)) :
    normalizedCircle (fun z => angularResolvent m V z (B z)) c r =
      ∑ i, ⟪(e i : AngularCoefficients),B (lam i:ℂ)⟫_ℂ • (e i : AngularCoefficients) := by
  let R := angularResolvent m V
  let P := normalizedCircle R c r
  let S := LinearMap.range P.toLinearMap
  let W := normalizedCircle (fun z => R z (B z)) c r
  let w : S := ⟨W,angularContour_holomorphicSource_mem_range hr hSep hUnit hB⟩
  have hRc : ContinuousOn R (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hs : sphere c r ⊆ closure (ball c r) := by
    rw [closure_ball c hr.ne']
    exact sphere_subset_closedBall
  have hInt := (hRc.clm_apply (hB.continuousOn.mono hs)).circleIntegrable hr.le
  have hCoeff (i : ι) : ⟪(e i : AngularCoefficients),W⟫_ℂ =
      ⟪(e i : AngularCoefficients),B (lam i:ℂ)⟫_ℂ := by
    let L := innerSL ℂ (e i : AngularCoefficients)
    let F := fun z => L (B z)
    obtain ⟨hi,he⟩ := hEig i
    have hF : DiffContOnCl ℂ F (ball c r) :=
      ⟨L.differentiable.comp_differentiableOn hB.1,L.continuous.comp_continuousOn hB.2⟩
    have hEq : EqOn (fun z => L (R z (B z))) (fun z => (z-(lam i:ℂ))⁻¹ • F z) (sphere c r) := by
      intro z hz
      have hne : z ≠ (lam i:ℂ) := ne_of_mem_of_not_mem hz fun h =>
        (mem_sphere.mp h).not_lt (mem_ball.mp (hl i))
      exact angularResolvent_inner_eigenvector m V hSym (hSep z hz) (hUnit z hz) hne hi he (B z)
    change L (normalizedCircle (fun z => R z (B z)) c r) = F (lam i:ℂ)
    rw [normalizedCircle_map L hInt,normalizedCircle_congr hr.le hEq]
    exact hF.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hl i)
  change W = _
  have hSum := congrArg S.subtype (e.sum_repr' w)
  rw [map_sum] at hSum
  refine hSum.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [map_smul]
  change ⟪(e i : AngularCoefficients),W⟫_ℂ • (e i : AngularCoefficients) = _
  rw [hCoeff]

end
end ExtremalKerr.AngularSpectral
