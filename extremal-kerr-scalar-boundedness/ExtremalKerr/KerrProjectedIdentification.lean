import ExtremalKerr.KerrProjectedRestriction
import ExtremalKerr.KerrProjectedWeight

/-! Identification of the Green response by the forced equation and the transform weight. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set MeasureTheory
open Radial.Entire

local instance kerrIdentificationAmbientNormed : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance kerrIdentificationAmbientTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _
local instance kerrIdentificationRangeNormed (S : Submodule ℂ AngularCoefficients) : NormedSpace ℝ S :=
  NormedSpace.complexToReal
local instance kerrIdentificationRangeTower (S : Submodule ℂ AngularCoefficients) : IsScalarTower ℝ ℂ S :=
  IsScalarTower.restrictScalars ℝ ℂ _
local instance kerrIdentificationRangeContinuous (S : Submodule ℂ AngularCoefficients) : ContinuousSMul ℝ S where
  continuous_smul := (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- The Green contour is the unique weighted solution of the compactly forced
equation on a finite angular cluster. -/
theorem kerrContourSource_identify_weighted {M : ℝ} (hM : 0 < M) (m : ℤ) {c ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hζ : 0 < ζ.im)
    (hReg : ∀ ν ∈ closedBall c r, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    (hP : let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
          P*P = P)
    (hFin : FiniteDimensional ℂ (LinearMap.range
      (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) :
    let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
    let S := LinearMap.range P.toLinearMap
    let L : AngularCoefficients →L[ℂ] S := P.codRestrict S (fun x => ⟨x,rfl⟩)
    ∃ (A : S →L[ℂ] S),
      (∀ u : S, ∃ hu : SphericalDomain m (u : AngularCoefficients),
        sphericalOperator m u hu + kerrModePotential M m ζ u = (A u : AngularCoefficients)) ∧
      ∀ (u v : ℝ → S), (∀ y, HasDerivAt u (v y) y) →
        (∀ y, HasDerivAt v (L (J y) - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u y + A (u y)) y) →
        Integrable (fun y => ‖(kerrAxisWeight M ζ.im y:ℂ) • u y‖^2) →
        ∀ y,
          (u y : AngularCoefficients) = kerrContourSource hM m c r ζ J y ∧
          (v y : AngularCoefficients) = kerrContourSourceDeriv hM m c r ζ J y := by
  let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
  let S := LinearMap.range P.toLinearMap
  let : FiniteDimensional ℂ S := hFin
  let w := kerrAxisWeight M ζ.im
  have hw : Continuous w := by unfold w kerrAxisWeight; fun_prop
  obtain ⟨A,U,V,hAction,hA,hUV⟩ :=
    kerrContourSource_restricted_equation hM m hr hζ hReg hSep hUnit hP hJ hSupport
  refine ⟨A,hAction,?_⟩
  intro u v hu hv hI y
  have hU : Integrable fun s => ‖(w s:ℂ) • U s‖^2 := by
    apply (kerrContourSource_integrable_weighted hM m hr hζ hReg hSep hUnit hJ hSupport).congr
    refine Filter.Eventually.of_forall fun s => ?_
    dsimp only
    rw [← (hUV s).1]
    rfl
  have hc : Continuous (fun s => ‖(w s:ℂ) • (u s-U s)‖^2) := by
    have hu' : Continuous u := continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt
    have hU' : Continuous U := continuous_iff_continuousAt.mpr fun s => (hUV s).2.2.1.continuousAt
    exact ((Complex.continuous_ofReal.comp hw).smul (hu'.sub hU')).norm.pow 2
  have hdiff : Integrable (fun s => ‖(w s:ℂ) • (u s-U s)‖^2) := by
    apply ((hI.add hU).const_mul 2).mono' hc.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),smul_sub]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(w s:ℂ) • u s‖-‖(w s:ℂ) • U s‖)])
  obtain ⟨h₁,h₂⟩ := kerrCluster_match_weighted hM m hζ A hA hu
    (fun s => (hUV s).2.2.1) hv (fun s => (hUV s).2.2.2) hdiff
  rw [h₁,h₂]
  exact ⟨(hUV y).1,(hUV y).2.1⟩

/-- Projection of any weighted angular-domain solution with compact radial forcing
agrees with the Green contour for that cluster. -/
theorem kerrContourSource_matches_projection {M : ℝ} (hM : 0 < M) (m : ℤ) {c ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hζ : 0 < ζ.im)
    (hReg : ∀ ν ∈ closedBall c r, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    (hP : let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
          P*P = P)
    (hFin : FiniteDimensional ℂ (LinearMap.range
      (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0)
    {u v : ℝ → AngularCoefficients} (hu : ∀ y, HasDerivAt u (v y) y)
    (hDom : ∀ y, SphericalDomain m (u y))
    (hv : ∀ y, HasDerivAt v (J y - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u y +
      (sphericalOperator m (u y) (hDom y) + kerrModePotential M m ζ (u y))) y)
    (hI : Integrable (fun y => ‖(kerrAxisWeight M ζ.im y:ℂ) • u y‖^2)) :
    let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
    ∀ y,
      P (u y) = kerrContourSource hM m c r ζ J y ∧
      P (v y) = kerrContourSourceDeriv hM m c r ζ J y := by
  let W := kerrModePotential M m ζ
  let P := normalizedCircle (angularResolvent m W) c r
  let S := LinearMap.range P.toLinearMap
  let L : AngularCoefficients →L[ℂ] S := P.codRestrict S (fun x => ⟨x,rfl⟩)
  let w := kerrAxisWeight M ζ.im
  have hw : Continuous w := by unfold w kerrAxisWeight; fun_prop
  obtain ⟨A,hA,hCompare⟩ := kerrContourSource_identify_weighted hM m hr hζ hReg
    hSep hUnit hP hFin hJ hSupport
  have hU (y : ℝ) : HasDerivAt (fun s => L (u s)) (L (v y)) y :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hu y)
  have hV (y : ℝ) : HasDerivAt (fun s => L (v s))
      (L (J y) - kerrModeAxisQ M (m:ℝ) (ζ,0) y • L (u y) + A (L (u y))) y := by
    let z := circleMap c r 0
    have hz : z ∈ sphere c r := circleMap_mem_sphere c hr.le 0
    obtain ⟨hD,hComm⟩ := angularContour_operator_commute hr.le hSep hUnit (hSep z hz)
      (hUnit z hz) (u y) (hDom y)
    obtain ⟨hD',hA'⟩ := hA (L (u y))
    have hSub : (⟨P (u y),hD'⟩ : {x // SphericalDomain m x}) = ⟨P (u y),hD⟩ := Subtype.ext rfl
    have he := congrArg (fun x : {x // SphericalDomain m x} => sphericalOperator m x x.property+W x) hSub
    have hApply : L (sphericalOperator m (u y) (hDom y) + W (u y)) = A (L (u y)) :=
      Subtype.ext (hComm.symm.trans (he.symm.trans hA'))
    apply ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hv y)).congr_deriv
    change L (J y - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u y +
      (sphericalOperator m (u y) (hDom y) + W (u y))) = _
    rw [map_add,map_sub,map_smul,hApply]
  have hup : Continuous (fun y => L (u y)) :=
    L.continuous.comp (continuous_iff_continuousAt.mpr fun y => (hu y).continuousAt)
  have hI' : Integrable (fun y => ‖(w y:ℂ) • L (u y)‖^2) := by
    have hc : Continuous (fun y => ‖(w y:ℂ) • L (u y)‖^2) :=
      ((Complex.continuous_ofReal.comp hw).smul hup).norm.pow 2
    apply (hI.const_mul (‖L‖^2)).mono' hc.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← L.map_smul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
  exact hCompare (fun y => L (u y)) (fun y => L (v y)) hU hV hI'

end
end ExtremalKerr.AngularSpectral
