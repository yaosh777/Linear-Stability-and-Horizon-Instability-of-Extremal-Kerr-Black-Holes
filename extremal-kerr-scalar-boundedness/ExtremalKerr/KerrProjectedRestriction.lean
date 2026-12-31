import ExtremalKerr.AngularContourRange
import ExtremalKerr.KerrClusterUniqueness
import ExtremalKerr.KerrProjectedEquation

/-! The compactly supported Green response solves the radial equation on the entire angular cluster. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set MeasureTheory
open Radial.Entire

local instance kerrRestrictionAmbientNormed : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance kerrRestrictionAmbientTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _
local instance kerrRestrictionRangeNormed (S : Submodule ℂ AngularCoefficients) : NormedSpace ℝ S :=
  NormedSpace.complexToReal
local instance kerrRestrictionRangeTower (S : Submodule ℂ AngularCoefficients) : IsScalarTower ℝ ℂ S :=
  IsScalarTower.restrictScalars ℝ ℂ _
local instance kerrRestrictionRangeContinuous (S : Submodule ℂ AngularCoefficients) : ContinuousSMul ℝ S where
  continuous_smul := (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- The compact-source Green response and its radial derivative lie in the
finite-cluster space on which the coupled equation is posed. -/
theorem kerrContourSource_restricted_equation {M : ℝ} (hM : 0 < M) (m : ℤ) {c ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hζ : 0 < ζ.im)
    (hReg : ∀ ν ∈ closedBall c r, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    (hP : let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
          P*P = P)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) :
    let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
    let S := LinearMap.range P.toLinearMap
    let L : AngularCoefficients →L[ℂ] S := P.codRestrict S (fun x => ⟨x,rfl⟩)
    ∃ (A : S →L[ℂ] S) (U V : ℝ → S),
      (∀ u : S, ∃ hu : SphericalDomain m (u : AngularCoefficients),
        sphericalOperator m u hu + kerrModePotential M m ζ u = (A u : AngularCoefficients)) ∧
      (∀ ν, Module.End.HasEigenvalue A.toLinearMap ν → (ζ,ν) ∈ kerrModeRegular hM (m:ℝ)) ∧
      ∀ y,
        (U y : AngularCoefficients) = kerrContourSource hM m c r ζ J y ∧
        (V y : AngularCoefficients) = kerrContourSourceDeriv hM m c r ζ J y ∧
        HasDerivAt U (V y) y ∧
        HasDerivAt V (L (J y) - kerrModeAxisQ M (m:ℝ) (ζ,0) y • U y + A (U y)) y := by
  let W := kerrModePotential M m ζ
  let P := normalizedCircle (angularResolvent m W) c r
  let S := LinearMap.range P.toLinearMap
  let L : AngularCoefficients →L[ℂ] S := P.codRestrict S (fun x => ⟨x,rfl⟩)
  let u := kerrContourSource hM m c r ζ J
  let v := kerrContourSourceDeriv hM m c r ζ J
  let U : ℝ → S := fun y => L (u y)
  let V : ℝ → S := fun y => L (v y)
  obtain ⟨A,_,hAction,hA⟩ := kerrContour_restriction_regular hM m hζ hr.le hSep hUnit hP
  have hMem (y : ℝ) : u y ∈ S :=
    angularContour_holomorphicSource_mem_range hr hSep hUnit
      (kerrModeResponse_holomorphicDisk hM m hζ hReg hJ hSupport y)
  have hfix (y : ℝ) : P (u y) = u y := projection_fixed hP (hMem y)
  have heu (y : ℝ) : (U y : AngularCoefficients) = u y := hfix y
  have hUeq : (fun y => P (u y)) = u := funext hfix
  refine ⟨A,U,V,hAction,hA,?_⟩
  intro y
  obtain ⟨hu,hd,hv⟩ := kerrContourSource_equation hM m hr hζ hReg hSep hUnit hJ hSupport y
  have hPu : HasDerivAt (fun z => P (u z)) (P (v y)) y :=
    (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y hu
  rw [hUeq] at hPu
  have hev : (V y : AngularCoefficients) = v y := hPu.unique hu
  refine ⟨heu y,hev,(L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y hu,?_⟩
  obtain ⟨hd',hAU⟩ := hAction (U y)
  have hArg : sphericalOperator m (u y) hd + W (u y) = (A (U y) : AngularCoefficients) := by
    have hsub : (⟨U y,hd'⟩ : {x // SphericalDomain m x}) = ⟨u y,hd⟩ := Subtype.ext (heu y)
    have he := congrArg (fun x : {x // SphericalDomain m x} => sphericalOperator m x x.property+W x) hsub
    exact he.symm.trans hAU
  have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y hv
  apply h.congr_deriv
  change L (P (J y) - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u y +
    (sphericalOperator m (u y) hd + W (u y))) = _
  rw [hArg,map_add,map_sub,map_smul]
  have Lfix (x : S) : L (x : AngularCoefficients) = x :=
    Subtype.ext (projection_fixed hP x.property)
  rw [Lfix (A (U y)),show L (P (J y)) = L (J y) from Lfix (L (J y))]

/-- Two forced radial solutions on a finite Kerr angular cluster coincide once
their difference is square integrable with the transform weight. -/
theorem kerrCluster_match_weighted {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ : ℂ} (hζ : 0 < ζ.im)
    {S : Submodule ℂ AngularCoefficients} [FiniteDimensional ℂ S]
    (A : S →L[ℂ] S)
    (hA : ∀ ν, Module.End.HasEigenvalue A.toLinearMap ν → (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    {J u₁ u₂ v₁ v₂ : ℝ → S}
    (hu₁ : ∀ y, HasDerivAt u₁ (v₁ y) y) (hu₂ : ∀ y, HasDerivAt u₂ (v₂ y) y)
    (hv₁ : ∀ y, HasDerivAt v₁ (J y - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u₁ y + A (u₁ y)) y)
    (hv₂ : ∀ y, HasDerivAt v₂ (J y - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u₂ y + A (u₂ y)) y)
    (hi : Integrable fun y => ‖(kerrAxisWeight M ζ.im y:ℂ) • (u₁ y-u₂ y)‖^2) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hV (y : ℝ) : HasDerivAt (fun t => v₁ t - v₂ t)
      (A (u₁ y-u₂ y) - kerrModeAxisQ M (m:ℝ) (ζ,0) y • (u₁ y-u₂ y)) y := by
    apply ((hv₁ y).sub (hv₂ y)).congr_deriv
    rw [map_sub,smul_sub]
    abel
  obtain ⟨hU,hV⟩ := kerrCluster_unique_weighted hM m hζ A hA
    (fun y => (hu₁ y).sub (hu₂ y)) hV hi
  exact ⟨funext fun y => sub_eq_zero.mp (congrFun hU y),
    funext fun y => sub_eq_zero.mp (congrFun hV y)⟩

end
end ExtremalKerr.AngularSpectral
