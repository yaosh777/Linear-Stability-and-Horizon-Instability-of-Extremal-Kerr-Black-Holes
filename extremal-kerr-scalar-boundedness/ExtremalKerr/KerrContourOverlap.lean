import ExtremalKerr.AngularContourCover
import ExtremalKerr.KerrCauchyWeightedMatch
import ExtremalKerr.KerrHorizonGreenLimit
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Independence of the angular circles used to represent a finite Kerr spectral part. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Metric MeasureTheory Set Radial Radial.Entire
open scoped Topology BigOperators

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

/-- A circle that is regular for both the angular resolvent and the radial Green response. -/
structure KerrGreenCircle {M : ℝ} (hM : 0 < M) (m : ℤ) (ζ : ℂ) where
  center : ℂ
  radius : ℝ
  positive : 0 < radius
  separated : ∀ z ∈ sphere center radius, uniformlySeparated m z
  unit : ∀ z ∈ sphere center radius, IsUnit (neumannFactor m (kerrModePotential M m ζ) z)
  regular : ∀ z ∈ closedBall center radius, (ζ,z) ∈ kerrModeRegular hM (m:ℝ)

variable {M : ℝ} {hM : 0 < M} {m : ℤ} {ζ : ℂ}

def KerrGreenCircle.projection (C : KerrGreenCircle hM m ζ) : CoefficientEnd :=
  normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) C.center C.radius

def KerrGreenCircle.response (C : KerrGreenCircle hM m ζ) (J : ℝ → AngularCoefficients) :
    ℝ → AngularCoefficients :=
  kerrContourSource hM m C.center C.radius ζ J

theorem KerrGreenCircle.projection_idempotent (C : KerrGreenCircle hM m ζ) :
    C.projection * C.projection = C.projection :=
  angularContour_projection C.positive C.separated C.unit

theorem KerrGreenCircle.projection_mul_disjoint (C D : KerrGreenCircle hM m ζ)
    (hd : Disjoint (closedBall C.center C.radius) (closedBall D.center D.radius)) :
    C.projection * D.projection = 0 :=
  angularContour_mul_of_disjoint_disks C.positive D.positive.le C.separated C.unit
    D.separated D.unit hd

/-- A finite family that exhausts the eigenvalues of an enclosing angular
contour represents its total angular projection. -/
theorem kerrContourFamily_projection_eq_outer {ι : Type*}
    (t : Finset ι) (C : ι → KerrGreenCircle hM m ζ)
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    (hFin : FiniteDimensional ℂ
      (LinearMap.range (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap))
    (hInner : ∀ i ∈ t, closedBall (C i).center (C i).radius ⊆ ball c r)
    (hDisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (closedBall (C i).center (C i).radius) (closedBall (C j).center (C j).radius))
    (hCover : ∀ (ν : ℂ) (x : AngularCoefficients) (hx : SphericalDomain m x),
      x ∈ LinearMap.range (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap →
      x ≠ 0 → sphericalOperator m x hx + kerrModePotential M m ζ x = ν • x →
        ∃ i ∈ t, ν ∈ ball (C i).center (C i).radius) :
    (∑ i ∈ t, (C i).projection) = normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r :=
  angularContour_sum_of_eigenvalue_cover hr hSep hUnit hFin t _ _
    (fun i _ => (C i).positive) hInner (fun i _ => (C i).separated)
    (fun i _ => (C i).unit) hDisj hCover

private theorem family_projection_fixed {ι : Type*} (t : Finset ι) (C : ι → KerrGreenCircle hM m ζ)
    (hDisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (closedBall (C i).center (C i).radius) (closedBall (C j).center (C j).radius))
    {i : ι} (hi : i ∈ t) {x : AngularCoefficients} (hx : x ∈ LinearMap.range (C i).projection.toLinearMap) :
    (∑ j ∈ t, (C j).projection) x = x := by
  classical
  rw [sum_apply, Finset.sum_eq_single_of_mem i hi]
  · exact projection_fixed (C i).projection_idempotent hx
  · intro j hj hji
    obtain ⟨a,ha⟩ := hx
    change (C i).projection a = x at ha
    rw [← ha]
    change ((C j).projection * (C i).projection) a = 0
    rw [(C j).projection_mul_disjoint (C i) (hDisj j hj i hi hji), zero_apply]

private theorem weighted_sq_add {w : ℝ → ℝ} {f g : ℝ → AngularCoefficients}
    (hw : Continuous w) (hf : Continuous f) (hg : Continuous g)
    (hF : Integrable fun x => ‖(w x:ℂ) • f x‖^2)
    (hG : Integrable fun x => ‖(w x:ℂ) • g x‖^2) :
    Integrable (fun x => ‖(w x:ℂ) • (f x+g x)‖^2) := by
  have hc : Continuous (fun x => ‖(w x:ℂ) • (f x+g x)‖^2) :=
    ((Complex.continuous_ofReal.comp hw).smul (hf.add hg)).norm.pow 2
  apply ((hF.add hG).const_mul 2).mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _),smul_add]
  let a : AngularCoefficients := (w x:ℂ) • f x
  let b : AngularCoefficients := (w x:ℂ) • g x
  change ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖-‖b‖)])

theorem sphericalOperator_finset_sum {ι : Type*} (t : Finset ι) {u a : ι → AngularCoefficients}
    (h : ∀ i ∈ t, ∃ hi : SphericalDomain m (u i), sphericalOperator m (u i) hi = a i) :
    ∃ hd : SphericalDomain m (∑ i ∈ t, u i),
      sphericalOperator m (∑ i ∈ t, u i) hd = ∑ i ∈ t, a i := by
  let L := ∑ i ∈ t, a i
  have he : (fun j => (sphericalValue m j:ℂ)*(∑ i ∈ t, u i) j) = ⇑L := by
    funext j
    simp only [L,lp.coeFn_sum,Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hDom,hOp⟩ := h i hi
    exact congrArg (fun x : AngularCoefficients => x j) hOp
  refine ⟨?_,?_⟩
  · unfold SphericalDomain
    rw [he]
    exact lp.memℓp L
  · exact lp.ext he

set_option maxHeartbeats 560000 in
theorem kerrContourFamily_compact_equation {ι : Type*} (t : Finset ι) (C : ι → KerrGreenCircle hM m ζ)
    (hζ : 0 < ζ.im) {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    {a b : ℝ} (hSupport : ∀ x ∉ Icc a b, J x = 0) :
    let u := fun y => ∑ i ∈ t, (C i).response J y
    let v := fun y => ∑ i ∈ t, kerrContourSourceDeriv hM m (C i).center (C i).radius ζ J y
    let P := ∑ i ∈ t, (C i).projection
    ∃ hDom : ∀ y, SphericalDomain m (u y),
      (∀ y, HasDerivAt u (v y) y) ∧
      (∀ y, HasDerivAt v (P (J y) - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u y +
          (sphericalOperator m (u y) (hDom y) + kerrModePotential M m ζ (u y))) y) ∧
      Integrable (fun y => ‖(kerrAxisWeight M ζ.im y:ℂ) • u y‖^2) := by
  let U := fun (i : ι) => (C i).response J
  let V := fun (i : ι) => kerrContourSourceDeriv hM m (C i).center (C i).radius ζ J
  let q := kerrModeAxisQ M (m:ℝ) (ζ,0)
  let W := kerrModePotential M m ζ
  let w := kerrAxisWeight M ζ.im
  have hUV (i : ι) (y : ℝ) :
      HasDerivAt (U i) (V i y) y ∧
      ∃ hd : SphericalDomain m (U i y),
        HasDerivAt (V i) ((C i).projection (J y) - q y • U i y +
          (sphericalOperator m (U i y) hd + W (U i y))) y :=
    kerrContourSource_equation hM m (C i).positive hζ (C i).regular
      (C i).separated (C i).unit hJ hSupport y
  choose hd hV using fun i y => (hUV i y).2
  have hU (i : ι) : Continuous (U i) :=
    continuous_iff_continuousAt.mpr fun y => ((hUV i y).1).continuousAt
  have hSq (i : ι) : Integrable (fun y => ‖(w y:ℂ) • U i y‖^2) :=
    kerrContourSource_integrable_weighted hM m (C i).positive hζ (C i).regular
      (C i).separated (C i).unit hJ hSupport
  have hD (y : ℝ) := sphericalOperator_finset_sum t
    (u := fun i => U i y) (a := fun i => sphericalOperator m (U i y) (hd i y))
    (fun i _ => ⟨hd i y,rfl⟩)
  choose hDom hAct using hD
  refine ⟨hDom,fun y => HasDerivAt.fun_sum (fun i _ => (hUV i y).1),?_,?_⟩
  · intro y
    apply (HasDerivAt.fun_sum (fun i _ => hV i y)).congr_deriv
    change (∑ i ∈ t, ((C i).projection (J y) - q y • U i y +
      (sphericalOperator m (U i y) (hd i y) + W (U i y)))) =
      (∑ i ∈ t, (C i).projection) (J y) - q y • (∑ i ∈ t, U i y) +
        (sphericalOperator m (∑ i ∈ t, U i y) (hDom y) + W (∑ i ∈ t, U i y))
    simp only [hAct y,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.smul_sum,map_sum,
      sum_apply]
  · classical
    have hSum (s : Finset ι) : Integrable (fun y => ‖(w y:ℂ) • (∑ i ∈ s, U i y)‖^2) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact weighted_sq_add (continuous_kerrAxisWeight M ζ.im) (hU i)
          (continuous_finsetSum s (fun j _ => hU j)) (hSq i) ih
    exact hSum t

private theorem family_response_fixed {ι : Type*} (t : Finset ι) (C : ι → KerrGreenCircle hM m ζ)
    (hDisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (closedBall (C i).center (C i).radius) (closedBall (C j).center (C j).radius))
    (hζ : 0 < ζ.im) {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    {a b : ℝ} (hSupport : ∀ x ∉ Icc a b, J x = 0) (y : ℝ) :
    (∑ i ∈ t, (C i).projection) (∑ i ∈ t, (C i).response J y) = ∑ i ∈ t, (C i).response J y := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply family_projection_fixed t C hDisj hi
  exact angularContour_holomorphicSource_mem_range (C i).positive (C i).separated (C i).unit
    (kerrModeResponse_holomorphicDisk hM m hζ (C i).regular hJ hSupport y)

private theorem family_compact_agreement {ι κ : Type*} (t : Finset ι) (s : Finset κ)
    (C : ι → KerrGreenCircle hM m ζ) (D : κ → KerrGreenCircle hM m ζ)
    (hC : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (closedBall (C i).center (C i).radius) (closedBall (C j).center (C j).radius))
    (hD : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (closedBall (D i).center (D i).radius) (closedBall (D j).center (D j).radius))
    (hSame : ∑ i ∈ t, (C i).projection = ∑ j ∈ s, (D j).projection)
    (hζ : 0 < ζ.im) {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    {a b : ℝ} (hSupport : ∀ x ∉ Icc a b, J x = 0) (y : ℝ) :
    (∑ i ∈ t, (C i).response J y) = ∑ j ∈ s, (D j).response J y := by
  let P := ∑ i ∈ t, (C i).projection
  let Q := ∑ j ∈ s, (D j).projection
  let F := fun x => P (J x)
  let u := fun x => ∑ i ∈ t, (C i).response J x
  let v := fun x => ∑ j ∈ s, (D j).response J x
  obtain ⟨hDU,hU,hU',hUI⟩ := kerrContourFamily_compact_equation t C hζ hJ hSupport
  obtain ⟨hDV,hV,hV',hVI⟩ := kerrContourFamily_compact_equation s D hζ hJ hSupport
  rw [← hSame] at hV'
  have hFc : Continuous F := P.continuous.comp hJ
  have hFI : Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • F x‖^2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((Complex.continuous_ofReal.comp (continuous_kerrAxisWeight M ζ.im)).smul hFc).norm.pow 2
    · exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
        (fun x hx => by
          by_contra hs
          exact hx (by simp [F,hSupport x hs]))
  have hEq (j : κ) : (D j).projection (u y) = (D j).projection (v y) := by
    let T := D j
    have eU := kerrContourSource_matches_weighted hM m T.positive hζ T.regular
      T.separated T.unit hFc hDU hU hU' hFI hUI y
    have eV := kerrContourSource_matches_weighted hM m T.positive hζ T.regular
      T.separated T.unit hFc hDV hV hV' hFI hVI y
    exact eU.trans eV.symm
  change u y = v y
  calc
    u y = P (u y) := (family_response_fixed t C hC hζ hJ hSupport y).symm
    _ = Q (u y) := congrArg (fun L : CoefficientEnd => L (u y)) hSame
    _ = Q (v y) := by
      dsimp only [Q]
      simp only [sum_apply,hEq]
    _ = v y := family_response_fixed s D hD hζ hJ hSupport y

/-- Finite disjoint families representing the same angular projector give
the same Green response, including sources whose support reaches the horizon. -/
theorem kerrContourFamilies_agree {ι κ : Type*} (t : Finset ι) (s : Finset κ)
    (C : ι → KerrGreenCircle hM m ζ) (D : κ → KerrGreenCircle hM m ζ)
    (hC : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (closedBall (C i).center (C i).radius) (closedBall (C j).center (C j).radius))
    (hD : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (closedBall (D i).center (D i).radius) (closedBall (D j).center (D j).radius))
    (hSame : ∑ i ∈ t, (C i).projection = ∑ j ∈ s, (D j).projection)
    (hζ : 0 < ζ.im) {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2))
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) (y : ℝ) :
    (∑ i ∈ t, (C i).response J y) = ∑ j ∈ s, (D j).response J y := by
  let Jn := fun (n : ℕ) x => (sourceHorizonCutoff n x:ℂ) • J x
  have hJn (n : ℕ) : Continuous (Jn n) ∧ ∀ x ∉ Icc (-(n:ℝ)) Y, Jn n x = 0 :=
    (weightedSource_horizonApproximation hJ hI hY).1 n
  have hLim (T : KerrGreenCircle hM m ζ) :
      Tendsto (fun n => T.response (Jn n) y) atTop (𝓝 (T.response J y)) :=
    (kerrContourSource_horizonLimit hM m y hζ T.positive
      (fun z hz => T.regular z (sphere_subset_closedBall hz)) T.separated T.unit hJ hI hY).2
  have he : (fun n => ∑ i ∈ t, (C i).response (Jn n) y) =
      fun n => ∑ j ∈ s, (D j).response (Jn n) y := funext fun n =>
    family_compact_agreement t s C D hC hD hSame hζ (hJn n).1 (hJn n).2 y
  have h1 := tendsto_finsetSum t (fun i _ => hLim (C i))
  rw [he] at h1
  exact tendsto_nhds_unique h1 (tendsto_finsetSum s (fun j _ => hLim (D j)))

end
end ExtremalKerr.AngularSpectral
