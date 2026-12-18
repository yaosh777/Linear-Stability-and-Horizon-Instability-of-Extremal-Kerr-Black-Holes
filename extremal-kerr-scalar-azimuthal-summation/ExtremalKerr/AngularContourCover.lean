import ExtremalKerr.AngularContourComparison
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Exhausting the finite angular range by disjoint disks that cover its eigenvalues. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set
open scoped BigOperators

private theorem angularContour_nested_family_products {m : ℤ} {V : CoefficientEnd}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    {ι : Type*} (t : Finset ι) (d : ι → ℂ) (s : ι → ℝ)
    (hs : ∀ i ∈ t, 0 < s i)
    (hInner : ∀ i ∈ t, closedBall (d i) (s i) ⊆ ball c r)
    (hSep' : ∀ i ∈ t, ∀ z ∈ sphere (d i) (s i), uniformlySeparated m z)
    (hUnit' : ∀ i ∈ t, ∀ z ∈ sphere (d i) (s i), IsUnit (neumannFactor m V z))
    (hDisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closedBall (d i) (s i)) (closedBall (d j) (s j))) :
    let R := angularResolvent m V
    let P := normalizedCircle R c r
    let Q := fun i => normalizedCircle R (d i) (s i)
    let F := ∑ i ∈ t, Q i
    (∀ i ∈ t, P * Q i = Q i) ∧ (∀ i ∈ t, Q i * P = Q i) ∧ (∀ i ∈ t, Q i * F = Q i) := by
  classical
  let R := angularResolvent m V
  let P := normalizedCircle R c r
  let Q := fun i => normalizedCircle R (d i) (s i)
  let F := ∑ i ∈ t, Q i
  have hPQ (i : ι) (hi : i ∈ t) : P * Q i = Q i :=
    angularContour_mul_of_nested_disks hr (hs i hi).le hSep hUnit (hSep' i hi) (hUnit' i hi) (hInner i hi)
  have hQP (i : ι) (hi : i ∈ t) : Q i * P = Q i :=
    (angularContour_commute hr.le (hs i hi).le hSep hUnit
      (hSep' i hi) (hUnit' i hi)).symm.trans (hPQ i hi)
  have hQF (i : ι) (hi : i ∈ t) : Q i * F = Q i := by
    change Q i * (∑ j ∈ t, Q j) = Q i
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi]
    · exact angularContour_projection (hs i hi) (hSep' i hi) (hUnit' i hi)
    · intro j hj hji
      exact angularContour_mul_of_disjoint_disks (hs i hi) (hs j hj).le
        (hSep' i hi) (hUnit' i hi) (hSep' j hj) (hUnit' j hj) (hDisj i hi j hj (Ne.symm hji))
  exact ⟨hPQ,hQP,hQF⟩

/-- A disjoint nested family whose total projection is within distance one
of the outer projection exhausts the outer projection. -/
theorem angularContour_sum_eq_of_close {m : ℤ} {V : CoefficientEnd}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    {ι : Type*} (t : Finset ι) (d : ι → ℂ) (s : ι → ℝ)
    (hs : ∀ i ∈ t, 0 < s i)
    (hInner : ∀ i ∈ t, closedBall (d i) (s i) ⊆ ball c r)
    (hSep' : ∀ i ∈ t, ∀ z ∈ sphere (d i) (s i), uniformlySeparated m z)
    (hUnit' : ∀ i ∈ t, ∀ z ∈ sphere (d i) (s i), IsUnit (neumannFactor m V z))
    (hDisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closedBall (d i) (s i)) (closedBall (d j) (s j)))
    (hClose : ‖normalizedCircle (angularResolvent m V) c r -
      (∑ i ∈ t, normalizedCircle (angularResolvent m V) (d i) (s i))‖ < 1) :
    (∑ i ∈ t, normalizedCircle (angularResolvent m V) (d i) (s i)) =
      normalizedCircle (angularResolvent m V) c r := by
  let R := angularResolvent m V
  let P := normalizedCircle R c r
  let Q := fun i => normalizedCircle R (d i) (s i)
  let F := ∑ i ∈ t, Q i
  have hP : P * P = P := angularContour_projection hr hSep hUnit
  obtain ⟨hPQ,hQP,hQF⟩ := angularContour_nested_family_products hr hSep hUnit t d s
    hs hInner hSep' hUnit' hDisj
  have hPF : P * F = F := by
    change P * (∑ i ∈ t, Q i) = ∑ i ∈ t, Q i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hPQ
  have hFP : F * P = F := by
    change (∑ i ∈ t, Q i) * P = ∑ i ∈ t, Q i
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hQP
  have hFF : F * F = F := by
    change (∑ i ∈ t, Q i) * F = ∑ i ∈ t, Q i
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hQF
  have hId : (P-F) * (P-F) = P-F := by
    rw [sub_mul,mul_sub,mul_sub,hP,hPF,hFP,hFF,sub_self,sub_zero]
  change F = P
  by_contra hne
  have hpos : 0 < ‖P-F‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hne he.symm))
  have hbound := norm_mul_le (P-F) (P-F)
  rw [hId] at hbound
  exact (mul_lt_of_lt_one_right hpos hClose).not_ge hbound

set_option maxHeartbeats 800000 in
/-- A disjoint family of inner disks exhausting the eigenvalues of a finite
outer angular projection has that outer projection as its sum. -/
theorem angularContour_sum_of_eigenvalue_cover {m : ℤ} {V : CoefficientEnd}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hFin : FiniteDimensional ℂ (LinearMap.range (normalizedCircle (angularResolvent m V) c r).toLinearMap))
    {ι : Type*} (t : Finset ι) (d : ι → ℂ) (s : ι → ℝ)
    (hs : ∀ i ∈ t, 0 < s i)
    (hInner : ∀ i ∈ t, closedBall (d i) (s i) ⊆ ball c r)
    (hSep' : ∀ i ∈ t, ∀ z ∈ sphere (d i) (s i), uniformlySeparated m z)
    (hUnit' : ∀ i ∈ t, ∀ z ∈ sphere (d i) (s i), IsUnit (neumannFactor m V z))
    (hDisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closedBall (d i) (s i)) (closedBall (d j) (s j)))
    (hCover : ∀ (ν : ℂ) (x : AngularCoefficients) (hx : SphericalDomain m x),
      x ∈ LinearMap.range (normalizedCircle (angularResolvent m V) c r).toLinearMap →
      x ≠ 0 → sphericalOperator m x hx + V x = ν • x →
        ∃ i ∈ t, ν ∈ ball (d i) (s i)) :
    (∑ i ∈ t, normalizedCircle (angularResolvent m V) (d i) (s i)) =
      normalizedCircle (angularResolvent m V) c r := by
  classical
  let R := angularResolvent m V
  let P := normalizedCircle R c r
  let Q := fun i => normalizedCircle R (d i) (s i)
  let F := ∑ i ∈ t, Q i
  let S := LinearMap.range P.toLinearMap
  let : FiniteDimensional ℂ S := hFin
  have hP : P * P = P := angularContour_projection hr hSep hUnit
  obtain ⟨hPQ,hQP,hQF⟩ := angularContour_nested_family_products hr hSep hUnit t d s
    hs hInner hSep' hUnit' hDisj
  have hRange (x : AngularCoefficients) : F x ∈ S := by
    change (∑ i ∈ t, Q i) x ∈ S
    rw [sum_apply]
    apply S.sum_mem
    intro i hi
    exact ⟨Q i x,congrArg (fun L : CoefficientEnd => L x) (hPQ i hi)⟩
  obtain ⟨A,_,hA⟩ := angularContour_restrict hr.le hSep hUnit hP
  change ∀ u : S, ∃ hu : SphericalDomain m (u : AngularCoefficients),
    sphericalOperator m u hu+V u = (A u : AngularCoefficients) at hA
  let K : Submodule ℂ S := ⨅ i : {i // i ∈ t},
    LinearMap.ker ((Q i.1).toLinearMap.comp S.subtype)
  have hK (u : S) : u ∈ K ↔ ∀ i ∈ t, Q i (u : AngularCoefficients) = 0 := by
    change u ∈ (⨅ i : {i // i ∈ t}, LinearMap.ker ((Q i.1).toLinearMap.comp S.subtype)) ↔ _
    rw [Submodule.mem_iInf]
    exact ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i.1 i.2⟩
  have hInv (u : S) (hu : u ∈ K) : A u ∈ K := by
    refine (hK _).mpr (fun i hi => ?_)
    let z := circleMap (d i) (s i) 0
    have hz : z ∈ sphere (d i) (s i) := circleMap_mem_sphere _ (hs i hi).le _
    obtain ⟨hd,hOp⟩ := hA u
    obtain ⟨hd',he⟩ := angularContour_operator_commute (hs i hi).le (hSep' i hi) (hUnit' i hi)
      (hSep' i hi z hz) (hUnit' i hi z hz) u hd
    have h0d : SphericalDomain m (0 : AngularCoefficients) := by
      unfold SphericalDomain
      have hz : (fun n => (sphericalValue m n:ℂ)*(0:AngularCoefficients) n) =
          ⇑(0:AngularCoefficients) := by
        funext n
        rw [lp.coeFn_zero,Pi.zero_apply,mul_zero]
      rw [hz]
      exact lp.memℓp (0:AngularCoefficients)
    have h0a : sphericalOperator m (0 : AngularCoefficients) h0d = 0 := by
      apply lp.ext
      funext n
      simp [sphericalOperator_apply]
    have h0 := (hK u).mp hu i hi
    have hSub : (⟨Q i u,hd'⟩ : {v // SphericalDomain m v}) = ⟨0,h0d⟩ := Subtype.ext h0
    have hval := congrArg (fun v : {x // SphericalDomain m x} =>
      sphericalOperator m v v.property+V v) hSub
    rw [← hOp]
    exact he.symm.trans (hval.trans (by simp [h0a]))
  let A₀ : Module.End ℂ K := LinearMap.codRestrict K (A.toLinearMap.comp K.subtype)
    (fun u => hInv u u.property)
  change F = P
  ext x : 1
  by_contra hx
  let u : S := ⟨P x-F x, S.sub_mem ⟨x,rfl⟩ (hRange x)⟩
  have huK : u ∈ K := (hK u).mpr fun i hi => by
    change Q i (P x-F x) = 0
    have hp : Q i (P x) = Q i x := congrArg (fun L : CoefficientEnd => L x) (hQP i hi)
    have hf : Q i (F x) = Q i x := congrArg (fun L : CoefficientEnd => L x) (hQF i hi)
    rw [map_sub,hp,hf,sub_self]
  have hne : (⟨u,huK⟩ : K) ≠ 0 := by
    intro he
    have hx' : P x-F x = 0 := congrArg (fun u : K => ((u : S) : AngularCoefficients)) he
    exact hx (sub_eq_zero.mp hx').symm
  let : Nontrivial K := ⟨⟨⟨u,huK⟩,0,hne⟩⟩
  obtain ⟨ν,hν⟩ := Module.End.exists_eigenvalue (K := ℂ) (V := ↥K) A₀
  obtain ⟨v,hv⟩ := hν.exists_hasEigenvector
  let b : AngularCoefficients := ((v : S) : AngularCoefficients)
  have hb : b ≠ 0 := by
    intro hb'
    apply (Module.End.hasEigenvector_iff.mp hv).2
    exact Subtype.ext (Subtype.ext hb')
  obtain ⟨hbD,hAb⟩ := hA (v : S)
  have he : sphericalOperator m b hbD + V b = ν • b :=
    hAb.trans (congrArg (fun v : K => ((v : S) : AngularCoefficients)) hv.apply_eq_smul)
  obtain ⟨i,hi,hνi⟩ := hCover ν b hbD (v : S).property hb he
  have hFix : Q i b = b := by
    have h := angularContourResponse_eigenvector m V hνi
      (differentiable_const (1:ℂ)).diffContOnCl (hSep' i hi) (hUnit' i hi) b hbD he
    simpa only [one_smul,Q,R] using h
  exact hb (hFix.symm.trans ((hK (v : S)).mp v.property i hi))

end
end ExtremalKerr.AngularSpectral
