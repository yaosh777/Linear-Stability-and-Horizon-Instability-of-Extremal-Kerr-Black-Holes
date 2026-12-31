import ExtremalKerr.AngularSpectralDecay
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Within an angular contour the possible spectral points come from its finite-dimensional range. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Metric Set
open scoped Classical

private theorem contourComplement_integral {m : ℤ} {V : CoefficientEnd} {c ν : ℂ} {r : ℝ}
    (hν : ν ∈ ball c r) (u : AngularCoefficients)
    (hF : CircleIntegrable (fun z => angularResolvent m V z u) c r) :
    normalizedCircle (fun z => (z-ν)⁻¹ • ((ν-z) • angularResolvent m V z u+u)) c r =
      u-normalizedCircle (fun z => angularResolvent m V z u) c r := by
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hν)
  have hn : ν ∉ sphere c r := fun hn => (mem_ball.mp hν).ne (mem_sphere.mp hn)
  have he : EqOn (fun z => (z-ν)⁻¹ • ((ν-z) • angularResolvent m V z u+u))
      (fun z => (z-ν)⁻¹ • u-angularResolvent m V z u) (sphere c r) := by
    intro z hz
    have hne : z-ν ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hn)
    have h : (z-ν)⁻¹*(ν-z) = (-1:ℂ) := by rw [← neg_sub z ν,mul_neg,inv_mul_cancel₀ hne]
    change (z-ν)⁻¹ • ((ν-z) • angularResolvent m V z u+u) = (z-ν)⁻¹ • u-angularResolvent m V z u
    rw [smul_add,smul_smul,h,neg_one_smul]
    abel
  have hW : CircleIntegrable (fun z => (z-ν)⁻¹ • u) c r :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr
      (ne_of_mem_of_not_mem hz hn))).smul continuousOn_const |>.circleIntegrable hr.le
  rw [normalizedCircle_congr hr.le he,← normalizedCircle_sub hW hF,
    normalizedCircle_inv_smul hr hn,ite_eq_left hν]

/-- A parametrix on the complement of the angular contour range. -/
theorem angularContour_complement {m : ℤ} {V : CoefficientEnd} {c ν : ℂ} {r : ℝ}
    (hν : ν ∈ ball c r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z)) :
    let F := angularResolvent m V
    let P := normalizedCircle F c r
    let Q := normalizedCircle (fun z => (z-ν)⁻¹ • F z) c r
    (∀ u, ∃ h : SphericalDomain m (Q u), angularPencil m V ν (Q u) h = u-P u) ∧
      ∀ u (hu : SphericalDomain m u), Q (angularPencil m V ν u hu) = u-P u := by
  dsimp only
  let F := angularResolvent m V
  let P := normalizedCircle F c r
  let w := fun z => (z-ν)⁻¹
  let Q := normalizedCircle (fun z => w z • F z) c r
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hν)
  have hn : ν ∉ sphere c r := fun hn => (mem_ball.mp hν).ne (mem_sphere.mp hn)
  have hw : ContinuousOn w (sphere c r) := (continuousOn_id.sub continuousOn_const).inv₀
    (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hn))
  have hF : ContinuousOn F (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hFu (u : AngularCoefficients) : CircleIntegrable (fun z => F z u) c r :=
    ((ContinuousLinearMap.apply ℂ AngularCoefficients u).continuous.comp_continuousOn hF).circleIntegrable hr.le
  have hEval (u : AngularCoefficients) : P u = normalizedCircle (fun z => F z u) c r :=
    normalizedCircle_map (ContinuousLinearMap.apply ℂ AngularCoefficients u) (hF.circleIntegrable hr.le)
  constructor
  · intro u
    obtain ⟨hu,he⟩ := angularContour_weighted_pencil hr.le hSep hUnit hw u
    exact ⟨hu,he.trans ((contourComplement_integral hν u (hFu u)).trans
      (congrArg (fun v => u-v) (hEval u).symm))⟩
  · intro u hu
    let K := angularPencil m V ν u hu
    change Q K = u-P u
    have hEvalQ : Q K = normalizedCircle (fun z => w z • F z K) c r :=
      normalizedCircle_map (ContinuousLinearMap.apply ℂ AngularCoefficients K) ((hw.smul hF).circleIntegrable hr.le)
    have he : EqOn (fun z => w z • F z K) (fun z => w z • ((ν-z) • F z u+u)) (sphere c r) := by
      intro z hz
      have hk : K = (ν-z) • u+angularPencil m V z u hu := by
        unfold K angularPencil
        rw [sub_smul]
        abel
      change w z • F z K = w z • ((ν-z) • F z u+u)
      rw [hk,map_add,map_smul,angularResolvent_left (hSep z hz) (hUnit z hz)]
    rw [hEvalQ,normalizedCircle_congr hr.le he,contourComplement_integral hν u (hFu u),← hEval u]

private theorem angularPencil_add {m : ℤ} (V : CoefficientEnd) (ν : ℂ)
    {u v : AngularCoefficients} (hu : SphericalDomain m u) (hv : SphericalDomain m v) :
    ∃ h : SphericalDomain m (u+v), angularPencil m V ν (u+v) h =
      angularPencil m V ν u hu+angularPencil m V ν v hv := by
  have hDom : SphericalDomain m (u+v) := by
    unfold SphericalDomain
    have h : (fun n => (sphericalValue m n:ℂ)*(u+v : AngularCoefficients) n) =
        (sphericalOperator m u hu + sphericalOperator m v hv : AngularCoefficients) := by
      funext n
      rw [lp.coeFn_add,Pi.add_apply,lp.coeFn_add,Pi.add_apply,sphericalOperator_apply,
        sphericalOperator_apply,mul_add]
    rw [h]
    exact lp.memℓp _
  refine ⟨hDom,?_⟩
  have hA : sphericalOperator m (u+v) hDom = sphericalOperator m u hu+sphericalOperator m v hv := by
    apply lp.ext
    funext n
    simp only [sphericalOperator_apply,lp.coeFn_add,Pi.add_apply,mul_add]
  unfold angularPencil
  rw [map_add,smul_add,hA]
  abel

private theorem neumannFactor_unit_of_pencil {m : ℤ} {V : CoefficientEnd} {ν : ℂ}
    (hSep : uniformlySeparated m ν)
    (hInject : ∀ (u v : AngularCoefficients) (hu : SphericalDomain m u) (hv : SphericalDomain m v),
      angularPencil m V ν u hu = angularPencil m V ν v hv → u = v)
    (hSurj : ∀ f, ∃ (u : AngularCoefficients) (hu : SphericalDomain m u), angularPencil m V ν u hu = f) :
    IsUnit (neumannFactor m V ν) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  let F := freeResolvent m ν
  have he (u : AngularCoefficients) : angularPencil m V ν (F u) (freeResolvent_domain hSep u) =
      neumannFactor m V ν u := by
    unfold angularPencil
    rw [freeResolvent_right hSep u]
    rfl
  constructor
  · intro a b hab
    have h := hInject (F a) (F b) (freeResolvent_domain hSep a) (freeResolvent_domain hSep b)
      ((he a).trans (hab.trans (he b).symm))
    have ha := freeResolvent_right hSep a
    have hb := freeResolvent_right hSep b
    change F a = F b at h
    have hh : (⟨F a,freeResolvent_domain hSep a⟩ : {u // SphericalDomain m u}) =
        ⟨F b,freeResolvent_domain hSep b⟩ := Subtype.ext h
    exact ha.symm.trans ((congrArg (fun u : {u // SphericalDomain m u} => ν • (u:AngularCoefficients)-
      sphericalOperator m u u.property) hh).trans hb)
  · intro f
    obtain ⟨u,hu,heq⟩ := hSurj f
    let a := ν • u-sphericalOperator m u hu
    have hh : (⟨F a,freeResolvent_domain hSep a⟩ : {v // SphericalDomain m v}) = ⟨u,hu⟩ :=
      Subtype.ext (freeResolvent_left hSep u hu)
    exact ⟨a,(he a).symm.trans ((congrArg (fun v : {v // SphericalDomain m v} =>
      angularPencil m V ν v v.property) hh).trans heq)⟩

/-- Away from a finite set, the contour interior has the true angular resolvent. -/
theorem angularContour_interior_units {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hP : let P := normalizedCircle (angularResolvent m V) c r; P*P = P)
    (hFin : FiniteDimensional ℂ (LinearMap.range (normalizedCircle (angularResolvent m V) c r).toLinearMap)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ ν ∈ ball c r, ν ∉ E → uniformlySeparated m ν →
      IsUnit (neumannFactor m V ν) := by
  let F := angularResolvent m V
  let P := normalizedCircle F c r
  let S := LinearMap.range P.toLinearMap
  let : FiniteDimensional ℂ S := hFin
  obtain ⟨A,_,hA⟩ := angularContour_restrict hr hSep hUnit hP
  change ∀ u : S, ∃ hu : SphericalDomain m (u : AngularCoefficients),
    sphericalOperator m u hu+V u = (A u : AngularCoefficients) at hA
  refine ⟨spectrum ℂ A.toLinearMap,Module.End.finite_spectrum _,?_⟩
  intro ν hν hνE hνSep
  let Q := normalizedCircle (fun z => (z-ν)⁻¹ • F z) c r
  let B := (algebraMap ℂ (Module.End ℂ S)) ν-A.toLinearMap
  have hBunit : IsUnit B := by
    have hνR : ν ∈ resolventSet ℂ A.toLinearMap := by
      simpa only [spectrum,mem_compl_iff,not_not] using hνE
    exact spectrum.mem_resolventSet_iff.mp hνR
  have hB : Function.Bijective B := (Module.End.isUnit_iff _).mp hBunit
  have hK (u : S) : ∃ h : SphericalDomain m (u : AngularCoefficients),
      angularPencil m V ν u h = (B u : AngularCoefficients) := by
    obtain ⟨h,he⟩ := hA u
    refine ⟨h,?_⟩
    change ν • (u:AngularCoefficients)-sphericalOperator m u h-V u = _
    rw [sub_sub,he]
    rfl
  obtain ⟨hR,hL⟩ := angularContour_complement hν hSep hUnit
  apply neumannFactor_unit_of_pencil hνSep
  · intro u v hu hv huv
    have hh : u-P u = v-P v := (hL u hu).symm.trans (congrArg Q huv |>.trans (hL v hv))
    let uP : S := ⟨P u,⟨u,rfl⟩⟩
    let vP : S := ⟨P v,⟨v,rfl⟩⟩
    obtain ⟨hU,huP⟩ := hK uP
    obtain ⟨hV,hvP⟩ := hK vP
    have hComm := angularContour_operator_commute hr hSep hUnit
      (hSep (circleMap c r 0) (circleMap_mem_sphere c hr 0))
      (hUnit (circleMap c r 0) (circleMap_mem_sphere c hr 0))
    have hPencil (x : AngularCoefficients) (hx : SphericalDomain m x) (hx' : SphericalDomain m (P x)) :
        angularPencil m V ν (P x) hx' = P (angularPencil m V ν x hx) := by
      obtain ⟨_,hX⟩ := hComm x hx
      unfold angularPencil
      rw [sub_sub,hX,← map_smul,← map_sub,sub_sub]
    have hBP : B uP = B vP := by
      apply Subtype.ext
      exact huP.symm.trans ((hPencil u hu hU).trans ((congrArg P huv).trans
        ((hPencil v hv hV).symm.trans hvP)))
    have hEq := congrArg Subtype.val (hB.1 hBP)
    change P u = P v at hEq
    rw [hEq] at hh
    exact sub_left_injective hh
  · intro f
    obtain ⟨hu,huQ⟩ := hR f
    obtain ⟨v,hv⟩ := hB.2 (⟨P f,⟨f,rfl⟩⟩ : S)
    obtain ⟨hvD,hvP⟩ := hK v
    obtain ⟨h,hAdd⟩ := angularPencil_add V ν hu hvD
    refine ⟨Q f+v,h,?_⟩
    rw [hAdd,huQ,hvP,hv]
    change f-P f+P f = f
    exact sub_add_cancel _ _

/-- Arbitrarily small isolating circles can be chosen inside the finite contour. -/
theorem angularContour_interior_small_circle {m : ℤ} {V : CoefficientEnd} {c ν : ℂ} {r ε : ℝ}
    (hν : ν ∈ ball c r) (hε : 0 < ε)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hP : let P := normalizedCircle (angularResolvent m V) c r; P*P = P)
    (hFin : FiniteDimensional ℂ (LinearMap.range (normalizedCircle (angularResolvent m V) c r).toLinearMap)) :
    ∃ s : ℝ, 0 < s ∧ s < ε ∧ (∀ z ∈ sphere ν s, uniformlySeparated m z) ∧
      ∀ z ∈ sphere ν s, IsUnit (neumannFactor m V z) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hν)).le
  obtain ⟨E,hE,hUnits⟩ := angularContour_interior_units hr hSep hUnit hP hFin
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((sphericalValue_tendsto m).eventually_ge_atTop (‖ν‖+ε))
  let S := (dist · ν) '' E ∪ (fun j => dist (sphericalValue m j : ℂ) ν) '' {j | j < N}
  have hS : S.Finite := (hE.image _).union ((finite_lt_nat N).image _)
  let d := min ε (r-dist ν c)
  have hd : 0 < d := lt_min hε (sub_pos.mpr (mem_ball.mp hν))
  obtain ⟨s,hs,hsS⟩ : ∃ s ∈ Ioo 0 d, s ∉ S := by
    by_contra! h
    exact (Ioo_infinite hd) (hS.subset h)
  have hsε : s < ε := hs.2.trans_le (min_le_left _ _)
  have hSph {z : ℂ} (hz : z ∈ sphere ν s) : uniformlySeparated m z := by
    apply (separated_iff m z).mpr
    intro j he
    have hdist : dist (sphericalValue m j : ℂ) ν = s := he ▸ (mem_sphere.mp hz)
    by_cases hj : j < N
    · exact hsS (Or.inr ⟨j,hj,hdist⟩)
    · have hh := norm_sub_norm_le (sphericalValue m j : ℂ) ν
      rw [Complex.norm_real,Real.norm_of_nonneg (sphericalValue_nonneg m j),← dist_eq_norm,hdist] at hh
      linarith [hN j (le_of_not_gt hj)]
  refine ⟨s,hs.1,hsε,fun _ hz => hSph hz,?_⟩
  intro z hz
  have hzB : z ∈ ball c r := by
    rw [mem_ball]
    exact (dist_triangle z ν c).trans_lt (by rw [mem_sphere.mp hz]; linarith [hs.2.trans_le (min_le_right _ _)])
  have hzE : z ∉ E := fun he => hsS (Or.inl ⟨z,he,mem_sphere.mp hz⟩)
  exact hUnits z hzB hzE (hSph hz)


/-- Every physical angular eigenvector belongs to a sufficiently large cumulative contour. -/
theorem angularEigenvector_cumulative {m : ℤ} {V : CoefficientEnd} {ν : ℂ} (u : AngularCoefficients)
    (hu : SphericalDomain m u) (he : sphericalOperator m u hu+V u = ν • u) :
    ∃ n : ℕ,
      ν ∈ ball 0 (midpointRadius m n) ∧ 8*‖V‖ < midpointMargin m n ∧
      (∀ z ∈ sphere 0 (midpointRadius m n), uniformlySeparated m z) ∧
      (∀ z ∈ sphere 0 (midpointRadius m n), IsUnit (neumannFactor m V z)) ∧
      cumulativeAngularContour m V n u = u ∧
      normalizedCircle (fun z => z • angularResolvent m V z) 0 (midpointRadius m n) u = ν • u := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8*‖V‖+‖ν‖+1)
  have hSmall : 8*‖V‖ < midpointMargin m n := by
    unfold midpointMargin
    linarith [norm_nonneg ν,Nat.cast_nonneg (α := ℝ) m.natAbs]
  have hs : 0 < midpointMargin m n := midpointMargin_pos m n
  have hs1 : 1 ≤ midpointMargin m n := by unfold midpointMargin; exact le_add_of_nonneg_left (by positivity)
  have hRadius : ‖ν‖ < midpointRadius m n := by
    have h₁ : ‖ν‖ < midpointMargin m n := by
      unfold midpointMargin
      linarith [norm_nonneg V,Nat.cast_nonneg (α := ℝ) m.natAbs]
    exact h₁.trans_le (by unfold midpointRadius; nlinarith only [hs1,mul_nonneg hs.le (sub_nonneg.mpr hs1)])
  have hν : ν ∈ ball 0 (midpointRadius m n) := by rwa [mem_ball,dist_zero_right]
  have hSep (z : ℂ) (hz : z ∈ sphere 0 (midpointRadius m n)) : uniformlySeparated m z :=
    ⟨_,hs,midpoint_sphere_gap m n hz⟩
  have hUnit (z : ℂ) (hz : z ∈ sphere 0 (midpointRadius m n)) : IsUnit (neumannFactor m V z) := by
    apply neumannFactor_unit
    apply (norm_mul_le _ _).trans_lt
    apply (mul_le_mul_of_nonneg_left (freeResolvent_bound hs (midpoint_sphere_gap m n hz))
      (norm_nonneg V)).trans_lt
    rw [← div_eq_mul_inv,div_lt_iff₀ hs,one_mul]
    linarith only [hSmall,norm_nonneg V]
  refine ⟨n,hν,hSmall,hSep,hUnit,?_,?_⟩
  · simpa only [cumulativeAngularContour,one_smul] using
      (angularContourResponse_eigenvector m V hν (differentiable_const (1:ℂ)).diffContOnCl hSep hUnit u hu he)
  · exact angularContourResponse_eigenvector m V hν differentiable_id.diffContOnCl hSep hUnit u hu he


end
end ExtremalKerr.AngularSpectral
