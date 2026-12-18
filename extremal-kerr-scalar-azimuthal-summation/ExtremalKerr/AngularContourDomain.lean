import ExtremalKerr.AngularProjectionRank
import ExtremalKerr.AngularContourResponse

/-! The contour projection takes values in the angular operator domain. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Metric Set
open scoped Topology

theorem normalizedCircle_const_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : E) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    normalizedCircle (fun _ => u) c r = 0 := by
  have h : DiffContOnCl ℂ (fun _ : ℂ => u) (ball c r) :=
    (differentiable_const u).differentiableOn.diffContOnCl
  rw [normalizedCircle,h.circleIntegral_eq_zero hr,smul_zero]

/-- A continuous scalar weight can be passed through the closed angular action. -/
theorem angularContour_weighted_pencil {m : ℤ} {V : CoefficientEnd} {c ν : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    {w : ℂ → ℂ} (hw : ContinuousOn w (sphere c r)) (u : AngularCoefficients) :
    let F := angularResolvent m V
    let Q := normalizedCircle (fun z => w z • F z) c r
    ∃ h : SphericalDomain m (Q u), angularPencil m V ν (Q u) h =
      normalizedCircle (fun z => w z • ((ν-z) • F z u+u)) c r := by
  dsimp only
  let F := angularResolvent m V
  let Q := normalizedCircle (fun z => w z • F z) c r
  let f := fun z => w z • F z u
  let B := fun z => w z • ((ν-z) • F z u+u)
  let g := fun z => ν • f z
  let v := fun z => V (f z)
  have hF : ContinuousOn F (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hFu : ContinuousOn (fun z => F z u) (sphere c r) :=
    (ContinuousLinearMap.apply ℂ AngularCoefficients u).continuous.comp_continuousOn hF
  have hf : ContinuousOn f (sphere c r) := hw.smul hFu
  have hB : ContinuousOn B (sphere c r) :=
    hw.smul (((continuousOn_const.sub continuousOn_id).smul hFu).add continuousOn_const)
  have hg : CircleIntegrable g c r := (hf.const_smul ν).circleIntegrable hr
  have hv : CircleIntegrable v c r := (V.continuous.comp_continuousOn hf).circleIntegrable hr
  have hQ : Q u = normalizedCircle f c r :=
    normalizedCircle_map (ContinuousLinearMap.apply ℂ AngularCoefficients u) ((hw.smul hF).circleIntegrable hr)
  have hG : ν • Q u = normalizedCircle g c r := by
    rw [hQ]
    unfold normalizedCircle
    rw [circleIntegral.integral_smul,smul_comm]
  have hV : V (Q u) = normalizedCircle v c r := by
    rw [hQ]
    exact normalizedCircle_map V (hf.circleIntegrable hr)
  have he (j : ℕ) : (ν • Q u-V (Q u)-normalizedCircle B c r : AngularCoefficients) j =
      (sphericalValue m j : ℂ)*Q u j := by
    let L := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
    have heq : EqOn (fun z => L (g z-v z-B z))
        (fun z => (sphericalValue m j : ℂ)*L (f z)) (sphere c r) := by
      intro z hz
      have hz' := congrArg (fun q : AngularCoefficients => q j) (angularResolvent_right (hSep z hz) (hUnit z hz) u)
      change angularPencil m V z (F z u) _ j = u j at hz'
      unfold angularPencil at hz'
      change (ν • (w z • F z u) - V (w z • F z u) - w z • ((ν-z) • F z u+u) : AngularCoefficients) j =
        (sphericalValue m j : ℂ)*(w z • F z u : AngularCoefficients) j
      rw [map_smul]
      simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
        lp.coeFn_add,Pi.add_apply,sphericalOperator_apply] at hz' ⊢
      linear_combination w z * hz'
    change L (ν • Q u-V (Q u)-normalizedCircle B c r) = _
    have hGV : CircleIntegrable (fun z => g z-v z) c r := hg.sub hv
    have hGVB : CircleIntegrable (fun z => g z-v z-B z) c r := hGV.sub (hB.circleIntegrable hr)
    rw [hG,hV,normalizedCircle_sub hg hv,normalizedCircle_sub hGV (hB.circleIntegrable hr),
      normalizedCircle_map L hGVB,normalizedCircle_congr hr heq]
    change normalizedCircle (fun z => (sphericalValue m j : ℂ) • L (f z)) c r =
      (sphericalValue m j : ℂ) • L (Q u)
    rw [hQ,normalizedCircle_map L (hf.circleIntegrable hr)]
    unfold normalizedCircle
    rw [circleIntegral.integral_smul,smul_comm]
  have hDom : SphericalDomain m (Q u) := by
    unfold SphericalDomain
    have hh : (fun j => (sphericalValue m j : ℂ)*Q u j) =
      (ν • Q u-V (Q u)-normalizedCircle B c r : AngularCoefficients) := funext fun j => (he j).symm
    rw [hh]
    exact lp.memℓp _
  refine ⟨hDom,?_⟩
  apply lp.ext
  funext j
  have hh := he j
  simp only [angularPencil,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    sphericalOperator_apply] at hh ⊢
  linear_combination hh

theorem angularContour_domain_and_action {m : ℤ} {V : CoefficientEnd} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (u : AngularCoefficients) :
    let F := angularResolvent m V
    let P := normalizedCircle F c r
    let B := normalizedCircle (fun z => z • F z) c r
    ∃ h : SphericalDomain m (P u), sphericalOperator m (P u) h+V (P u) = B u := by
  let F := angularResolvent m V
  let B := normalizedCircle (fun z => z • F z) c r
  obtain ⟨hDom,he⟩ :=
    angularContour_weighted_pencil (ν := 0) hr hSep hUnit (w := fun _ => 1) continuousOn_const u
  simp only [one_smul] at hDom he
  have hF : ContinuousOn F (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hi := normalizedCircle_map (ContinuousLinearMap.apply ℂ AngularCoefficients u)
    ((continuousOn_id.smul hF).circleIntegrable hr)
  have hG : CircleIntegrable (fun z => z • F z u) c r :=
    ((ContinuousLinearMap.apply ℂ AngularCoefficients u).continuous.comp_continuousOn
      (continuousOn_id.smul hF)).circleIntegrable hr
  have hh : normalizedCircle (fun z => (0-z) • F z u+u) c r = - B u := by
    have h : (fun z => (0-z) • F z u+u) = fun z => u-z • F z u := by
      funext z
      rw [zero_sub,neg_smul,sub_eq_add_neg,add_comm]
    rw [h,← normalizedCircle_sub (circleIntegrable_const _ _ _) hG,normalizedCircle_const_zero _ _ hr]
    change 0 - _ = - B u
    rw [zero_sub]
    exact congrArg Neg.neg hi.symm
  rw [hh] at he
  refine ⟨hDom,?_⟩
  change angularPencil m V 0 _ hDom = _ at he
  simp only [angularPencil,zero_smul,zero_sub] at he
  exact neg_injective (by simpa only [neg_add,sub_eq_add_neg] using he)

theorem angularResolvent_commute {m : ℤ} {V : CoefficientEnd} {z w : ℂ}
    (hz : uniformlySeparated m z) (hw : uniformlySeparated m w)
    (hZ : IsUnit (neumannFactor m V z)) (hW : IsUnit (neumannFactor m V w)) :
    angularResolvent m V z * angularResolvent m V w =
      angularResolvent m V w * angularResolvent m V z := by
  by_cases h : w = z
  · subst w
    rfl
  · let F := angularResolvent m V
    apply coefficientEnd_ext
    intro u j
    have h₁ := congrArg (fun T : CoefficientEnd => T u j) (angularResolvent_identity hz hw hZ hW)
    have h₂ := congrArg (fun T : CoefficientEnd => T u j) (angularResolvent_identity hw hz hW hZ)
    change (F z u-F w u : AngularCoefficients) j =
      ((w-z) • F z (F w u) : AngularCoefficients) j at h₁
    change (F w u-F z u : AngularCoefficients) j =
      ((z-w) • F w (F z u) : AngularCoefficients) j at h₂
    simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at h₁ h₂
    change F z (F w u) j = F w (F z u) j
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination -h₁-h₂

theorem angularContour_resolvent_commute {m : ℤ} {V : CoefficientEnd} {c w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hw : uniformlySeparated m w) (hW : IsUnit (neumannFactor m V w)) :
    let F := angularResolvent m V
    let P := normalizedCircle F c r
    P*F w = F w*P := by
  dsimp only
  let F := angularResolvent m V
  let L := ContinuousLinearMap.compL ℂ AngularCoefficients AngularCoefficients AngularCoefficients
  have hF : ContinuousOn F (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hi := hF.circleIntegrable hr
  calc
    _ = normalizedCircle (fun z => F z*F w) c r := normalizedCircle_map (L.flip (F w)) hi
    _ = normalizedCircle (fun z => F w*F z) c r :=
      normalizedCircle_congr hr (fun z hz => angularResolvent_commute (hSep z hz) hw (hUnit z hz) hW)
    _ = _ := (normalizedCircle_map (L (F w)) hi).symm

theorem angularContour_operator_commute {m : ℤ} {V : CoefficientEnd} {c w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    (hw : uniformlySeparated m w) (hW : IsUnit (neumannFactor m V w))
    (u : AngularCoefficients) (hu : SphericalDomain m u) :
    let P := normalizedCircle (angularResolvent m V) c r
    ∃ hP : SphericalDomain m (P u),
      sphericalOperator m (P u) hP+V (P u) = P (sphericalOperator m u hu+V u) := by
  dsimp only
  let F := angularResolvent m V
  let P := normalizedCircle F c r
  let f := angularPencil m V w u hu
  have hComm := angularContour_resolvent_commute hr hSep hUnit hw hW
  have he : P u = F w (P f) := by
    have hh := congrArg (fun T : CoefficientEnd => T f) hComm
    change P (F w f) = F w (P f) at hh
    rw [angularResolvent_left hw hW u hu] at hh
    exact hh
  obtain ⟨hDom,_⟩ := angularContour_domain_and_action hr hSep hUnit u
  have hSub : (⟨P u,hDom⟩ : {u // SphericalDomain m u}) =
      ⟨F w (P f),angularResolvent_domain hw (P f)⟩ := Subtype.ext he
  have hp := (congrArg (fun q : {u // SphericalDomain m u} =>
    angularPencil m V w q q.property) hSub).trans (angularResolvent_right hw hW (P f))
  change w • P u - sphericalOperator m (P u) hDom - V (P u) =
    P (w • u - sphericalOperator m u hu - V u) at hp
  rw [map_sub,map_sub,map_smul] at hp
  refine ⟨hDom,?_⟩
  rw [map_add]
  have hk := congrArg (fun q : AngularCoefficients => w • P u-q) hp
  abel_nf at hk ⊢
  exact hk

/-- A nonzero angular eigenvector fixed by a circle projection has its
eigenvalue inside that circle. -/
theorem angularEigenvector_mem_ball {m : ℤ} {V : CoefficientEnd} {c lam : ℂ} {r : ℝ}
    (hr : 0 < r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    {u : AngularCoefficients} (hDom : SphericalDomain m u) (hun : u ≠ 0)
    (hPu : normalizedCircle (angularResolvent m V) c r u = u)
    (hEig : sphericalOperator m u hDom + V u = lam • u) : lam ∈ ball c r := by
  let P := normalizedCircle (angularResolvent m V) c r
  change P u = u at hPu
  have hn : lam ∉ sphere c r := by
    intro hl
    have hZero : angularPencil m V lam u hDom = 0 := by
      unfold angularPencil
      rw [sub_sub,hEig,sub_self]
    have hf := angularResolvent_left (hSep lam hl) (hUnit lam hl) u hDom
    rw [hZero,map_zero] at hf
    exact hun hf.symm
  by_contra hb
  have hF : CircleIntegrable (angularResolvent m V) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    exact (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hMap : P u = normalizedCircle (fun z => angularResolvent m V z u) c r :=
    normalizedCircle_map (ContinuousLinearMap.apply ℂ AngularCoefficients u) hF
  have hEq : EqOn (fun z => angularResolvent m V z u) (fun z => (z-lam)⁻¹ • u) (sphere c r) :=
    fun z hz => angularResolvent_eigenvector (lam := lam) (hSep z hz) (hUnit z hz)
      (fun h => hn (h ▸ hz)) u hDom hEig
  rw [normalizedCircle_congr hr.le hEq,normalizedCircle_inv_smul hr hn,ite_eq_right hb,hPu] at hMap
  exact hun hMap

theorem isolatedModeContour_eigenpair (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : 2*‖V‖ < isolationRadius m n) :
    ∃ lam ∈ ball (sphericalValue m n : ℂ) (isolationRadius m n),
      ∃ u : AngularCoefficients, ∃ hu : SphericalDomain m u,
        u ≠ 0 ∧ isolatedModeContour m V n u = u ∧ sphericalOperator m u hu+V u = lam • u := by
  let c : ℂ := sphericalValue m n
  let r := isolationRadius m n
  let P := isolatedModeContour m V n
  let e : AngularCoefficients := lp.single 2 n 1
  let u := P e
  have hr := isolationRadius_pos m n
  have hHalf : ‖V‖*r⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hr]
    linarith
  have hClose : ‖P-coordinateProjection {n}‖ < 1 :=
    (isolatedModeContour_close m V n hHalf).trans_lt (by rw [div_lt_iff₀ hr,one_mul]; exact hSmall)
  have hId : P*P = P := isolatedModeContour_idempotent m V n hSmall
  have he : e ≠ 0 := fun he => by
    have h := congrArg (fun v : AngularCoefficients => v n) he
    simp [e] at h
  have heQ : coordinateProjection {n} e = e := by
    apply lp.ext
    funext j
    rw [coordinateProjection_apply]
    by_cases hj : j = n
    · simp [hj]
    · simp [hj,e,lp.single_apply]
  have hun : u ≠ 0 := by
    intro hu
    have hh := (P-coordinateProjection {n}).le_opNorm e
    change ‖u-coordinateProjection {n} e‖ ≤ _ at hh
    rw [hu,heQ,zero_sub,norm_neg] at hh
    exact ((mul_lt_mul_of_pos_right hClose (norm_pos_iff.mpr he)).not_ge) (by simpa using hh)
  have huR : u ∈ LinearMap.range P.toLinearMap := ⟨e,rfl⟩
  have hPu : P u = u := projection_fixed hId huR
  have huN : u n ≠ 0 := fun h => hun (projection_range_injective hId hClose huR (by simpa using h))
  have hSep (z : ℂ) (hz : z ∈ sphere c r) : uniformlySeparated m z := ⟨r,hr,isolationCircle_gap m n hz⟩
  have hUnit (z : ℂ) (hz : z ∈ sphere c r) : IsUnit (neumannFactor m V z) := by
    apply neumannFactor_unit
    exact (norm_mul_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (freeResolvent_bound hr (isolationCircle_gap m n hz)) (norm_nonneg _)).trans_lt
        (hHalf.trans_lt (by norm_num)))
  let w := circleMap c r 0
  have hw : w ∈ sphere c r := circleMap_mem_sphere c hr.le 0
  have heDom : SphericalDomain m e := by
    have hh : (fun j => (sphericalValue m j : ℂ)*e j) = ((sphericalValue m n : ℂ) • e : AngularCoefficients) := by
      funext j
      rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
      by_cases hj : j = n
      · subst j; rfl
      · simp [e,lp.single_apply,hj]
    unfold SphericalDomain
    rw [hh]
    exact lp.memℓp _
  obtain ⟨hDom,hCom⟩ := angularContour_operator_commute hr.le hSep hUnit (hSep w hw) (hUnit w hw) e heDom
  let A := sphericalOperator m u hDom+V u
  have hAR : A ∈ LinearMap.range P.toLinearMap :=
    ⟨sphericalOperator m e heDom + V e,hCom.symm⟩
  let lam := A n/u n
  have hEig : A = lam • u := by
    apply sub_eq_zero.mp
    apply projection_range_injective hId hClose (Submodule.sub_mem _ hAR (Submodule.smul_mem _ _ huR))
    intro j hj
    have he := mem_singleton_iff.mp hj
    subst j
    rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,show lam*u n = A n from
      div_mul_cancel₀ _ huN,sub_self]
  have hb := angularEigenvector_mem_ball hr hSep hUnit hDom hun hPu hEig
  exact ⟨lam,hb,u,hDom,hun,hPu,hEig⟩

/-- On the diagonal operator domain the same contours converge in the graph norm. -/
theorem cumulativeAngularContour_graph_tendsto (m : ℤ) (V : CoefficientEnd)
    (u : AngularCoefficients) (hu : SphericalDomain m u) :
    let P := cumulativeAngularContour m V
    ∃ a : ℕ → AngularCoefficients,
      (∀ᶠ n in atTop, ∃ h : SphericalDomain m (P n u), sphericalOperator m (P n u) h = a n) ∧
      Tendsto (fun n => (P n u,a n)) atTop (𝓝 (u,sphericalOperator m u hu)) := by
  let P := cumulativeAngularContour m V
  let Su := sphericalOperator m u hu
  let a := fun n => P n (Su+V u)-V (P n u)
  have hP := cumulativeAngularContour_tendsto m V u
  refine ⟨a,?_,hP.prodMk_nhds ?_⟩
  · have hlarge : ∀ᶠ n : ℕ in atTop, ‖V‖ < (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖V‖)
    filter_upwards [hlarge] with n hn
    have hSize : ‖V‖ < midpointMargin m n := by
      unfold midpointMargin
      linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
    let r := midpointRadius m n
    let s := midpointMargin m n
    have hr : 0 ≤ r := (midpointRadius_pos m n).le
    have hs : 0 < s := midpointMargin_pos m n
    have hSep (z : ℂ) (hz : z ∈ sphere 0 r) : uniformlySeparated m z :=
      ⟨s,hs,midpoint_sphere_gap m n hz⟩
    have hUnit (z : ℂ) (hz : z ∈ sphere 0 r) : IsUnit (neumannFactor m V z) := by
      apply neumannFactor_unit
      calc
        ‖V*freeResolvent m z‖ ≤ ‖V‖*s⁻¹ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
            (freeResolvent_bound hs (midpoint_sphere_gap m n hz)) (norm_nonneg _))
        _ < 1 := by rw [← div_eq_mul_inv,div_lt_one hs]; exact hSize
    let z := circleMap 0 r 0
    have hz : z ∈ sphere 0 r := circleMap_mem_sphere 0 hr 0
    obtain ⟨h,he⟩ := angularContour_operator_commute hr hSep hUnit (hSep z hz) (hUnit z hz) u hu
    exact ⟨h,eq_sub_of_add_eq he⟩
  · have hA := cumulativeAngularContour_tendsto m V (Su+V u)
    have hB := V.continuous.continuousAt.tendsto.comp hP
    simpa only [a,Function.comp_apply,add_sub_cancel_right] using hA.sub hB

end
end ExtremalKerr.AngularSpectral
