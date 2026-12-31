import ExtremalKerr.StationaryCoordinateJetEvolution

/-! A time derivative in the supremum norm and a spatial differential give a joint
spacetime differential of the evaluated state. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter Set Asymptotics Matrix
open scoped ContDiff BoundedContinuousFunction Topology Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The joint differential of a time-dependent continuous spatial function.
The time derivative is taken in the supremum norm, so its error is uniform
in the spatial variable. -/
theorem hasFDerivWithinAt_evaluate_time
    {u : ℝ → E →ᵇ ℝ} {du : E →ᵇ ℝ} {t : ℝ} {x : E} {s : Set ℝ} {D : E →L[ℝ] ℝ}
    (ht : HasDerivWithinAt u du s t) (hx : HasFDerivAt (u t : E → ℝ) D x) :
    HasFDerivWithinAt (fun z : ℝ × E => u z.1 z.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (du x) + D.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (s ×ˢ univ) (t,x) := by
  let l := 𝓝[s ×ˢ (univ : Set E)] (t,x)
  let R (z : ℝ × E) := u z.1-u t-(z.1-t) • du
  let delta (z : ℝ × E) := z-(t,x)
  let ds (z : ℝ × E) := z.1-t
  let S (z : ℝ × E) := u t z.2-u t x-D (z.2-x)
  have hMaps : MapsTo (Prod.fst : ℝ × E → ℝ) (s ×ˢ (univ : Set E)) s := fun _ hz => hz.1
  have hP := ht.hasFDerivWithinAt.comp (t,x)
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.hasFDerivWithinAt hMaps
  have hR : R =o[l] delta := hP.isLittleO
  have hEvalO : (fun z : ℝ × E => R z z.2) =O[l] R :=
    isBigO_of_le l fun z => (R z).norm_coe_le_norm z.2
  have hS : S =o[l] delta :=
    ((hx.comp (t,x) (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt).hasFDerivWithinAt).isLittleO
  have hds : ds =O[l] delta :=
    isBigO_of_le l fun z => norm_fst_le (delta z)
  have hCx : (fun z : ℝ × E => du z.2-du x) =o[l] (fun _ => (1 : ℝ)) := by
    apply (isLittleO_one_iff ℝ).mpr
    have h : Tendsto (fun z : ℝ × E => du z.2) l (𝓝 (du x)) :=
      (du.continuous.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using h.sub (tendsto_const_nhds (x := du x))
  have hCross : (fun z : ℝ × E => (du z.2-du x)*ds z) =o[l] delta :=
    (by simpa only [one_mul] using hCx.mul_isBigO (isBigO_refl ds l) :
      (fun z : ℝ × E => (du z.2-du x)*ds z) =o[l] ds).trans_isBigO hds
  apply HasFDerivWithinAt.of_isLittleO
  refine (((hEvalO.trans_isLittleO hR).add hS).add hCross).congr_left ?_
  intro z
  simp only [R,S,ds,BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.smul_apply,
    smul_eq_mul,_root_.add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply]
  change _ = u z.1 z.2 - u t x - ((z.1-t)*du x + D (z.2-x))
  ring

/-- Joint differentiability upgrades by one order when the time derivative and
each Cartesian spatial derivative already have the given joint regularity. -/
theorem contDiffOn_eval_succ_of_coordinateDerivatives
    {n : ℕ} {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u du : ℝ → (Fin n → ℝ) →ᵇ ℝ) (dv : Fin n → ℝ → (Fin n → ℝ) →ᵇ ℝ)
    (ht : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (du t) (Icc 0 T) t)
    (hx : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (u t : (Fin n → ℝ) → ℝ)
      (coordinateDifferential (fun j => dv j t x)) x)
    (hdt : ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => du z.1 z.2) (Icc 0 T ×ˢ univ))
    (hdx : ∀ j, ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => dv j z.1 z.2) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (m+1 : ℕ) (fun z : ℝ × (Fin n → ℝ) => u z.1 z.2) (Icc 0 T ×ˢ univ) := by
  let D (z : ℝ × (Fin n → ℝ)) := (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).smulRight (du z.1 z.2) +
    (coordinateDifferential (fun j => dv j z.1 z.2)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))
  have hD (z : ℝ × (Fin n → ℝ)) (hz : z ∈ Icc 0 T ×ˢ (univ : Set (Fin n → ℝ))) :
      HasFDerivWithinAt (fun z : ℝ × (Fin n → ℝ) => u z.1 z.2) (D z)
        (Icc 0 T ×ˢ univ) z := hasFDerivWithinAt_evaluate_time (ht z.1 hz.1) (hx z.1 hz.1 z.2)
  rw [Nat.cast_add,Nat.cast_one,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)]
  refine ⟨by simp,D,?_,hD⟩
  have hD₁ : ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) =>
      (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).smulRight (du z.1 z.2)) (Icc 0 T ×ˢ univ) := by
    convert hdt.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ))) using 1
    funext z
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm _ _
  have hD₂ := coordinateDifferential.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hdx)
  exact hD₁.add (hD₂.clm_comp contDiffOn_const)

omit [NormedSpace ℝ E] in
private theorem continuousOn_evaluate_time
    {p : ℝ → E →ᵇ ℝ} {s : Set ℝ} (h : ContinuousOn p s) :
    ContinuousOn (fun z : ℝ × E => p z.1 z.2) (s ×ˢ univ) :=
  (continuous_eval : Continuous (fun z : ((E →ᵇ ℝ) × E) => z.1 z.2))
    |>.comp_continuousOn
      ((h.comp continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn)

/-- Each spatial jet of the cutoff evolution is jointly smooth in time and space
on every positive-length slab, including its initial boundary. -/
theorem ConstantOutside.coordinateEvolution_contDiffOn_infty
    {n : ℕ} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (c : StationarySymmetricSystem (Fin n → ℝ) ι J)
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → Fin n) (p : List (Fin n) → ι → ℝ → (Fin n → ℝ) →ᵇ ℝ)
    (hCont : ∀ w i T, 0 ≤ T → ContinuousOn (p w i) (Icc 0 T))
    (hSmooth : ∀ w i t, 0 ≤ t → ContDiff ℝ ∞ (p w i t : (Fin n → ℝ) → ℝ))
    (hJet : ∀ w i t, 0 ≤ t → (p w i t : (Fin n → ℝ) → ℝ) =
      iterDirectional coordinateDirection w (p [] i t : (Fin n → ℝ) → ℝ))
    (hTime : ∀ t ≥ 0, (fun i => p [] i t) - (fun i => p [] i 0) =
      ∫ s in 0..t, c.inverseMassProduct hS hc (c.spatialActionBCF hS hc a (fun w j => p w j s))) :
    ∀ w i T, 0 < T → ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => p w i z.1 z.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨g,hDer,_,_,_,hReg⟩ := hc.coordinateJetEvolution c hS a p hCont hSmooth hJet hTime
  intro w i T hT
  have hx (w : List (Fin n)) (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Fin n → ℝ) :
      HasFDerivAt (p w i t : (Fin n → ℝ) → ℝ) (coordinateDifferential (fun j => p (j::w) i t x)) x := by
    have hh := (hSmooth w i t ht.1).differentiable (by simp) x
    have he (j : Fin n) : p (j::w) i t x =
        directional (coordinateDirection j) (p w i t : (Fin n → ℝ) → ℝ) x := by
      rw [hJet (j::w) i t ht.1,hJet w i t ht.1,iterDirectional]
    simpa only [he,coordinateDifferential_fderiv] using hh.hasFDerivAt
  have hFin (m : ℕ) : ∀ w i, ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => p w i z.1 z.2)
      (Icc 0 T ×ˢ univ) := by
    induction m with
    | zero =>
      exact fun w i => contDiffOn_zero.mpr (continuousOn_evaluate_time (hCont w i T hT.le))
    | succ m ih =>
      exact fun w i => contDiffOn_eval_succ_of_coordinateDerivatives hT m (p w i) (g w i)
        (fun j => p (j::w) i) (hDer w i T) (hx w i) (hReg m T ih w i) (fun j => ih (j::w) i)
  exact contDiffOn_infty.mpr fun m => hFin m w i

/-- Compact smooth initial data give a jointly smooth solution of the classical
stationary cutoff system on every finite future slab. -/
theorem ConstantOutside.exists_smoothCoordinateEvolution
    {n : ℕ} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (c : StationarySymmetricSystem (Fin n → ℝ) ι J)
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → Fin n) (ha : ∀ j, coordinateDirection (a j) = c.direction j)
    (u₀ : ι → (Fin n → ℝ) →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : (Fin n → ℝ) → ℝ))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    let Q := K ∪ (S + Metric.closedBall 0 1)
    ∃ u du : ℝ → ι → (Fin n → ℝ) →ᵇ ℝ,
      u 0 = u₀ ∧
      (∀ i t, 0 ≤ t → ContDiff ℝ ∞ (u t i : (Fin n → ℝ) → ℝ)) ∧
      (∀ t ≥ 0, ∀ x ∉ Q, ∀ i, u t i x = 0) ∧
      (∀ i T, 0 < T → ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => u z.1 i z.2) (Icc 0 T ×ˢ univ)) ∧
      (∀ T t, t ∈ Icc 0 T → HasDerivWithinAt u (du t) (Icc 0 T) t) ∧
      ∀ t ≥ 0, ∀ x, c.mass x *ᵥ (fun i => du t i x) =
        c.unitMassSystem.normalizedSpatialAction (fun y i => u t i y) x := by
  obtain ⟨p,hInit,hSup,hCont,hSmooth,hJet,hDer,_,_,hInt,hPDE⟩ :=
    hc.exists_classicalCoordinateEvolution c hS a ha u₀ hu₀ hK hK₀
  exact ⟨fun t i => p [] i t, _, hInit,hSmooth [],fun t ht x hx i => hSup [] i t x ht hx,
    (hc.coordinateEvolution_contDiffOn_infty c hS a p hCont hSmooth hJet hInt []),hDer,hPDE⟩

end
end ExtremalKerr.StationarySymmetricSystem
