import ExtremalKerr.StationarySpatialTimeIntegration

/-! The classical cutoff equation differentiates in time in every Cartesian spatial jet. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff BoundedContinuousFunction Topology Pointwise

variable {n : ℕ}

private structure CoordinateJetTrajectory (R : ℕ → ℝ → Prop) (f : ℝ → (Fin n → ℝ) →ᵇ ℝ) where
  jet : List (Fin n) → ℝ → (Fin n → ℝ) →ᵇ ℝ
  timeContinuous : ∀ w T, 0 ≤ T → ContinuousOn (jet w) (Icc 0 T)
  spaceSmooth : ∀ t ≥ 0, ContDiff ℝ ∞ (f t : (Fin n → ℝ) → ℝ)
  jet_eq : ∀ w t, 0 ≤ t → (jet w t : (Fin n → ℝ) → ℝ) =
    iterDirectional coordinateDirection w (f t : (Fin n → ℝ) → ℝ)
  jointRegular : ∀ w m T, R m T →
    ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => jet w z.1 z.2) (Icc 0 T ×ˢ univ)

variable {R : ℕ → ℝ → Prop}

private def CoordinateJetTrajectory.sub {f g : ℝ → (Fin n → ℝ) →ᵇ ℝ}
    (F : CoordinateJetTrajectory R f) (G : CoordinateJetTrajectory R g) :
    CoordinateJetTrajectory R (fun t => f t-g t) where
  jet w t := F.jet w t-G.jet w t
  timeContinuous w T hT := (F.timeContinuous w T hT).sub (G.timeContinuous w T hT)
  spaceSmooth t ht := (F.spaceSmooth t ht).sub (G.spaceSmooth t ht)
  jet_eq w t ht := by
    funext x
    change F.jet w t x-G.jet w t x =
      iterDirectional coordinateDirection w (fun y => f t y-g t y) x
    rw [iterDirectional_sub coordinateDirection w (F.spaceSmooth t ht) (G.spaceSmooth t ht)]
    exact congrArg₂ Sub.sub (congrFun (F.jet_eq w t ht) x) (congrFun (G.jet_eq w t ht) x)

  jointRegular w m T hR := (F.jointRegular w m T hR).sub (G.jointRegular w m T hR)

private def CoordinateJetTrajectory.sum {I : Type*} {f : I → ℝ → (Fin n → ℝ) →ᵇ ℝ}
    (s : Finset I) (F : ∀ i, CoordinateJetTrajectory R (f i)) :
    CoordinateJetTrajectory R (fun t => ∑ i ∈ s, f i t) where
  jet w t := ∑ i ∈ s, (F i).jet w t
  timeContinuous w T hT := continuousOn_finsetSum _ fun i _ => (F i).timeContinuous w T hT
  spaceSmooth t ht := by
    have he : ((∑ i ∈ s, f i t : (Fin n → ℝ) →ᵇ ℝ) : (Fin n → ℝ) → ℝ) =
        fun y => ∑ i ∈ s, f i t y :=
      funext fun y => map_sum (BoundedContinuousFunction.evalCLM ℝ y) _ _
    rw [he]
    exact ContDiff.sum fun i _ => (F i).spaceSmooth t ht
  jet_eq w t ht := by
    funext x
    have hEq : ((∑ i ∈ s, f i t : (Fin n → ℝ) →ᵇ ℝ) : (Fin n → ℝ) → ℝ) =
        fun y => ∑ i ∈ s, f i t y :=
      funext fun y => map_sum (BoundedContinuousFunction.evalCLM ℝ y) _ _
    rw [hEq,iterDirectional_sum coordinateDirection w (fun i => (F i).spaceSmooth t ht) s]
    rw [show (∑ i ∈ s, (F i).jet w t) x = ∑ i ∈ s, (F i).jet w t x from
      map_sum (BoundedContinuousFunction.evalCLM ℝ x) _ _]
    exact Finset.sum_congr rfl fun i _ => congrFun ((F i).jet_eq w t ht) x

  jointRegular w m T hR := by
    have he : (fun z : ℝ × (Fin n → ℝ) => (∑ i ∈ s, (F i).jet w z.1) z.2) =
        fun z => ∑ i ∈ s, (F i).jet w z.1 z.2 :=
      funext fun z => map_sum (BoundedContinuousFunction.evalCLM ℝ z.2) _ _
    rw [he]
    exact ContDiffOn.sum fun i _ => (F i).jointRegular w m T hR

private theorem continuousOn_listSum {X Y I : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] {s : Set X} (l : List I) (f : I → X → Y)
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun x => (l.map fun i => f i x).sum) s := by
  induction l with
  | nil => exact continuousOn_const
  | cons i l ih => exact (hf i).add ih

private theorem contDiffOn_listSum {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {m : ℕ} (l : List I) (f : I → X → ℝ)
    (hf : ∀ i, ContDiffOn ℝ m (f i) s) :
    ContDiffOn ℝ m (fun x => (l.map fun i => f i x).sum) s := by
  induction l with
  | nil => exact contDiffOn_const
  | cons i l ih => exact (hf i).add ih

private def CoordinateJetTrajectory.mulCoefficient
    {f : ℝ → (Fin n → ℝ) →ᵇ ℝ} (F : CoordinateJetTrajectory R f)
    (a : (Fin n → ℝ) →ᵇ ℝ) (ha : ContDiff ℝ ∞ (a : (Fin n → ℝ) → ℝ))
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (ha₀ : ∃ c : ℝ, ∀ x ∉ S, a x = c) :
    CoordinateJetTrajectory R (fun t => a*f t) := by
  let q (w : List (Fin n)) :=
    boundedCoefficient hS (iterDirectional_smooth coordinateDirection w ha).continuous
      (iterDirectional_constantOutside coordinateDirection w hS.isClosed ha₀).choose_spec
  let H (w : List (Fin n)) (t : ℝ) :=
    a*F.jet w t + ((leibnizSplits w).map fun (v,s) => q v * F.jet s t).sum
  refine ⟨H,?_,?_,?_,?_⟩
  · intro w T hT
    exact (continuousOn_const.mul (F.timeContinuous w T hT)).add
      (continuousOn_listSum (leibnizSplits w) (fun (v,s) t => q v * F.jet s t)
        (fun (v,s) => continuousOn_const.mul (F.timeContinuous s T hT)))
  · exact fun t ht => ha.mul (F.spaceSmooth t ht)
  · intro w t ht
    funext x
    change H w t x = iterDirectional coordinateDirection w (fun y => a y*f t y) x
    rw [iterDirectional_mul coordinateDirection w ha (F.spaceSmooth t ht)]
    let ev : ((Fin n → ℝ) →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    change ev (H w t) = _
    have h (s : List (Fin n)) : F.jet s t x = iterDirectional coordinateDirection s (f t) x :=
      congrFun (F.jet_eq s t ht) x
    simp only [H,map_add,map_list_sum,List.map_map,Function.comp_def,q]
    change a x*F.jet w t x +
      ((leibnizSplits w).map fun (v,s) => iterDirectional coordinateDirection v a x*F.jet s t x).sum = _
    simp only [h]

  · intro w m T hR
    let U : Set (ℝ × (Fin n → ℝ)) := Icc 0 T ×ˢ univ
    have haq : ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => a z.2) U :=
      ((ha.of_le (by simp)).comp contDiff_snd).contDiffOn
    have hq (v : List (Fin n)) : ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => q v z.2) U :=
      (((iterDirectional_smooth coordinateDirection v ha).of_le (by simp)).comp contDiff_snd).contDiffOn
    have hTerm : ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => a z.2*F.jet w z.1 z.2) U :=
      haq.mul (F.jointRegular w m T hR)
    have hRest := contDiffOn_listSum (s := U) (leibnizSplits w)
      (fun (v,s) z => q v z.2*F.jet s z.1 z.2) (fun (v,s) => (hq v).mul (F.jointRegular s m T hR))
    have he : (fun z : ℝ × (Fin n → ℝ) => H w z.1 z.2) = fun z => a z.2*F.jet w z.1 z.2 +
        ((leibnizSplits w).map fun (v,s) => q v z.2*F.jet s z.1 z.2).sum := by
      funext z
      let ev : ((Fin n → ℝ) →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ z.2
      change ev (H w z.1) = _
      simp only [H,map_add,map_list_sum,List.map_map,Function.comp_def]
      rfl
    rw [he]
    exact hTerm.add hRest

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

omit [DecidableEq ι] in
private def CoordinateJetTrajectory.matrix
    (A : ι → ι → (Fin n → ℝ) →ᵇ ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j : (Fin n → ℝ) → ℝ))
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hAc : ∀ i j, ∃ c : ℝ, ∀ x ∉ S, A i j x = c)
    (u : ℝ → ι → (Fin n → ℝ) →ᵇ ℝ) (hU : ∀ i, CoordinateJetTrajectory R (fun t => u t i)) (i : ι) :
    CoordinateJetTrajectory R (fun t => coefficientProduct A (u t) i) := by
  have he : (fun t => coefficientProduct A (u t) i) = (fun t => ∑ j, A i j * u t j) := by
    funext t
    ext x
    rw [coefficientProduct_apply]
    let ev : ((Fin n → ℝ) →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    exact (map_sum ev (fun j => A i j*u t j) Finset.univ).symm
  rw [he]
  exact CoordinateJetTrajectory.sum Finset.univ fun j =>
    (hU j).mulCoefficient (A i j) (hA i j) hS (hAc i j)

private def JointCoordinateRegularity (p : List (Fin n) → ι → ℝ → (Fin n → ℝ) →ᵇ ℝ)
    (m : ℕ) (T : ℝ) : Prop :=
  ∀ w i, ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => p w i z.1 z.2) (Icc 0 T ×ˢ univ)

private def rhsCoordinateJetTrajectory (c : StationarySymmetricSystem (Fin n → ℝ) ι J)
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → Fin n) (p : List (Fin n) → ι → ℝ → (Fin n → ℝ) →ᵇ ℝ)
    (hCont : ∀ w i T, 0 ≤ T → ContinuousOn (p w i) (Icc 0 T))
    (hSmooth : ∀ w i t, 0 ≤ t → ContDiff ℝ ∞ (p w i t : (Fin n → ℝ) → ℝ))
    (hJet : ∀ w i t, 0 ≤ t → (p w i t : (Fin n → ℝ) → ℝ) =
      iterDirectional coordinateDirection w (p [] i t : (Fin n → ℝ) → ℝ))
    (i : ι) :
    CoordinateJetTrajectory (JointCoordinateRegularity p) (fun t => c.inverseMassProduct hS hc
      (c.spatialActionBCF hS hc a (fun w j => p w j t)) i) := by
  let U (w : List (Fin n)) (i : ι) : CoordinateJetTrajectory (JointCoordinateRegularity p) (p w i) :=
    ⟨fun q => p (q ++ w) i, fun q => hCont (q ++ w) i,hSmooth w i,(fun q t ht => by
      rw [hJet (q++w) i t ht,iterDirectional_append,← hJet w i t ht]),fun q _ _ hReg => hReg (q++w) i⟩
  let A (j : J) (i l : ι) := boundedCoefficient hS (c.flux_smooth j i l).continuous
    (b := 0) (fun x hx => by rw [hc.flux_eq_zero j x hx]; rfl)
  let B (i l : ι) := boundedCoefficient hS (c.lower_smooth i l).continuous
    (b := 0) (fun x hx => by rw [hc.lower_eq_zero x hx]; rfl)
  let M (i l : ι) := boundedCoefficient hS (c.inverseMass_smooth i l).continuous
    (b := (1 : Matrix ι ι ℝ) i l) (fun x hx => by simp [inverseMass,hc.mass_eq_one x hx])
  let F (t : ℝ) := c.spatialActionBCF hS hc a (fun w j => p w j t)
  let hF (i : ι) : CoordinateJetTrajectory (JointCoordinateRegularity p) (fun t => F t i) := by
    have hB := CoordinateJetTrajectory.matrix B c.lower_smooth hS
      (fun i l => ⟨0,fun x hx => by change c.lower x i l = 0; rw [hc.lower_eq_zero x hx]; rfl⟩)
      (fun t l => p [] l t) (U []) i
    have hA (j : J) := CoordinateJetTrajectory.matrix (A j) (c.flux_smooth j) hS
      (fun i l => ⟨0,fun x hx => by change c.flux j x i l = 0; rw [hc.flux_eq_zero j x hx]; rfl⟩)
      (fun t l => p [a j] l t) (U [a j]) i
    have he : (fun t => F t i) = fun t => coefficientProduct B (fun j => p [] j t) i -
          ∑ k, coefficientProduct (A k) (fun j => p [a k] j t) i := by
      funext t
      ext x
      rw [show F t i x = _ from c.spatialActionBCF_apply hS hc a _ x i]
      rw [BoundedContinuousFunction.sub_apply]
      rw [show (∑ k, coefficientProduct (A k) (fun j => p [a k] j t) i) x = ∑ k,
        coefficientProduct (A k) (fun j => p [a k] j t) i x from
        map_sum (BoundedContinuousFunction.evalCLM ℝ x) _ _]
      simp only [coefficientProduct_apply,Matrix.mulVec,dotProduct]
      rfl
    rw [he]
    exact hB.sub (CoordinateJetTrajectory.sum Finset.univ hA)
  have hM (i l : ι) : ∃ d : ℝ, ∀ x ∉ S, M i l x = d := by
    refine ⟨(1 : Matrix ι ι ℝ) i l,fun x hx => ?_⟩
    change c.inverseMass x i l = (1 : Matrix ι ι ℝ) i l
    simp [inverseMass,hc.mass_eq_one x hx]
  exact CoordinateJetTrajectory.matrix M c.inverseMass_smooth hS hM F hF i

/-- Every spatial jet of the classical cutoff evolution is differentiable in time
in the supremum norm. Its derivative is the corresponding spatial jet of the
original time right-hand side, with continuous trajectories on finite slabs. -/
theorem ConstantOutside.coordinateJetEvolution
    (c : StationarySymmetricSystem (Fin n → ℝ) ι J)
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → Fin n) (p : List (Fin n) → ι → ℝ → (Fin n → ℝ) →ᵇ ℝ)
    (hCont : ∀ w i T, 0 ≤ T → ContinuousOn (p w i) (Icc 0 T))
    (hSmooth : ∀ w i t, 0 ≤ t → ContDiff ℝ ∞ (p w i t : (Fin n → ℝ) → ℝ))
    (hJet : ∀ w i t, 0 ≤ t → (p w i t : (Fin n → ℝ) → ℝ) =
      iterDirectional coordinateDirection w (p [] i t : (Fin n → ℝ) → ℝ))
    (hTime : ∀ t ≥ 0, (fun i => p [] i t) - (fun i => p [] i 0) =
      ∫ s in 0..t, c.inverseMassProduct hS hc (c.spatialActionBCF hS hc a (fun w j => p w j s))) :
    let G (t : ℝ) := c.inverseMassProduct hS hc (c.spatialActionBCF hS hc a (fun w j => p w j t))
    ∃ g : List (Fin n) → ι → ℝ → (Fin n → ℝ) →ᵇ ℝ,
      (∀ w i T t, t ∈ Icc 0 T → HasDerivWithinAt (p w i) (g w i t) (Icc 0 T) t) ∧
      (∀ w i T, 0 ≤ T → ContinuousOn (g w i) (Icc 0 T)) ∧
      (∀ w i t, 0 ≤ t → p w i t - p w i 0 = ∫ s in 0..t, g w i s) ∧
      (∀ w i t, 0 ≤ t → (g w i t : (Fin n → ℝ) → ℝ) =
        iterDirectional coordinateDirection w (G t i : (Fin n → ℝ) → ℝ)) ∧
      ∀ (m : ℕ) (T : ℝ),
        (∀ w i, ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => p w i z.1 z.2) (Icc 0 T ×ˢ univ)) →
        ∀ w i, ContDiffOn ℝ m (fun z : ℝ × (Fin n → ℝ) => g w i z.1 z.2) (Icc 0 T ×ˢ univ) := by
  let G (t : ℝ) := c.inverseMassProduct hS hc (c.spatialActionBCF hS hc a (fun w j => p w j t))
  let W (i : ι) := rhsCoordinateJetTrajectory c hS hc a p hCont hSmooth hJet i
  let g (w : List (Fin n)) (i : ι) := (W i).jet w
  have h₀ (i : ι) (t : ℝ) (ht : 0 ≤ t) : g [] i t = G t i :=
    BoundedContinuousFunction.ext fun x => congrFun ((W i).jet_eq [] t ht) x
  have hSpatial (w : List (Fin n)) (i : ι) (t : ℝ) (ht : 0 ≤ t) :
      (g w i t : (Fin n → ℝ) → ℝ) =
        iterDirectional coordinateDirection w (g [] i t : (Fin n → ℝ) → ℝ) := by
    rw [h₀ i t ht]
    exact (W i).jet_eq w t ht
  have hIntegral (i : ι) (t : ℝ) (ht : 0 ≤ t) :
      p [] i t - p [] i 0 = ∫ s in 0..t, g [] i s := by
    let ev : (ι → (Fin n → ℝ) →ᵇ ℝ) →L[ℝ] ((Fin n → ℝ) →ᵇ ℝ) := ContinuousLinearMap.proj i
    have hContG : ContinuousOn (fun s => G s) (Icc 0 t) := continuousOn_pi.mpr fun j => by
      apply ((W j).timeContinuous [] t ht).congr
      exact fun s hs => (h₀ j s hs.1).symm
    have hInt : IntervalIntegrable G volume 0 t :=
      (by simpa only [uIcc_of_le ht] using hContG : ContinuousOn G (uIcc 0 t)).intervalIntegrable
    have h := congrArg ev (hTime t ht)
    rw [map_sub,← ev.intervalIntegral_comp_comm hInt] at h
    refine h.trans (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le ht] at hs
    exact (h₀ i s hs.1).symm
  have hEq (i : ι) := coordinateJet_timeEquation_of_integral (fun w => p w i) (fun w => g w i)
    (hSmooth [] i) (fun w => hJet w i)
    (fun t ht => (h₀ i t ht).symm ▸ (W i).spaceSmooth t ht)
    (fun w t ht => hSpatial w i t ht) (fun w => (W i).timeContinuous w) (hIntegral i)
  exact ⟨g,fun w i => (hEq i).1 w,fun w i => (W i).timeContinuous w,fun w i => (hEq i).2 w,
    fun w i => (W i).jet_eq w,fun m T hReg w i => (W i).jointRegular w m T hReg⟩

end
end ExtremalKerr.StationarySymmetricSystem
