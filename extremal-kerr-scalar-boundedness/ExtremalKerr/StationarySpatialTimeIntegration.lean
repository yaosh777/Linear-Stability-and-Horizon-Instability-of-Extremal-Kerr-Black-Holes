import ExtremalKerr.StationaryContinuousTimeEquation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Spatial Cartesian derivatives commute with finite time integrals of continuous spatial jets. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff BoundedContinuousFunction Topology Interval

variable {n : ℕ}

private theorem continuousOn_eval_time {g : ℝ → (Fin n → ℝ) →ᵇ ℝ} {s : Set ℝ}
    (hg : ContinuousOn g s) (K : Set (Fin n → ℝ)) :
    ContinuousOn (fun z : (Fin n → ℝ) × ℝ => g z.2 z.1) (K ×ˢ s) :=
  (continuous_eval : Continuous (fun z : (((Fin n → ℝ) →ᵇ ℝ) × (Fin n → ℝ)) => z.1 z.2))
    |>.comp_continuousOn (((hg.comp continuous_snd.continuousOn (fun _ hx => hx.2)).prodMk
      continuous_fst.continuousOn))

/-- For bounded continuous states with continuous Cartesian derivative states on
a finite time interval, the spatial differential of the time integral is the
time integral of the spatial differential. -/
theorem hasFDerivAt_timeIntegral_of_coordinateDerivatives
    (g : ℝ → (Fin n → ℝ) →ᵇ ℝ) (dg : Fin n → ℝ → (Fin n → ℝ) →ᵇ ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hg : ContinuousOn g (Icc 0 t))
    (hdg : ∀ j, ContinuousOn (dg j) (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, ∀ x, HasFDerivAt (g s : (Fin n → ℝ) → ℝ)
      (coordinateDifferential (fun j => dg j s x)) x) (x : Fin n → ℝ) :
    HasFDerivAt (fun y => ∫ s in 0..t, g s y)
      (∫ s in 0..t, coordinateDifferential (fun j => dg j s x)) x := by
  let D (y : Fin n → ℝ) (s : ℝ) := coordinateDifferential (fun j => dg j s y)
  have hEval (y : Fin n → ℝ) : ContinuousOn (fun s => g s y) (Icc 0 t) :=
    (BoundedContinuousFunction.evalCLM ℝ y).continuous.comp_continuousOn hg
  have hDer (y : Fin n → ℝ) : ContinuousOn (D y) (Icc 0 t) :=
    coordinateDifferential.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun j =>
        (BoundedContinuousFunction.evalCLM ℝ y).continuous.comp_continuousOn (hdg j)
  let K := Metric.closedBall x 1 ×ˢ Icc 0 t
  have hJoint : ContinuousOn (fun z : (Fin n → ℝ) × ℝ => D z.1 z.2) K :=
    coordinateDifferential.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun j => continuousOn_eval_time (hdg j) (Metric.closedBall x 1)
  obtain ⟨C,hC⟩ := (isCompact_closedBall x 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn hJoint
  have hSub : Ι 0 t ⊆ Icc 0 t := by
    simpa only [uIcc_of_le ht] using (uIoc_subset_uIcc (a := 0) (b := t))
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => g s y) (F' := D) (bound := fun _ => C) (Metric.ball_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun y => ((hEval y).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hSub le_rfl)
  · exact (by simpa only [uIcc_of_le ht] using hEval x : ContinuousOn (fun s => g s x) (uIcc 0 t)).intervalIntegrable
  · exact ((hDer x).aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono hSub le_rfl)
  · exact Eventually.of_forall fun s hs y hy => hC (y,s) ⟨Metric.ball_subset_closedBall hy,hSub hs⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s hs y _ => hd s (hSub hs) y

/-- The spatial derivative words of a time integral are the integrals of the
corresponding spatial derivatives when all jet trajectories are continuous. -/
theorem iterDirectional_timeIntegral_of_coordinateJets
    (g : List (Fin n) → ℝ → (Fin n → ℝ) →ᵇ ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hCont : ∀ w, ContinuousOn (g w) (Icc 0 t))
    (hSmooth : ∀ s ∈ Icc 0 t, ContDiff ℝ ∞ (g [] s : (Fin n → ℝ) → ℝ))
    (hJet : ∀ w s, s ∈ Icc 0 t → (g w s : (Fin n → ℝ) → ℝ) =
      iterDirectional coordinateDirection w (g [] s : (Fin n → ℝ) → ℝ))
    (w : List (Fin n)) :
    iterDirectional coordinateDirection w (fun y => ∫ s in 0..t, g [] s y) =
      fun y => ∫ s in 0..t, g w s y := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [iterDirectional,ih]
    funext x
    let D (s : ℝ) := coordinateDifferential (fun k => g (k::w) s x)
    have hD (s : ℝ) (hs : s ∈ Icc 0 t) (y : Fin n → ℝ) :
        HasFDerivAt (g w s : (Fin n → ℝ) → ℝ)
          (coordinateDifferential (fun k => g (k::w) s y)) y := by
      have h : DifferentiableAt ℝ (g w s : (Fin n → ℝ) → ℝ) y := by
        rw [hJet w s hs]
        exact (iterDirectional_smooth coordinateDirection w (hSmooth s hs)).differentiable (by simp) y
      have he (k : Fin n) : g (k::w) s y =
          directional (coordinateDirection k) (g w s : (Fin n → ℝ) → ℝ) y := by
        rw [hJet (k::w) s hs,hJet w s hs,iterDirectional]
      simpa only [he,coordinateDifferential_fderiv] using h.hasFDerivAt
    have h := hasFDerivAt_timeIntegral_of_coordinateDerivatives (g w) (fun k => g (k::w)) ht
      (hCont w) (fun k => hCont (k::w)) hD x
    have hContD : ContinuousOn D (Icc 0 t) := coordinateDifferential.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun k =>
        (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp_continuousOn (hCont (k::w))
    have hInt : IntervalIntegrable D volume 0 t :=
      (by simpa only [uIcc_of_le ht] using hContD : ContinuousOn D (uIcc 0 t)).intervalIntegrable
    unfold directional
    rw [h.fderiv]
    let ev := ContinuousLinearMap.apply ℝ ℝ (coordinateDirection j)
    change ev (∫ s in 0..t, D s) = _
    rw [← ev.intervalIntegral_comp_comm hInt]
    exact intervalIntegral.integral_congr fun s _ => coordinateDifferential_direction _ _

/-- Differentiating the zeroth-jet integral identity in space gives the
classical time equation for every spatial derivative. -/
theorem coordinateJet_timeEquation_of_integral
    (p g : List (Fin n) → ℝ → (Fin n → ℝ) →ᵇ ℝ)
    (hSmooth : ∀ t ≥ 0, ContDiff ℝ ∞ (p [] t : (Fin n → ℝ) → ℝ))
    (hJet : ∀ w t, 0 ≤ t → (p w t : (Fin n → ℝ) → ℝ) =
      iterDirectional coordinateDirection w (p [] t : (Fin n → ℝ) → ℝ))
    (hgSmooth : ∀ t ≥ 0, ContDiff ℝ ∞ (g [] t : (Fin n → ℝ) → ℝ))
    (hgJet : ∀ w t, 0 ≤ t → (g w t : (Fin n → ℝ) → ℝ) =
      iterDirectional coordinateDirection w (g [] t : (Fin n → ℝ) → ℝ))
    (hgCont : ∀ w T, 0 ≤ T → ContinuousOn (g w) (Icc 0 T))
    (hTime : ∀ t ≥ 0, p [] t - p [] 0 = ∫ s in 0..t, g [] s) :
    (∀ w T t, t ∈ Icc 0 T → HasDerivWithinAt (p w) (g w t) (Icc 0 T) t) ∧
    ∀ w t, 0 ≤ t → p w t - p w 0 = ∫ s in 0..t, g w s := by
  have hEval (w : List (Fin n)) (t : ℝ) (ht : 0 ≤ t) (x : Fin n → ℝ) :
      (∫ s in 0..t, g w s) x = ∫ s in 0..t, g w s x := by
    let ev : ((Fin n → ℝ) →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have hInt : IntervalIntegrable (g w) volume 0 t :=
      (by simpa only [uIcc_of_le ht] using hgCont w t ht :
        ContinuousOn (g w) (uIcc 0 t)).intervalIntegrable
    exact (ev.intervalIntegral_comp_comm hInt).symm
  have hInt (w : List (Fin n)) (t : ℝ) (ht : 0 ≤ t) :
      p w t - p w 0 = ∫ s in 0..t, g w s := by
    have hEq : (fun x => p [] t x - p [] 0 x) = fun x => ∫ s in 0..t, g [] s x :=
      funext fun x => congrArg (fun f : (Fin n → ℝ) →ᵇ ℝ => f x) (hTime t ht) |>.trans (hEval [] t ht x)
    have hComm := iterDirectional_timeIntegral_of_coordinateJets g ht
      (fun w => hgCont w t ht) (fun s hs => hgSmooth s hs.1)
      (fun w s hs => hgJet w s hs.1) w
    have h := congrArg (iterDirectional coordinateDirection w) hEq
    rw [iterDirectional_sub coordinateDirection w (hSmooth t ht) (hSmooth 0 le_rfl),hComm,
      ← hJet w t ht,← hJet w 0 le_rfl] at h
    ext x
    exact (congrFun h x).trans (hEval w t ht x).symm
  exact ⟨fun w => hasDerivWithinAt_of_futureIntegral (hgCont w) (hInt w),hInt⟩

end
end ExtremalKerr.StationarySymmetricSystem
