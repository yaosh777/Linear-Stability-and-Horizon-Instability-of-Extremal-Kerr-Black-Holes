import ExtremalKerr.StationaryCompactUniqueness
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Time reversal and compact energy uniqueness give an ambient smooth
representative for the future cutoff evolution. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter Set Matrix
open scoped ContDiff BoundedContinuousFunction Topology Pointwise

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The equation for the reversed time coordinate has the same mass matrix
and opposite spatial terms. -/
def reverseTime (c : StationarySymmetricSystem E ι J) : StationarySymmetricSystem E ι J where
  direction := c.direction
  mass := c.mass
  flux j x := -c.flux j x
  lower x := -c.lower x
  mass_symm := c.mass_symm
  flux_symm j x i l := by simp only [Matrix.neg_apply,c.flux_symm j x i l]
  mass_pos := c.mass_pos
  mass_smooth := c.mass_smooth
  flux_smooth j i l := (c.flux_smooth j i l).neg
  lower_smooth i l := (c.lower_smooth i l).neg

omit [Fintype J] in
theorem ConstantOutside.reverseTime (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hc : c.ConstantOutside S) : c.reverseTime.ConstantOutside S := by
  refine ⟨hc.mass_eq_one,fun j x hx => ?_,fun x hx => ?_⟩
  · change -c.flux j x = 0
    rw [hc.flux_eq_zero j x hx,neg_zero]
  · change -c.lower x = 0
    rw [hc.lower_eq_zero x hx,neg_zero]

theorem reverseTime_spatialAction (c : StationarySymmetricSystem E ι J)
    (u : E → ι → ℝ) (x : E) :
    c.reverseTime.unitMassSystem.normalizedSpatialAction u x =
      -c.unitMassSystem.normalizedSpatialAction u x := by
  funext i
  simp only [unitMassSystem_normalizedSpatialAction,reverseTime,Matrix.neg_apply,neg_mul,
    Finset.sum_neg_distrib,Pi.neg_apply]
  ring

private def initialTimeCutoff (t : ℝ) : ℝ := Real.smoothTransition (4*(t+1/2))

private theorem initialTimeCutoff_smooth : ContDiff ℝ ∞ initialTimeCutoff := by
  unfold initialTimeCutoff
  fun_prop

private theorem initialTimeCutoff_one {t : ℝ} (ht : -(1/4 : ℝ) ≤ t) : initialTimeCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem initialTimeCutoff_zero {t : ℝ} (ht : t ≤ -(1/2 : ℝ)) : initialTimeCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Smooth compactly supported data for a Cartesian cutoff system have a
future classical solution that is the restriction of a globally smooth
ambient function, including at the initial time. -/
theorem ConstantOutside.exists_ambientSmoothCoordinateEvolution
    {n : ℕ} (c : StationarySymmetricSystem (Fin n → ℝ) ι J)
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → Fin n) (ha : ∀ j, coordinateDirection (a j) = c.direction j)
    (u₀ : ι → (Fin n → ℝ) →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : (Fin n → ℝ) → ℝ))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    ∃ u du : ℝ → ι → (Fin n → ℝ) →ᵇ ℝ,
      u 0 = u₀ ∧
      (∀ i, ContDiff ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => u z.1 i z.2)) ∧
      (∀ t ≥ 0, HasDerivAt u (du t) t) ∧
      (∀ t ≥ 0, ∀ x, c.mass x *ᵥ (fun i => du t i x) =
        c.unitMassSystem.normalizedSpatialAction (fun y i => u t i y) x) ∧
      ∃ Q : Set (Fin n → ℝ), IsCompact Q ∧ ∀ t ≥ 0, ∀ x ∉ Q, ∀ i, u t i x = 0 := by
  let Q₁ := K ∪ (S + Metric.closedBall 0 1)
  have hQ₁ : IsCompact Q₁ := hK.union (hS.add (isCompact_closedBall _ _))
  obtain ⟨v,dv,hInitV,hvSmooth,hvSupp,_,hDv,hEqV⟩ :=
    (hc.reverseTime c).exists_smoothCoordinateEvolution c.reverseTime hS a ha u₀ hu₀ hK hK₀
  let Q₂ := Q₁ ∪ (S + Metric.closedBall 0 1)
  have hQ₂ : IsCompact Q₂ := hQ₁.union (hS.add (isCompact_closedBall _ _))
  obtain ⟨f,df,hInitF,hfSmooth,hfSupp,hJoint,hDf,hEqF⟩ :=
    hc.exists_smoothCoordinateEvolution c hS a ha (v 1) (fun i => hvSmooth i 1 zero_le_one)
      hQ₁ (hvSupp 1 zero_le_one)
  have hBack (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 1-s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hTimeBack (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r => v (1-r)) (-dv (1-s)) (Icc 0 1) s := by
    have hinner : HasDerivWithinAt (fun r : ℝ => 1-r) (-1) (Icc 0 1) s := by
      exact ((hasDerivAt_id s).const_sub (1 : ℝ)).hasDerivWithinAt
    simpa only [Function.comp_def,neg_one_smul] using (hDv 1 (1-s) (hBack s hs)).scomp s hinner hBack
  have hPDEBack (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
      c.mass x *ᵥ (fun i => (-dv (1-s)) i x) =
        c.unitMassSystem.normalizedSpatialAction (fun y i => v (1-s) i y) x := by
    change c.mass x *ᵥ (-(fun i => dv (1-s) i x)) = _
    rw [Matrix.mulVec_neg,show c.mass x *ᵥ (fun i => dv (1-s) i x) =
      c.reverseTime.unitMassSystem.normalizedSpatialAction (fun y i => v (1-s) i y) x from
        hEqV (1-s) (hBack s hs).1 x,reverseTime_spatialAction,neg_neg]
  have hEqual := hc.compactEvolution_unique MeasureTheory.volume c hS hQ₂ zero_le_one
    (u := f) (v := fun r => v (1-r)) (du := df) (dv := fun r => -dv (1-r))
    (by simpa only [sub_zero] using hInitF) (hDf 1) hTimeBack
    (fun s hs i => hfSmooth i s hs.1)
    (fun s hs i => hvSmooth i (1-s) (hBack s hs).1)
    (fun s hs x hx i => ⟨hfSupp s hs.1 x hx i,hvSupp (1-s) (hBack s hs).1 x (fun h => hx (Or.inl h)) i⟩)
    (fun s hs => hEqF s hs.1) hPDEBack
  have hAt₁ : f 1 = u₀ := (hEqual 1 ⟨zero_le_one,le_rfl⟩).trans (by simpa using hInitV)
  let u (t : ℝ) := initialTimeCutoff t • f (t+1)
  let du (t : ℝ) := df (t+1)
  have hShift (t : ℝ) (ht : -(1/4 : ℝ) ≤ t) : u t = f (t+1) := by
    simp only [u,initialTimeCutoff_one ht,one_smul]
  have hShiftD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt u (du t) t := by
    have h := (hDf (t+2) (t+1) ⟨by linarith,by linarith⟩).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))
    have h' : HasDerivAt (fun s => f (s+1)) (df (t+1)) t := by
      simpa only [Function.comp_def,id_eq,one_smul] using h.scomp t ((hasDerivAt_id t).add_const (1 : ℝ))
    refine h'.congr_of_eventuallyEq ?_
    exact (lt_mem_nhds (show -(1/4 : ℝ) < t by linarith)).mono fun s hs => hShift s hs.le
  have hSmooth (i : ι) : ContDiff ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => u z.1 i z.2) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : -1 < z.1
    · let sh (z : ℝ × (Fin n → ℝ)) := (z.1+1,z.2)
      have hsh : ContDiff ℝ ∞ sh := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
      have hN : Icc (0 : ℝ) (z.1+2) ×ˢ (univ : Set (Fin n → ℝ)) ∈ 𝓝 (sh z) :=
        prod_mem_nhds (Icc_mem_nhds (by change 0 < z.1+1; linarith) (by change z.1+1 < z.1+2; linarith)) univ_mem
      have hF := (hJoint i (z.1+2) (by linarith)).contDiffAt hN
      have h := (initialTimeCutoff_smooth.comp contDiff_fst).contDiffAt.mul (hF.comp z hsh.contDiffAt)
      exact h
    · have hN : {y : ℝ × (Fin n → ℝ) | y.1 < -(1/2 : ℝ)} ∈ 𝓝 z :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (by show z.1 < -(1/2 : ℝ); linarith)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.mem_of_superset hN fun y hy => ?_)
      change (initialTimeCutoff y.1 • f (y.1+1)) i y.2 = 0
      simp [initialTimeCutoff_zero hy.le]
  have hAt₀ : u 0 = u₀ := (hShift 0 (by norm_num)).trans (by simpa using hAt₁)
  refine ⟨u,du,hAt₀,hSmooth,hShiftD,?_,Q₂,hQ₂,?_⟩
  · intro t ht x
    rw [hShift t (by linarith)]
    exact hEqF (t+1) (by linarith) x
  · intro t ht x hx i
    rw [hShift t (by linarith)]
    exact hfSupp (t+1) (by linarith) x hx i

end
end ExtremalKerr.StationarySymmetricSystem
