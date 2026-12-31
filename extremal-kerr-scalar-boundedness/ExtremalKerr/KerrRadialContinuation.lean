import ExtremalKerr.KerrRadialCutoffComparison
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Smooth patching along an exhaustion of the radial domains of dependence. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Filter Set Matrix Real StationarySymmetricSystem
open scoped ContDiff BoundedContinuousFunction Topology

private def exhaustionScore (z : ℝ × WaveCoordinates) : ℝ := 2+(z.2 0)^2+(128*z.1)^2

private def exhaustionWeight (n : ℕ) (z : ℝ × WaveCoordinates) : ℝ :=
  smoothTransition ((n : ℝ)+2-exhaustionScore z)-smoothTransition ((n : ℝ)+1-exhaustionScore z)

private theorem exhaustionScore_smooth : ContDiff ℝ ∞ exhaustionScore := by
  unfold exhaustionScore
  fun_prop

private theorem exhaustionWeight_smooth (n : ℕ) : ContDiff ℝ ∞ (exhaustionWeight n) := by
  unfold exhaustionWeight
  exact (smoothTransition.contDiff.comp (contDiff_const.sub exhaustionScore_smooth)).sub
    (smoothTransition.contDiff.comp (contDiff_const.sub exhaustionScore_smooth))

private theorem exhaustionScore_ge (z : ℝ × WaveCoordinates) :
    |z.2 0|+128*z.1 ≤ exhaustionScore z := by
  unfold exhaustionScore
  nlinarith only [sq_nonneg (|z.2 0|-1),sq_abs (z.2 0),sq_nonneg (128*z.1-1)]

private theorem exhaustionWeight_zero_of_ge {n N : ℕ} {z : ℝ × WaveCoordinates}
    (h : exhaustionScore z ≤ N) (hn : N ≤ n) : exhaustionWeight n z = 0 := by
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  unfold exhaustionWeight
  rw [smoothTransition.one_of_one_le (by linarith),smoothTransition.one_of_one_le (by linarith),sub_self]

private theorem exhaustionWeight_lt {n : ℕ} {z : ℝ × WaveCoordinates}
    (h : exhaustionWeight n z ≠ 0) : exhaustionScore z < (n : ℝ)+2 := by
  by_contra! hz
  exact h (by unfold exhaustionWeight
              rw [smoothTransition.zero_of_nonpos (by linarith),
                smoothTransition.zero_of_nonpos (by linarith),sub_self])

private theorem exhaustionWeight_sum (N : ℕ) (z : ℝ × WaveCoordinates) :
    (∑ n ∈ Finset.range N, exhaustionWeight n z) =
      smoothTransition ((N : ℝ)+1-exhaustionScore z) := by
  induction N with
  | zero =>
    have h : 1-exhaustionScore z ≤ 0 := by
      unfold exhaustionScore
      nlinarith only [sq_nonneg (z.2 0),sq_nonneg (128*z.1)]
    simp [smoothTransition.zero_of_nonpos h]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,exhaustionWeight]
    push_cast
    rw [show (N : ℝ)+1+1-exhaustionScore z = (N : ℝ)+2-exhaustionScore z by ring]
    ring

variable {M : ℝ} {hM : 0 < M} {u₀ : Fin 6 → WaveCoordinates →ᵇ ℝ}

private def patchedState (f : ∀ n : ℕ, KerrRadialCutoffSolution M hM ((n : ℝ)+2) u₀)
    (z : ℝ × WaveCoordinates) (i : Fin 6) : ℝ :=
  ∑' n : ℕ, exhaustionWeight n z*(f n).u z.1 i z.2

private theorem patchedState_finite (f : ∀ n : ℕ, KerrRadialCutoffSolution M hM ((n : ℝ)+2) u₀)
    (N : ℕ) (z : ℝ × WaveCoordinates) (hN : exhaustionScore z ≤ N) (i : Fin 6) :
    patchedState f z i = ∑ n ∈ Finset.range N, exhaustionWeight n z*(f n).u z.1 i z.2 := by
  exact tsum_eq_sum fun n hn => by
    have h : N ≤ n := Nat.le_of_not_gt fun hl => hn (Finset.mem_range.mpr hl)
    rw [exhaustionWeight_zero_of_ge hN h,zero_mul]

private theorem patchedState_smooth (f : ∀ n : ℕ, KerrRadialCutoffSolution M hM ((n : ℝ)+2) u₀) (i : Fin 6) :
    ContDiff ℝ ∞ (fun z => patchedState f z i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨N,hN⟩ := exists_nat_gt (exhaustionScore z)
  have hF : ContDiff ℝ ∞ (fun w : ℝ × WaveCoordinates =>
      ∑ n ∈ Finset.range N, exhaustionWeight n w*(f n).u w.1 i w.2) :=
    ContDiff.sum fun n _ => (exhaustionWeight_smooth n).mul ((f n).smooth i)
  refine hF.contDiffAt.congr_of_eventuallyEq ?_
  exact Filter.mem_of_superset ((isOpen_lt exhaustionScore_smooth.continuous continuous_const).mem_nhds hN)
    fun w hw => patchedState_finite f N w hw.le i

private theorem patchedState_agree (f : ∀ n : ℕ, KerrRadialCutoffSolution M hM ((n : ℝ)+2) u₀)
    {z : ℝ × WaveCoordinates} (ht : 0 ≤ z.1) (N : ℕ) (hN : |z.2 0|+128*z.1 < (N : ℝ)+2) (i : Fin 6) :
    patchedState f z i = (f N).u z.1 i z.2 := by
  obtain ⟨B,hB⟩ := exists_nat_gt (exhaustionScore z)
  rw [patchedState_finite f B z hB.le]
  have hTerm (n : ℕ) :
      exhaustionWeight n z*(f n).u z.1 i z.2 = exhaustionWeight n z*(f N).u z.1 i z.2 := by
    by_cases hn : exhaustionWeight n z = 0
    · simp [hn]
    have hn' := (exhaustionScore_ge z).trans_lt (exhaustionWeight_lt hn)
    have hmin : |z.2 0|+128*z.1 < min ((n : ℝ)+2) ((N : ℝ)+2) := lt_min hn' hN
    have hp := (f n).agree (f N) z.1 ht z.2 (by linarith only [hmin])
    rw [congrFun hp i]
  simp_rw [hTerm]
  rw [← Finset.sum_mul,exhaustionWeight_sum,smoothTransition.one_of_one_le (by linarith),one_mul]

/-- The radial exhaustion gives a smooth ambient state on all future times.
It solves the uncut coordinate equation on the angular neighborhood of the
physical sphere where the fixed angular cutoff is identically one. -/
theorem exists_global_kerrCoordinate_state (hM : 0 < M)
    (u₀ : Fin 6 → WaveCoordinates →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : WaveCoordinates → ℝ))
    {K : Set WaveCoordinates} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    ∃ U : ℝ × WaveCoordinates → Fin 6 → ℝ,
      (∀ i, ContDiff ℝ ∞ (fun z => U z i)) ∧
      (∀ x i, U (0,x) i = u₀ i x) ∧
      ∀ t ≥ 0, ∀ x : WaveCoordinates, (∀ j : Fin 3, |x j.succ| ≤ 3/2) →
        (kerrCoordinateSystem M hM).mass x *ᵥ (fun i => deriv (fun s => U (s,x) i) t) =
          (kerrCoordinateSystem M hM).unitMassSystem.normalizedSpatialAction (fun y => U (t,y)) x := by
  let f (n : ℕ) := Classical.choice (exists_kerrRadialCutoffSolution hM ((n : ℝ)+2) u₀ hu₀ hK hK₀)
  let U := patchedState f
  refine ⟨U,patchedState_smooth f,?_,?_⟩
  · intro x i
    obtain ⟨N,hN⟩ := exists_nat_gt |x 0|
    change patchedState f (0,x) i = u₀ i x
    rw [patchedState_agree f (z := (0,x)) le_rfl N (by dsimp; linarith) i,(f N).initial]
  · intro t ht x hA
    obtain ⟨N,hN⟩ := exists_nat_gt (|x 0|+128*t)
    have hRadius : |x 0|+128*t < (N : ℝ)+2 := by linarith
    have hLocalX (i : Fin 6) : (fun y => U (t,y) i) =ᶠ[𝓝 x] fun y => (f N).u t i y := by
      refine Filter.mem_of_superset ((isOpen_lt
        (((continuous_apply (0 : Fin 4)).abs).add continuous_const) continuous_const).mem_nhds hRadius) ?_
      exact fun y hy => patchedState_agree f (z := (t,y)) ht N hy i
    have hLocalT (i : Fin 6) :
        (fun s => U (s,x) i) =ᶠ[𝓝[Ici 0] t] fun s => (f N).u s i x := by
      have hO : {s : ℝ | |x 0|+128*s < (N : ℝ)+2} ∈ 𝓝 t :=
        (isOpen_lt (continuous_const.add (continuous_const.mul continuous_id)) continuous_const).mem_nhds hRadius
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hO] with s hs hs'
      exact patchedState_agree f (z := (s,x)) hs N hs' i
    have hDT (i : Fin 6) : deriv (fun s => U (s,x) i) t = (f N).du t i x := by
      have hT := ((f N).timeDerivative_eval t ht x i).hasDerivWithinAt (s := Ici 0)
      have hU : DifferentiableAt ℝ (fun s => U (s,x) i) t :=
        ((patchedState_smooth f i).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
          (by simp) t
      have hEq := hT.congr_of_eventuallyEq_of_mem (hLocalT i) ht
      have hUnique := uniqueDiffOn_Ici 0 t ht
      exact ((hU.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin hUnique).symm.trans
        (hEq.derivWithin hUnique)
    have he : |x 0| ≤ (N : ℝ)+2 := by linarith
    obtain ⟨hm,hf,hl⟩ := kerrRadialCutoffSystem_agrees M hM he hA
    simp_rw [hDT]
    rw [← hm,(f N).equation t ht x]
    funext i
    simp only [unitMassSystem_normalizedSpatialAction,hf,hl]
    have hV (j : Fin 6) : U (t,x) j = (f N).u t j x := (hLocalX j).eq_of_nhds
    have hDer (j : Fin 6) : fderiv ℝ (fun y => U (t,y) j) x =
        fderiv ℝ (fun y => (f N).u t j y) x := (hLocalX j).fderiv_eq
    simp only [hV,directional,hDer]
    rfl

end
end ExtremalKerr.Chart.Energy.Frame
