import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Sequential weak compactness in the real Hilbert spaces used for the
Galerkin limit. -/

namespace ExtremalKerr
noncomputable section
open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A bounded sequence in a separable real Hilbert space has a weakly
convergent subsequence whose limit obeys the same norm bound. -/
theorem exists_weakSubsequence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {u : ℕ → H} {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ v : H, Tendsto (fun n => ⟪u (σ n), v⟫_ℝ) atTop (𝓝 ⟪w, v⟫_ℝ) := by
  let J := toDual ℝ H
  let f (n : ℕ) : WeakDual ℝ H := (J (u n)).toWeakDual
  have hball : ∀ n, f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C := by
    intro n
    change J (u n) ∈ Metric.closedBall 0 C
    simpa only [Metric.mem_closedBall,dist_zero_right,J,LinearIsometryEquiv.norm_map] using hC n
  obtain ⟨g,hg,σ,hσ,hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) C) hball
  let w := J.symm g.toStrongDual
  have hGw : J w = g.toStrongDual := J.apply_symm_apply _
  have hw : ‖w‖ ≤ C := by
    have hn : ‖g.toStrongDual‖ ≤ C := by simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using hg
    simpa only [← hGw,LinearIsometryEquiv.norm_map] using hn
  refine ⟨w,hw,σ,hσ,fun v => ?_⟩
  have he := (WeakDual.eval_continuous v).continuousAt.tendsto.comp hlim
  change Tendsto (fun n => J (u (σ n)) v) atTop (𝓝 (g.toStrongDual v)) at he
  rwa [← hGw] at he

end
end ExtremalKerr
