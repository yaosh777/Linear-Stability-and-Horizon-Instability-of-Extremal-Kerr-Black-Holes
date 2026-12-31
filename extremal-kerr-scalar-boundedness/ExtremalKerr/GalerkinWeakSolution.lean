import ExtremalKerr.GalerkinWeakLimit
import ExtremalKerr.GalerkinTrialSpaces

/-! Simultaneous validity of the weak equation for all separated tests
with compact spatial support. -/

namespace ExtremalKerr.GalerkinBasis
noncomputable section
open MeasureTheory MeasureTheory.Measure Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

open StationarySymmetricSystem

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype J] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Galerkin weak solution satisfies the equation for every smooth
spatial test supported in the given compact set and every admissible
temporal test. The uniform bound allows the finite systems of test
identities to be imposed simultaneously by weak compactness. -/
theorem exists_galerkin_weakSolution (μ : Measure E) [IsAddHaarMeasure μ]
    (c : StationarySymmetricSystem E ι J) {K : Set E} (hK : IsCompact K)
    {T : ℝ} (hT : 0 ≤ T)
    {f : E → ι → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (fun x => f x i))
    (hcf : ∀ i, HasCompactSupport (fun x => f x i)) :
    ∃ w : GalerkinSlabL2 ι μ K T,
      ∀ (v : E → ι → ℝ), (∀ i, ContDiff ℝ ∞ (fun x => v x i)) →
        (∀ x ∉ K, v x = 0) → ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
          (∫ z, ⟪w z, c.slabTest v η z⟫_ℝ ∂galerkinSlabMeasure μ K T) =
            -(η 0*(∫ x, matrixPair (c.mass x) (v x) (f x) ∂μ)) := by
  classical
  obtain ⟨R,hR⟩ := exists_galerkin_weakLimit μ c hK hT hf hcf
  let H := GalerkinSlabL2 ι μ K T
  let X := {v : E → ι → ℝ // (∀ i, ContDiff ℝ ∞ (fun x => v x i)) ∧ (∀ x ∉ K, v x = 0)}
  let Y := {η : ℝ → ℝ // ContDiff ℝ 1 η ∧ η T = 0}
  let V (v : X) (η : Y) : H :=
    (continuous_memLp_galerkinSlab (μ := μ) (T := T)
      (c.slabTest_continuous v.2.1 η.2.1) hK).toLp (c.slabTest v.1 η.1)
  let q (v : X) (η : Y) := -(η.1 0*(∫ x, matrixPair (c.mass x) (v.1 x) (f x) ∂μ))
  have hpair (w : H) (v : X) (η : Y) :
      ⟪w,V v η⟫_ℝ = ∫ z, ⟪w z,c.slabTest v.1 η.1 z⟫_ℝ ∂galerkinSlabMeasure μ K T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(continuous_memLp_galerkinSlab (μ := μ) (T := T)
      (c.slabTest_continuous v.2.1 η.2.1) hK).coeFn_toLp] with z hz
    change ⟪w z,V v η z⟫_ℝ = _
    rw [hz]
  let riesz := toDual ℝ H
  let ball := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R
  let constraint (v : X) := ⋂ η : Y, {p : WeakDual ℝ H | p (V v η) = q v η}
  have hclosed (v : X) : IsClosed (constraint v) :=
    isClosed_iInter fun η => isClosed_eq (WeakDual.eval_continuous (V v η)) continuous_const
  have hfinite (s : Finset X) : (ball ∩ ⋂ v ∈ s, constraint v).Nonempty := by
    let z : X := ⟨0,fun _ => contDiff_const,fun _ _ => rfl⟩
    let v : ℕ → X := enumerateCountable s.finite_toSet.countable z
    obtain ⟨d,B,hB,hv⟩ := exists_trialSpaces hK (fun n => (v n).1)
      (fun n => (v n).2.1) (fun n => (v n).2.2)
    obtain ⟨w,hwR,hw⟩ := hR B hB
    refine ⟨(riesz w).toWeakDual, ?_,?_⟩
    · change riesz w ∈ Metric.closedBall _ _
      simpa only [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using hwR
    · refine mem_iInter.mpr fun a => mem_iInter.mpr fun ha => mem_iInter.mpr fun η => ?_
      obtain ⟨n,hn⟩ := subset_range_enumerate s.finite_toSet.countable z ha
      have he := hw (v n).1 (hv n) η.1 η.2.1 η.2.2
      have hvn : v n = a := hn
      change _ = q (v n) η at he
      rw [hvn] at he
      exact (hpair w a η).trans he
  have hcompact : IsCompact ball := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R
  obtain ⟨p,_,hp⟩ := hcompact.inter_iInter_nonempty constraint hclosed hfinite
  let w := riesz.symm p.toStrongDual
  have he : riesz w = p.toStrongDual := riesz.apply_symm_apply _
  refine ⟨w,fun v hvs hvK η hη hηT => ?_⟩
  let a : X := ⟨v,hvs,hvK⟩
  let b : Y := ⟨η,hη,hηT⟩
  have hab := mem_iInter.mp (mem_iInter.mp hp a) b
  change p.toStrongDual (V a b) = q a b at hab
  rw [← he] at hab
  exact (hpair w a b).symm.trans hab

end
end ExtremalKerr.GalerkinBasis
