import ExtremalKerr.SymmetricGalerkin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A uniform Galerkin bound in the Hilbert space of a finite
spacetime cylinder. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace StationarySymmetricSystem

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype J]

omit [Fintype J] in
/-- Compact-set coercivity with respect to the Euclidean norm of the
state vector. -/
theorem euclidean_sq_le_mass_on_compact (c : StationarySymmetricSystem E ι J)
    {K : Set E} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ∀ v : EuclideanSpace ℝ ι,
      ‖v‖^2 ≤ D*matrixPair (c.mass x) v.ofLp v.ofLp := by
  let Q (z : E × EuclideanSpace ℝ ι) := matrixPair (c.mass z.1) z.2.ofLp z.2.ofLp
  let S := K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ ι) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hQ : Continuous Q := matrixPair_continuous
    (fun i j => (c.mass_smooth i j).continuous.comp continuous_fst)
    (fun i => (PiLp.continuous_apply 2 _ i).comp continuous_snd)
    (fun i => (PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hpos (z : E × EuclideanSpace ℝ ι) (hz : z ∈ S) : 0 < Q z := by
    have hn : ‖z.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
    exact c.mass_pos z.1 _ (by
      intro hz₀
      have he : z.2 = 0 := WithLp.ofLp_injective _ hz₀
      rw [he,norm_zero] at hn
      norm_num at hn)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
    (hQ.continuousOn.inv₀ fun z hz => (hpos z hz).ne')
  let D := max B 0
  refine ⟨D,le_max_right _ _,?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    simp [matrixPair]
  · let a := ‖v‖
    let w := a⁻¹ • v
    have ha : 0 < a := norm_pos_iff.mpr hv
    have hw : (x,w) ∈ S := by
      refine ⟨hx,?_⟩
      simp only [Metric.mem_sphere,dist_zero_right,w,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ha.le)]
      exact inv_mul_cancel₀ ha.ne'
    have hvw : a•w = v := by
      dsimp only [w]
      rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    have hb := hB (x,w) hw
    change ‖(Q (x,w))⁻¹‖ ≤ B at hb
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos _ hw)),← one_div] at hb
    have hb' := (div_le_iff₀ (hpos _ hw)).mp (hb.trans (le_max_left B 0))
    have he : matrixPair (c.mass x) v.ofLp v.ofLp = a*a*Q (x,w) := by
      rw [← hvw]
      exact matrixPair_smul _ w.ofLp w.ofLp a a
    rw [he,pow_two,mul_left_comm D]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb' (mul_self_nonneg a)

end StationarySymmetricSystem

/-- Spacetime measure on a cylinder with spatial region `K`. -/
def galerkinSlabMeasure {E : Type*} [MeasurableSpace E] (μ : Measure E) (K : Set E) (T : ℝ) :
    Measure (ℝ × E) :=
  (volume.prod μ).restrict (Ioc 0 T ×ˢ K)

abbrev GalerkinSlabL2 {E : Type*} [MeasurableSpace E] (ι : Type*) [Fintype ι]
    (μ : Measure E) (K : Set E) (T : ℝ) :=
  Lp (EuclideanSpace ℝ ι) 2 (galerkinSlabMeasure μ K T)

section Slab

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [IsAddHaarMeasure μ] {K : Set E} {T : ℝ}

theorem continuous_integrable_galerkinSlab {V : Type*} [NormedAddCommGroup V]
    {f : ℝ × E → V} (hf : Continuous f) (hK : IsCompact K) :
    Integrable f (galerkinSlabMeasure μ K T) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)

theorem continuous_memLp_galerkinSlab {f : ℝ × E → EuclideanSpace ℝ ι}
    (hf : Continuous f) (hK : IsCompact K) :
    MemLp f 2 (galerkinSlabMeasure μ K T) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (continuous_integrable_galerkinSlab (hf.norm.pow 2) hK)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [IsAddHaarMeasure μ] in
theorem galerkinSlab_toLp_norm_sq {f : ℝ × E → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 (galerkinSlabMeasure μ K T)) :
    ‖hf.toLp f‖^2 = ∫ z, ‖f z‖^2 ∂galerkinSlabMeasure μ K T := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz,real_inner_self_eq_norm_sq]

end Slab

/-- Uniform slice mass bounds on a finite time interval give a spacetime
`L²` bound for fields supported in the same spatial compact set. -/
theorem galerkinSlab_norm_sq_le {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype J] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] (c : StationarySymmetricSystem E ι J)
    {K : Set E} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {T A : ℝ}, 0 ≤ T →
      ∀ {f : ℝ × E → EuclideanSpace ℝ ι} (hf : Continuous f),
        (∀ t x, x ∉ K → f (t,x) = 0) →
        (∀ t ∈ Icc 0 T, (∫ x, c.massDensity (fun y => (f (t,y)).ofLp) x ∂μ) ≤ A) →
        ‖(continuous_memLp_galerkinSlab (μ := μ) (T := T) hf hK).toLp f‖^2 ≤ D*T*A := by
  obtain ⟨D,hD,hco⟩ := c.euclidean_sq_le_mass_on_compact hK
  refine ⟨D,hD,?_⟩
  intro T A hT f hf hs hbound
  rw [galerkinSlab_toLp_norm_sq]
  let q (z : ℝ × E) := StationarySymmetricSystem.matrixPair (c.mass z.2) (f z).ofLp (f z).ofLp
  have hq : Continuous q := StationarySymmetricSystem.matrixPair_continuous
    (fun i j => (c.mass_smooth i j).continuous.comp continuous_snd)
    (fun i => (PiLp.continuous_apply 2 _ i).comp hf)
    (fun i => (PiLp.continuous_apply 2 _ i).comp hf)
  have hi : Integrable q (galerkinSlabMeasure μ K T) :=
    continuous_integrable_galerkinSlab hq hK
  have hInt : (∫ z, ‖f z‖^2 ∂galerkinSlabMeasure μ K T) ≤
        ∫ z, D*q z ∂galerkinSlabMeasure μ K T := by
    apply integral_mono_ae (continuous_integrable_galerkinSlab (hf.norm.pow _) hK) (hi.const_mul _)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hK.isClosed.measurableSet)] with z hz
    exact hco z.2 hz.2 (f z)
  have htmp (t : ℝ) :
      (∫ x in K, q (t,x) ∂μ) = ∫ x, c.massDensity (fun y => (f (t,y)).ofLp) x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [q,hs t x hx,StationarySymmetricSystem.matrixPair]
  have hqInt : (∫ z, q z ∂galerkinSlabMeasure μ K T) ≤ T*A := by
    change (∫ z in Ioc 0 T ×ˢ K, q z ∂volume.prod μ) ≤ _
    rw [setIntegral_prod _ hi]
    simp_rw [htmp]
    have hi' : Integrable (fun t => ∫ x in K, q (t,x) ∂μ) (volume.restrict (Ioc 0 T)) := by
      have hprod : Integrable q ((volume.restrict (Ioc 0 T)).prod (μ.restrict K)) := by
        rw [Measure.prod_restrict]
        exact hi
      exact hprod.integral_prod_left
    have hm := integral_mono_ae (by simpa only [htmp] using hi')
      (integrable_const A : Integrable (fun _ : ℝ => A) (volume.restrict (Ioc 0 T)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hbound t (Ioc_subset_Icc_self ht))
    refine hm.trans_eq ?_
    rw [← intervalIntegral.integral_of_le hT,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [integral_const_mul] at hInt
  exact hInt.trans ((mul_le_mul_of_nonneg_left hqInt hD).trans_eq (mul_assoc D T A).symm)

end
end ExtremalKerr
