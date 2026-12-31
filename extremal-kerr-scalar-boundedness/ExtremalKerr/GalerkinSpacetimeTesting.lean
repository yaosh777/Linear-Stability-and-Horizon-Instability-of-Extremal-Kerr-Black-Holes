import ExtremalKerr.GalerkinSlabEnergy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Time testing of the Galerkin equation on a finite spacetime slab,
including the boundary term at the initial slice. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory MeasureTheory.Measure Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace StationarySymmetricSystem

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype J]

/-- The spacetime test vector after integrating both the time and
spatial derivatives against a separated smooth test. -/
def slabTest (c : StationarySymmetricSystem E ι J) (v : E → ι → ℝ) (η : ℝ → ℝ)
    (z : ℝ × E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j => deriv η z.1*(∑ i, v z.2 i*c.mass z.2 i j) +
    η z.1*c.spatialAdjoint v z.2 j)

theorem spatialAdjoint_continuous (c : StationarySymmetricSystem E ι J)
    {v : E → ι → ℝ} (hv : ∀ i, ContDiff ℝ ∞ (fun x => v x i)) (j : ι) :
    Continuous (fun x => c.spatialAdjoint v x j) := by
  unfold spatialAdjoint
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ => (hv i).continuous.mul (c.lower_smooth i j).continuous
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
      directional_continuous ((hv i).mul (c.flux_smooth a i j)) (c.direction a)

theorem slabTest_continuous (c : StationarySymmetricSystem E ι J) {v : E → ι → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (fun x => v x i)) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) :
    Continuous (c.slabTest v η) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  exact ((hη.continuous_deriv_one.comp continuous_fst).mul
    (continuous_finsetSum _ fun i _ =>
      ((hv i).continuous.mul (c.mass_smooth i j).continuous).comp continuous_snd)).add
      ((hη.continuous.comp continuous_fst).mul ((c.spatialAdjoint_continuous hv j).comp continuous_snd))

theorem slabTest_inner (c : StationarySymmetricSystem E ι J) (v : E → ι → ℝ) (η : ℝ → ℝ)
    (t : ℝ) (x : E) (w : EuclideanSpace ℝ ι) :
    ⟪w, c.slabTest v η (t,x)⟫_ℝ =
      deriv η t*matrixPair (c.mass x) (v x) w.ofLp +
        η t*(∑ j, c.spatialAdjoint v x j*w j) := by
  simp only [PiLp.inner_apply,slabTest,Real.inner_apply,matrixPair,mul_add,Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end StationarySymmetricSystem

namespace GalerkinBasis

open StationarySymmetricSystem
variable {E ι J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype J] [Fintype κ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [IsAddHaarMeasure μ]

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_synth_curve (B : GalerkinBasis E ι κ) {u : ℝ → κ → ℝ} (hu : Continuous u) (i : ι) :
    Continuous (fun z : ℝ × E => B.synth (u z.1) z.2 i) := by
  simp only [synth_apply]
  exact continuous_finsetSum _ fun k _ =>
    (((continuous_apply k).comp hu).comp continuous_fst).mul ((B.smooth k i).continuous.comp continuous_snd)

/-- The tested equation integrated in time, as a single Hilbert pairing
on the spacetime slab. -/
theorem GalerkinEvolution.slab_identity {c : StationarySymmetricSystem E ι J}
    {B : GalerkinBasis E ι κ} {u : ℝ → κ → ℝ} (h : GalerkinEvolution μ c B u)
    {K : Set E} (hK : IsCompact K) (hB : ∀ k x, x ∉ K → B.basis k x = 0)
    (b : κ → ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) {T : ℝ} (hT : 0 ≤ T) (hηT : η T = 0) :
    (∫ z, ⟪WithLp.toLp 2 (B.synth (u z.1) z.2), c.slabTest (B.synth b) η z⟫_ℝ
      ∂galerkinSlabMeasure μ K T) =
      -(η 0*(∫ x, matrixPair (c.mass x) (B.synth b x) (B.synth (u 0) x) ∂μ)) := by
  let v := B.synth b
  let W (z : ℝ × E) : EuclideanSpace ℝ ι := WithLp.toLp 2 (B.synth (u z.1) z.2)
  let L (z : ℝ × E) := matrixPair (c.mass z.2) (v z.2) (W z).ofLp
  let R (z : ℝ × E) := ∑ j, c.spatialAdjoint v z.2 j*(W z) j
  let l (t : ℝ) := ∫ x, L (t,x) ∂μ
  let r (t : ℝ) := ∫ x, R (t,x) ∂μ
  have hv := B.smooth_synth b
  have hW : Continuous W := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi (B.continuous_synth_curve h.1.continuous))
  have hL : Continuous L := matrixPair_continuous
    (fun i j => (c.mass_smooth i j).continuous.comp continuous_snd)
    (fun i => (hv i).continuous.comp continuous_snd)
    (B.continuous_synth_curve h.1.continuous)
  have hR : Continuous R := continuous_finsetSum _ fun j _ =>
    ((c.spatialAdjoint_continuous hv j).comp continuous_snd).mul
      (B.continuous_synth_curve h.1.continuous j)
  have hZero (t : ℝ) (x : E) (hx : x ∉ K) : (W (t,x)).ofLp = 0 :=
    B.synth_vanishes hB (u t) x hx
  have hLr (t : ℝ) : (∫ x in K, L (t,x) ∂μ) = l t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    unfold L
    rw [hZero t x hx]
    simp [matrixPair]
  have hRr (t : ℝ) : (∫ x in K, R (t,x) ∂μ) = r t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    unfold R
    simp only [show ∀ j : ι, (W (t,x)) j = 0 from congrFun (hZero t x hx),mul_zero,Finset.sum_const_zero]
  have hr : Continuous r := by
    rw [show r = (fun t => ∫ x in K, R (t,x) ∂μ) from funext fun t => (hRr t).symm]
    exact continuous_parametric_integral_of_continuous hR hK
  have hl (t : ℝ) : HasDerivAt l (r t) t := GalerkinEvolution.hasDerivAt_massPair μ h b t
  have hInt := intervalIntegral.integral_deriv_mul_eq_sub
    (fun t _ => (hη.differentiable (by simp) t).hasDerivAt) (fun t _ => hl t)
    (hη.continuous_deriv_one.intervalIntegrable 0 T) (hr.intervalIntegrable 0 T)
  rw [hηT,zero_mul,zero_sub] at hInt
  let F (z : ℝ × E) := ⟪W z, c.slabTest v η z⟫_ℝ
  have hF : Continuous F := hW.inner (c.slabTest_continuous hv hη)
  change (∫ z in Ioc 0 T ×ˢ K, F z ∂volume.prod μ) = _
  rw [setIntegral_prod _ (continuous_integrable_galerkinSlab hF hK)]
  have hsep (t : ℝ) :
      (∫ x in K, F (t,x) ∂μ) = deriv η t*l t+η t*r t := by
    have hLi : Integrable (fun x => L (t,x)) (μ.restrict K) :=
      (hL.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
    have hRi : Integrable (fun x => R (t,x)) (μ.restrict K) :=
      (hR.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
    have he (x : E) : F (t,x) = deriv η t*L (t,x)+η t*R (t,x) :=
      c.slabTest_inner v η t x (W (t,x))
    simp_rw [he]
    rw [integral_add (hLi.const_mul _) (hRi.const_mul _),integral_const_mul,integral_const_mul,hLr,hRr]
  simp_rw [hsep]
  rw [← intervalIntegral.integral_of_le hT]
  exact hInt

end GalerkinBasis
end
end ExtremalKerr
