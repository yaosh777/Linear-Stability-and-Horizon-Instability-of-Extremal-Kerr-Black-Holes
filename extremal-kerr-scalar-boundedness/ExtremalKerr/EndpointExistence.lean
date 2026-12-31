import ExtremalKerr.EndpointIntegral
import Mathlib.Topology.MetricSpace.Contracting

/-! # Existence and uniqueness of the bounded Volterra amplitude -/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set MeasureTheory
open scoped BoundedContinuousFunction

variable {s : ℝ} {b c lam : ℂ}

def operatorNorm (s : ℝ) (b c lam : ℂ) := integralCost b c lam / (2*s)

theorem operatorNorm_nonneg (hs : 0 ≤ s) (b c lam : ℂ) :
    0 ≤ operatorNorm s b c lam :=
  div_nonneg (integralCost_nonneg b c lam) (by positivity)

def solutionIntegral (b c lam : ℂ) (f : Amplitude s) (z : region s) :=
  ∫ p, integrand b c lam f z p ∂rayMeasure s

theorem integrand_integrable (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s) (z : region s) :
    Integrable (integrand b c lam f z) (rayMeasure s) :=
  ((major_integrable (one_pos.trans_le hs)).const_mul _).mono'
    (((continuous_integrand (b := b) (c := c) (lam := lam) hs f).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrand_ae_bound hs hb f z)

theorem integral_continuous (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s) :
    Continuous (solutionIntegral b c lam f) := by
  unfold solutionIntegral
  apply continuous_of_dominated
    (μ := rayMeasure s) (F := integrand b c lam f)
    (bound := fun p => (integralCost b c lam * ‖f‖) * majorKernel p)
    (fun z => (integrand_integrable hs hb f z).aestronglyMeasurable)
    (integrand_ae_bound hs hb f) ((major_integrable (one_pos.trans_le hs)).const_mul _)
  apply Filter.Eventually.of_forall
  intro p
  let embedding : region s → region s × (ℝ × ℝ) := fun z => (z,p)
  have ht : Continuous embedding := continuous_id.prodMk continuous_const
  have hh : Continuous (fun x : region s × (ℝ × ℝ) => integrand b c lam f x.1 x.2) :=
    continuous_integrand hs f
  change Continuous ((fun x : region s × (ℝ × ℝ) => integrand b c lam f x.1 x.2) ∘ embedding)
  exact hh.comp ht

theorem integral_norm (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s) (z : region s) :
    ‖solutionIntegral b c lam f z‖ ≤ operatorNorm s b c lam * ‖f‖ := by
  unfold solutionIntegral
  apply (norm_integral_le_of_norm_le ((major_integrable (one_pos.trans_le hs)).const_mul _)
    (integrand_ae_bound hs hb f z)).trans_eq
  rw [integral_const_mul,major_integral (one_pos.trans_le hs),operatorNorm]
  ring

def op (hs : 1 ≤ s) (hb : -1 ≤ b.im) (c lam : ℂ) (f : Amplitude s) : Amplitude s :=
  BoundedContinuousFunction.mkOfBound ⟨solutionIntegral b c lam f, integral_continuous hs hb f⟩
    (2 * (operatorNorm s b c lam * ‖f‖))
    (BoundedContinuousFunction.dist_le_two_norm' (integral_norm hs hb f))

theorem op_apply (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s) (z : region s) :
    op hs hb c lam f z = solutionIntegral b c lam f z := rfl

theorem op_norm (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s) :
    ‖op hs hb c lam f‖ ≤ operatorNorm s b c lam * ‖f‖ :=
  (BoundedContinuousFunction.norm_le
    (mul_nonneg (operatorNorm_nonneg (by linarith) b c lam) (norm_nonneg f))).2
    (integral_norm hs hb f)

theorem op_sub (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f g : Amplitude s) :
    op hs hb c lam (f-g) = op hs hb c lam f - op hs hb c lam g := by
  ext1 z
  change solutionIntegral b c lam (f-g) z =
    solutionIntegral b c lam f z - solutionIntegral b c lam g z
  unfold solutionIntegral
  rw [← integral_sub (integrand_integrable hs hb f z) (integrand_integrable hs hb g z)]
  congr 1
  funext p
  change _ * (f (outer z p) - g (outer z p)) = _
  unfold integrand
  rw [mul_sub]

def iterate (hs : 1 ≤ s) (hb : -1 ≤ b.im) (c lam : ℂ) (f : Amplitude s) : Amplitude s :=
  BoundedContinuousFunction.const _ (1:ℂ) - op hs hb c lam f

theorem iterate_contraction (hs : 1 ≤ s) (hb : -1 ≤ b.im) (hc : integralCost b c lam ≤ s) :
    ContractingWith (1/2 : NNReal) (iterate hs hb c lam) := by
  have hn : operatorNorm s b c lam ≤ 1/2 := by
    rw [operatorNorm,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro f g
  rw [dist_eq_norm,dist_eq_norm,iterate,iterate,sub_sub_sub_cancel_left,
    ← op_sub]
  rw [norm_sub_rev f g]
  simpa using (op_norm hs hb (c := c) (lam := lam) (g-f)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

def radius (b c lam : ℂ) := max 1 (integralCost b c lam)

/-- For a single straight integration direction, the normalized
outgoing amplitude is the unique bounded continuous fixed point. -/
theorem volterra_exists (hb : -1 ≤ b.im) :
    ∃! f : Amplitude (radius b c lam),
      ∀ z, f z = 1 - solutionIntegral b c lam f z := by
  let s := radius b c lam
  have hs : 1 ≤ s := le_max_left _ _
  have hc : integralCost b c lam ≤ s := le_max_right _ _
  have hh := iterate_contraction hs hb hc
  let f := hh.fixedPoint (iterate hs hb c lam)
  have hf := hh.fixedPoint_isFixedPt
  refine ⟨f,fun z => (congrArg (fun g : Amplitude s => g z) hf.eq).symm,?_⟩
  intro g hg
  apply hh.fixedPoint_unique
  ext1 z
  exact (hg z).symm

theorem amplitude_norm (hs : 1 ≤ s) (hb : -1 ≤ b.im) (hc : integralCost b c lam ≤ s)
    {f : Amplitude s} (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z) :
    ‖f‖ ≤ 2 := by
  have he : f = iterate hs hb c lam f := by
    ext1 z
    exact hf z
  have hh : operatorNorm s b c lam ≤ 1/2 := by
    rw [operatorNorm,div_le_iff₀ (by positivity)]
    linarith
  have hconst : ‖BoundedContinuousFunction.const (region s) (1:ℂ)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).2 fun _ => by simp
  have hg : ‖f‖ ≤ 1 + (1/2)*‖f‖ := calc
    ‖f‖ = ‖iterate hs hb c lam f‖ := congrArg norm he
    _ ≤ ‖BoundedContinuousFunction.const (region s) (1:ℂ)‖ + ‖op hs hb c lam f‖ :=
      norm_sub_le _ _
    _ ≤ _ := add_le_add hconst ((op_norm hs hb f).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  linarith

end
end ExtremalKerr.Radial.Endpoint
