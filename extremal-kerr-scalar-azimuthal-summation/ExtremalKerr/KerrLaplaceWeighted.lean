import ExtremalKerr.KerrLaplacePolar
import ExtremalKerr.KerrRadialConjugation
import ExtremalKerr.AngularPolarIsometry
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Order.ProjIcc

/-! The high-line Cauchy transform in the angular coefficient space and its radial norm. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set MeasureTheory Filter Radial.Entire
open scoped Topology ENNReal
attribute [local instance] positivePeriod

theorem kerrPolarAreaFinite : IsFiniteMeasure polarArea := by
  let : IsFiniteMeasure (Measure.map Real.cos polarArea) := by
    rw [cos_measurePreserving.map_eq]
    unfold cosineMeasure
    infer_instance
  exact Measure.isFiniteMeasure_of_map (μ := polarArea) Real.continuous_cos.measurable.aemeasurable

attribute [local instance] kerrPolarAreaFinite

def clampPolar : C(ℝ, PolarInterval) :=
  ⟨projIcc 0 Real.pi Real.pi_pos.le,continuous_projIcc⟩

/-- View a continuous polar profile in the physical angular \(L^2\) space. -/
def continuousPolarToLp : C(PolarInterval,ℂ) →L[ℂ] PolarHilbert :=
  (BoundedContinuousFunction.toLp 2 polarArea ℂ).comp
    ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ clampPolar).comp
      ((ContinuousMap.linearIsometryBoundedOfCompact PolarInterval ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap))

theorem continuousPolarToLp_ae (f : C(PolarInterval,ℂ)) :
    continuousPolarToLp f =ᵐ[polarArea] fun θ => f (clampPolar θ) :=
  BoundedContinuousFunction.coeFn_toLp 2 polarArea ℂ _

def laplaceAngularCoefficients {F : Field} (hF : Joint F) (χ : ℝ → ℂ)
    (ζ : ℂ) (m : ℤ) (r : ℝ) : AngularCoefficients :=
  polarFourier m (continuousPolarToLp (laplacePolar hF χ ζ m r))

def kerrLaplaceState {F : Field} (M : ℝ) (hF : Joint F) (χ : ℝ → ℂ)
    (ζ : ℂ) (m : ℤ) (y : ℝ) : AngularCoefficients :=
  kerrRadialFactor M (m:ℝ) ζ y • laplaceAngularCoefficients hF χ ζ m (M+Real.exp y)

/-- The angular Hilbert profile agrees with the actual switched azimuthal
coefficient on the imaginary axis. -/
theorem laplaceAngularCoefficients_imag_ae {F : Field} (hF : Joint F) (χ : ℝ → ℂ)
    (s : ℝ) (m : ℤ) (r : ℝ)
    (hi : Integrable (laplacePolarIntegrand hF χ ((s:ℂ)*I) m r))
    (hR : ∀ θ ∈ Icc (0:ℝ) Real.pi, Integrable (switchedRing s χ F r θ)) :
    (polarFourier m).symm (laplaceAngularCoefficients hF χ ((s:ℂ)*I) m r) =ᵐ[polarArea]
      fun θ => coeff (directRing s χ F r θ) m := by
  rw [laplaceAngularCoefficients,LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [continuousPolarToLp_ae (laplacePolar hF χ ((s:ℂ)*I) m r),
    polarArea_ae_polarInterval] with θ he hθ
  have ht := Ioo_subset_Icc_self hθ
  rw [he]
  change laplacePolar hF χ ((s:ℂ)*I) m r (projIcc 0 Real.pi Real.pi_pos.le θ) = _
  rw [projIcc_of_mem _ ht]
  exact laplacePolar_imag_apply hF χ s m r ⟨θ,ht⟩ hi (hR θ ht)

private theorem exp_radial_slice_integrable {M : ℝ} (hM : 0 < M) {B : ℝ} (hB : 0 ≤ B)
    {f : ℝ → AngularCoefficients} (hf : ContinuousOn f (Ioi M))
    (hb : ∀ r, M < r → ‖f r‖ ≤ B*Real.exp (-r)) :
    IntegrableOn (fun x => (M+x)^2*‖f (M+x)‖^2) (Ioi 0) := by
  let g := fun x : ℝ => (M+x)^2*‖f (M+x)‖^2
  have hg : ContinuousOn g (Ioi 0) := by
    have hc := hf.comp (continuous_const.add continuous_id).continuousOn
      (fun x hx => show M < M+x from lt_add_of_pos_right _ hx)
    exact ((continuous_const.add continuous_id).pow 2).continuousOn.mul (hc.norm.pow 2)
  let C := 2*(M+1)*B
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (C^2)).mono'
    (hg.aestronglyMeasurable measurableSet_Ioi)
  refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
  have hx' : 0 < x := hx
  have hF := hb (M+x) (lt_add_of_pos_right M hx')
  have hlin : M+x ≤ 2*(M+1)*Real.exp (x/2) := by
    have h1 := Real.add_one_le_exp (x/2)
    have hE := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(M+1) by positivity)
    linarith [mul_nonneg hM.le hx'.le]
  have hmul : (M+x)*‖f (M+x)‖ ≤ C*Real.exp (-x/2) := calc
    _ ≤ (2*(M+1)*Real.exp (x/2))*(B*Real.exp (-(M+x))) :=
      mul_le_mul hlin hF (norm_nonneg _) (by positivity)
    _ = C*Real.exp (-M-x/2) := by
      unfold C
      rw [show -M-x/2 = x/2 + -(M+x) by ring,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  change ‖g x‖ ≤ C^2*Real.exp (-x)
  rw [Real.norm_of_nonneg (by unfold g; positivity)]
  have hh := pow_le_pow_left₀ (show 0 ≤ (M+x)*‖f (M+x)‖ by positivity) hmul 2
  rw [mul_pow,mul_pow,pow_two (Real.exp _),← Real.exp_add,
    show -x/2 + -x/2 = -x by ring] at hh
  exact hh

/-- The actual high-line transform of a solution with the finite-propagation
slice estimate satisfies precisely the weighted condition of contour matching. -/
theorem laplaceAngular_weighted {M R v γ b : ℝ} (hM : 0 < M) {F : Field} {E : ℝ → ℝ}
    {χ : ℝ → ℂ} (h : SliceEstimate M R v F E) (he : EnergyInequality E γ)
    (hF : Joint F) (hc : Switch χ b) :
    ∀ ζ : ℂ, γ+v+1 ≤ ζ.im → ∀ m : ℤ,
      (∀ r, M < r → Integrable (laplacePolarIntegrand hF χ ζ m r)) ∧
      Continuous (kerrLaplaceState M hF χ ζ m) ∧
      Integrable (fun y => ‖(kerrAxisWeight M ζ.im y:ℂ) • kerrLaplaceState M hF χ ζ m y‖^2) := by
  obtain ⟨B,hB,hEst⟩ := h.laplacePolar_estimate he hF hc
  intro ζ hζ m
  obtain ⟨hp,hb⟩ := hEst ζ hζ m
  let f := laplaceAngularCoefficients hF χ ζ m
  have hf : ContinuousOn f (Ioi M) :=
    (polarFourier m).continuous.comp_continuousOn (continuousPolarToLp.continuous.comp_continuousOn hp)
  have hfbound (r : ℝ) (hr : M < r) : ‖f r‖ ≤ (‖continuousPolarToLp‖*B)*Real.exp (-r) := by
    change ‖polarFourier m (continuousPolarToLp (laplacePolar hF χ ζ m r))‖ ≤ _
    rw [(polarFourier m).norm_map, mul_assoc]
    exact (continuousPolarToLp.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb r hr).2 (norm_nonneg _))
  have hL := exp_radial_slice_integrable hM (mul_nonneg (norm_nonneg _) hB) hf hfbound
  have hMap : Continuous (fun y : ℝ => f (M+Real.exp y)) := by
    apply continuousOn_univ.mp (hf.comp (continuous_const.add Real.continuous_exp).continuousOn ?_)
    exact fun y _ => show M < M+Real.exp y from lt_add_of_pos_right _ (Real.exp_pos _)
  have hFactor : Continuous (kerrRadialFactor M (m:ℝ) ζ) :=
    continuous_iff_continuousAt.mpr fun y => (kerrRadialFactor_deriv M (m:ℝ) ζ y).continuousAt
  refine ⟨fun r hr => (hb r hr).1,hFactor.smul hMap,?_⟩
  have heq (y : ℝ) :
      ‖(kerrAxisWeight M ζ.im y:ℂ) • kerrLaplaceState M hF χ ζ m y‖^2 =
        Real.exp y * ((M+Real.exp y)^2*‖f (M+Real.exp y)‖^2) := by
    rw [kerrLaplaceState,smul_smul,norm_smul,kerrRadialFactor_weighted_norm hM,
      mul_pow,mul_pow,pow_two (Real.exp _),← Real.exp_add,show y/2+y/2 = y by ring]
    dsimp only [f]
    ring
  simp_rw [heq]
  simpa only [smul_eq_mul] using (MeasureTheory.integrable_comp_exp
    (fun x : ℝ => (M+x)^2*‖f (M+x)‖^2)).mpr hL

end
end ExtremalKerr.AngularSpectral
