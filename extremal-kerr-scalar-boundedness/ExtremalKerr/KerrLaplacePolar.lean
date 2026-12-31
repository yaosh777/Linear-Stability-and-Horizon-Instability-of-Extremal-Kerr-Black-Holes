import ExtremalKerr.EndControl
import Mathlib.Topology.CompactOpen

/-! The switched Cauchy transform in the space of continuous polar profiles. -/

namespace ExtremalKerr
noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology
attribute [local instance] positivePeriod

abbrev PolarInterval := Set.Icc (0:ℝ) Real.pi

instance polarIntervalCompact : CompactSpace PolarInterval := isCompact_iff_compactSpace.mp isCompact_Icc

instance polarIntervalNonempty : Nonempty PolarInterval :=
  ⟨⟨0,le_rfl,Real.pi_pos.le⟩⟩

def azimuthPolar {F : Field} (hF : Joint F) (m : ℤ) : C(ℝ × ℝ, C(PolarInterval, ℂ)) :=
  ContinuousMap.curry ⟨fun p : (ℝ × ℝ) × PolarInterval => coeff (F p.1.1 p.1.2 p.2) m,
    (coeff_lipschitz m).continuous.comp
      (hF.comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × PolarInterval => (p.1.1,p.1.2,(p.2:ℝ)))))⟩

@[simp] theorem azimuthPolar_apply {F : Field} (hF : Joint F) (m : ℤ) (t r : ℝ) (θ : PolarInterval) :
    azimuthPolar hF m (t,r) θ = coeff (F t r θ) m := rfl

theorem azimuthPolar_norm_le {F : Field} (hF : Joint F) (m : ℤ) {t r C : ℝ}
    (h : ∀ θ ∈ Icc (0:ℝ) Real.pi, ‖F t r θ‖ ≤ C) :
    ‖azimuthPolar hF m (t,r)‖ ≤ C := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro θ
  rw [azimuthPolar_apply]
  exact (coeff_le _ m).trans (h θ θ.property)

def laplacePolarIntegrand {F : Field} (hF : Joint F) (χ : ℝ → ℂ) (ζ : ℂ)
    (m : ℤ) (r t : ℝ) : C(PolarInterval, ℂ) :=
  Complex.exp (I*ζ*(t:ℂ)) • χ t • azimuthPolar hF m (t,r)

def laplacePolar {F : Field} (hF : Joint F) (χ : ℝ → ℂ) (ζ : ℂ) (m : ℤ) (r : ℝ) :
    C(PolarInterval, ℂ) :=
  ∫ t, laplacePolarIntegrand hF χ ζ m r t

theorem laplacePolarIntegrand_continuous {F : Field} (hF : Joint F) {χ : ℝ → ℂ} (hχ : Continuous χ)
    (ζ : ℂ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ => laplacePolarIntegrand hF χ ζ m p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ => azimuthPolar hF m (p.2,p.1)) :=
    (azimuthPolar hF m).continuous.comp (continuous_snd.prodMk continuous_fst)
  unfold laplacePolarIntegrand
  fun_prop

theorem norm_laplace_phase (ζ : ℂ) (t : ℝ) :
    ‖Complex.exp (I*ζ*(t:ℂ))‖ = Real.exp (-ζ.im*t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re,mul_im]

/-- Finite propagation and the slice estimate give a common tail majorant for
all azimuthal modes in the continuous polar norm. -/
theorem SliceEstimate.laplacePolar_dominated
    {M R v γ b : ℝ} {F : Field} {E : ℝ → ℝ} {χ : ℝ → ℂ}
    (h : SliceEstimate M R v F E) (he : EnergyInequality E γ)
    (hF : Joint F) (hc : Switch χ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ζ : ℂ, γ+v+1 ≤ ζ.im → ∀ (m : ℤ) (r : ℝ), M < r → ∀ t : ℝ,
        ‖laplacePolarIntegrand hF χ ζ m r t‖ ≤ radialWeight B r t := by
  obtain ⟨B,hB,hf⟩ := h.weighted he
  refine ⟨B,hB,?_⟩
  intro ζ hζ m r hr t
  by_cases ht : 0 < t
  · rw [laplacePolarIntegrand,norm_smul,norm_smul,norm_laplace_phase,
      radialWeight,indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
    have hP := azimuthPolar_norm_le hF m (hf t ht.le r hr)
    apply (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) (hc.size t)).trans hP) (Real.exp_pos _).le).trans
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  · rw [laplacePolarIntegrand,hc.before _ (not_lt.mp ht),zero_smul,smul_zero,norm_zero,
      radialWeight,indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),mul_zero]

/-- At every frequency above the growth rate the transform is continuous in
exterior radius and decays exponentially with a constant independent of \(m\). -/
theorem SliceEstimate.laplacePolar_estimate
    {M R v γ b : ℝ} {F : Field} {E : ℝ → ℝ} {χ : ℝ → ℂ}
    (h : SliceEstimate M R v F E) (he : EnergyInequality E γ)
    (hF : Joint F) (hc : Switch χ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ : ℂ, γ+v+1 ≤ ζ.im → ∀ m : ℤ,
      ContinuousOn (laplacePolar hF χ ζ m) (Ioi M) ∧ ∀ r, M < r →
        Integrable (laplacePolarIntegrand hF χ ζ m r) ∧
          ‖laplacePolar hF χ ζ m r‖ ≤ B*Real.exp (-r) := by
  obtain ⟨B,hB,hdom⟩ := h.laplacePolar_dominated he hF hc
  refine ⟨B,hB,?_⟩
  intro ζ hζ m
  have hp := laplacePolarIntegrand_continuous hF hc.cont ζ m
  have hi (r : ℝ) (hr : M < r) : Integrable (laplacePolarIntegrand hF χ ζ m r) :=
    (radialWeight_int B r).mono'
      (hp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall (hdom ζ hζ m r hr))
  constructor
  · apply continuousOn_of_dominated (bound := radialWeight B M)
    · intro r hr
      exact (hi r hr).aestronglyMeasurable
    · intro r hr
      refine Eventually.of_forall fun t => (hdom ζ hζ m r hr t).trans ?_
      unfold radialWeight
      by_cases ht : 0 < t
      · simp only [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
        gcongr
        exact hr.le
      · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),mul_zero,mul_zero]
    · exact radialWeight_int B M
    · exact Eventually.of_forall fun t =>
        (hp.comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro r hr
    exact ⟨hi r hr,(norm_integral_le_of_norm_le (radialWeight_int B r)
      (Eventually.of_forall (hdom ζ hζ m r hr))).trans_eq (radialWeight_total B r)⟩

/-- On the positive imaginary axis the polar representative agrees pointwise
with the direct transformed azimuthal coefficient used in the stationary equation. -/
theorem laplacePolar_imag_apply
    {F : Field} (hF : Joint F) (χ : ℝ → ℂ) (s : ℝ) (m : ℤ) (r : ℝ) (θ : PolarInterval)
    (hi : Integrable (laplacePolarIntegrand hF χ ((s:ℂ)*I) m r))
    (hR : Integrable (switchedRing s χ F r θ)) :
    laplacePolar hF χ ((s:ℂ)*I) m r θ = coeff (directRing s χ F r θ) m := by
  rw [laplacePolar,ContinuousMap.integral_apply hi,directRing_coeff hR]
  unfold moment
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [laplacePolarIntegrand,ContinuousMap.smul_apply,ContinuousMap.smul_apply,azimuthPolar_apply,
    smul_eq_mul,smul_eq_mul,damp,switchedMode]
  rw [show I*((s:ℂ)*I)*(t:ℂ) = ((-s*t : ℝ):ℂ) by
    push_cast
    rw [mul_left_comm I (s:ℂ),I_mul_I]
    ring,← ofReal_exp]

end
end ExtremalKerr
