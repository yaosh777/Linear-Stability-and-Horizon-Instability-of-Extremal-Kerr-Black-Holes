import ExtremalKerr.KerrPolarExterior
import ExtremalKerr.KerrPolarObservation
import ExtremalKerr.LocalizedPairing

/-! Polar test functions recover the supremum of a continuous angular profile. -/

namespace ExtremalKerr
noncomputable section
open Complex MeasureTheory Set Filter Metric AngularSpectral Radial.Entire
open scoped Topology InnerProductSpace Real ComplexConjugate
attribute [local instance] kerrPolarAreaFinite

/-- Reconstructing a regular angular series and then taking its Hilbert
coefficients returns the original angular state. -/
theorem polarCoefficients_sphericalPolarSeries (m : ℤ) {u : AngularCoefficients}
    (hu : SphericalDomain m u) :
    polarCoefficients m (sphericalPolarSeries m u) = u := by
  have h := polarGraphObservation_hasSum m u hu
  have hLp := continuousPolarToLp.hasSum h
  simp only [map_smul,continuousPolarToLp_mode] at hLp
  have hBasis := (sphericalPolarBasis m).hasSum_repr ((polarFourier m).symm u)
  change HasSum (fun j => (polarFourier m ((polarFourier m).symm u)) j •
    sphericalPolarBasis m j) _ at hBasis
  rw [LinearIsometryEquiv.apply_symm_apply] at hBasis
  rw [sphericalPolarSeries,h.tsum_eq]
  change polarFourier m (continuousPolarToLp (polarGraphObservation m
    (u+sphericalOperator m u hu))) = u
  rw [hLp.unique hBasis,LinearIsometryEquiv.apply_symm_apply]

theorem polarCoefficients_inner (m : ℤ) (b f : C(PolarInterval,ℂ)) :
    ⟪polarCoefficients m b,polarCoefficients m f⟫_ℂ =
      ∫ θ, conj (b (clampPolar θ))*f (clampPolar θ) ∂polarArea := by
  change ⟪polarFourier m (continuousPolarToLp b),
    polarFourier m (continuousPolarToLp f)⟫_ℂ = _
  rw [LinearIsometryEquiv.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousPolarToLp_ae b,continuousPolarToLp_ae f] with θ hb hf
  rw [hb,hf]
  change f (clampPolar θ)*conj (b (clampPolar θ)) = _
  exact mul_comm _ _

theorem norm_polarCoefficients_inner_le (m : ℤ) (b f : C(PolarInterval,ℂ)) :
    ‖⟪polarCoefficients m b,polarCoefficients m f⟫_ℂ‖ ≤
      (∫ θ, ‖b (clampPolar θ)‖ ∂polarArea)*‖f‖ := by
  rw [polarCoefficients_inner,← integral_mul_const]
  have hI : Integrable (fun θ => ‖b (clampPolar θ)‖) polarArea := by
    have hc := (b.continuous.comp clampPolar.continuous).norm
    apply (integrable_const ‖b‖).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun θ => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact b.norm_coe_le_norm (clampPolar θ)
  apply norm_integral_le_of_norm_le (hI.mul_const ‖f‖)
  refine Eventually.of_forall fun θ => ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (clampPolar θ)) (norm_nonneg _)

/-- On the real axis the radial conjugation contributes precisely the
factor needed to bound a Green pairing by the physical polar profile. -/
theorem norm_real_response_polar_pairing {M : ℝ} (hM : 0 < M) (m : ℤ) (ω y : ℝ)
    {u : AngularCoefficients} (hu : SphericalDomain m u) (b : C(PolarInterval,ℂ)) :
    ‖(Real.exp (-y/2):ℂ)*⟪polarCoefficients m b,u⟫_ℂ‖ ≤
      (∫ θ, ‖b (clampPolar θ)‖ ∂polarArea)*
        ‖exteriorPolarProfile M m (ω:ℂ) y u‖ := by
  have hR : 0 < M+Real.exp y := add_pos hM (Real.exp_pos y)
  have hw := kerrRadialFactor_weighted_norm hM (m:ℝ) (ω:ℂ) y
  have he : kerrAxisWeight M (ω:ℂ).im y = M+Real.exp y := by simp [kerrAxisWeight]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le] at hw
  have hFactor : ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) y‖ = Real.exp (y/2) :=
    mul_left_cancel₀ hR.ne' hw
  have hEq : ‖(Real.exp (-y/2):ℂ)*⟪polarCoefficients m b,u⟫_ℂ‖ =
      ‖⟪polarCoefficients m b,polarCoefficients m (exteriorPolarProfile M m (ω:ℂ) y u)⟫_ℂ‖ := by
    rw [exteriorPolarProfile,map_smul,polarCoefficients_sphericalPolarSeries m hu,
      inner_smul_right,norm_mul,norm_mul,norm_inv,hFactor,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,show -y/2 = -(y/2) by ring,Real.exp_neg]
  rw [hEq]
  exact norm_polarCoefficients_inner_le m b _

private theorem polarArea_ball_pos {θ ρ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) π) (hρ : 0 < ρ) :
    0 < polarArea (ball θ ρ) := by
  by_contra! h
  have h0 : polarArea (ball θ ρ) = 0 := le_antisymm h bot_le
  unfold polarArea at h0
  have hw := Real.continuous_sin.measurable.ennreal_ofReal
  have he := (withDensity_apply_eq_zero hw).mp h0
  have hSub : ball θ ρ ∩ Ioo (0:ℝ) π ⊆
      {x | ENNReal.ofReal (Real.sin x) ≠ 0} ∩ ball θ ρ := by
    intro x hx
    exact ⟨(ENNReal.ofReal_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2)).ne',hx.1⟩
  have hZ : Radial.polarMeasure (ball θ ρ ∩ Ioo (0:ℝ) π) = 0 := measure_mono_null hSub he
  unfold Radial.polarMeasure at hZ
  rw [Measure.restrict_apply (measurableSet_ball.inter measurableSet_Ioo),inter_assoc,
    inter_self] at hZ
  exact ((isOpen_ball.inter isOpen_Ioo).measure_pos volume ⟨θ,mem_ball_self hρ,hθ⟩).ne' hZ

/-- The polar (L^1) test bound implies a pointwise bound including both
axes, using continuity there. -/
theorem polar_profile_norm_le_of_pairings (m : ℤ) {f : C(PolarInterval,ℂ)} {B : ℝ}
    (h : ∀ b : C(PolarInterval,ℂ),
      ‖⟪polarCoefficients m b,polarCoefficients m f⟫_ℂ‖ ≤
        (∫ θ, ‖b (clampPolar θ)‖ ∂polarArea)*B) :
    ‖f‖ ≤ B := by
  have hC : Continuous (fun θ => f (clampPolar θ)) := f.continuous.comp clampPolar.continuous
  have hI (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) π) : ‖f (clampPolar θ)‖ ≤ B := by
    apply norm_le_of_local_test_integrals (μ := polarArea) isOpen_Ioo hθ (fun {_} hρ => polarArea_ball_pos hθ hρ) hC
    intro ρ hρ _ hρ₀ _
    let b : C(PolarInterval,ℂ) := ⟨fun θ => (ρ θ:ℂ),
      Complex.continuous_ofReal.comp (hρ.comp continuous_subtype_val)⟩
    have he₁ : ⟪polarCoefficients m b,polarCoefficients m f⟫_ℂ =
        ∫ x, (ρ x:ℂ)*f (clampPolar x) ∂polarArea := by
      rw [polarCoefficients_inner]
      apply integral_congr_ae
      filter_upwards [polarArea_ae_polarInterval] with x hx
      change conj (ρ ↑(projIcc 0 π Real.pi_pos.le x):ℂ)*f (clampPolar x) = _
      rw [Complex.conj_ofReal,projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
    have he₂ : (∫ x, ‖b (clampPolar x)‖ ∂polarArea) = ∫ x, ρ x ∂polarArea := by
      apply integral_congr_ae
      filter_upwards [polarArea_ae_polarInterval] with x hx
      change ‖(ρ ↑(projIcc 0 π Real.pi_pos.le x):ℂ)‖ = ρ x
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hx),Complex.norm_real,Real.norm_of_nonneg (hρ₀ x)]
    rw [← he₁,mul_comm,← he₂]
    exact h b
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro θ
  have hl : IsClosed {x : ℝ | ‖f (clampPolar x)‖ ≤ B} := isClosed_le hC.norm continuous_const
  have hc := closure_minimal (fun x hx => hI x hx) hl
  rw [closure_Ioo Real.pi_pos.ne] at hc
  have hh := hc θ.property
  change ‖f (projIcc 0 π Real.pi_pos.le θ)‖ ≤ B at hh
  simpa only [projIcc_of_mem _ θ.property,Subtype.coe_eta] using hh

end
end ExtremalKerr

