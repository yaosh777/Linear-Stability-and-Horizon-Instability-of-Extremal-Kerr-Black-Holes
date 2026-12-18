import ExtremalKerr.AngularPolarIsometry

/-! The interior polar equation with regular boundary traces gives the full spherical operator domain. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

private def polarPair (e f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ:ℂ) * (conj (e θ) * f θ)

private theorem polarPair_of_Lp {m : ℤ} (n : ℕ) {u : PolarHilbert} {f : ℝ → ℂ}
    (hf : u =ᵐ[polarArea] f) :
    Integrable (polarPair (sphericalPolarMode m n) f) Radial.polarMeasure ∧
      (∫ θ, polarPair (sphericalPolarMode m n) f θ ∂Radial.polarMeasure) = polarFourier m u n := by
  let e := sphericalPolarBasis m n
  let q := fun θ => conj (sphericalPolarMode m n θ) * f θ
  have hEq : (fun θ => ⟪e θ,u θ⟫_ℂ) =ᵐ[polarArea] q := by
    filter_upwards [sphericalPolarBasis_ae m n,hf] with θ hθ hF
    rw [RCLike.inner_apply']
    change conj ((sphericalPolarBasis m n) θ)*u θ = _
    rw [hθ,hF]
  have hI : Integrable q polarArea := (L2.integrable_inner e u).congr hEq
  have hρ := Real.continuous_sin.measurable.ennreal_ofReal
  have hfin : ∀ᵐ θ ∂Radial.polarMeasure, ENNReal.ofReal (Real.sin θ) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hEqρ : (fun θ => (ENNReal.ofReal (Real.sin θ)).toReal • q θ) =ᵐ[Radial.polarMeasure]
      polarPair (sphericalPolarMode m n) f := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := Real.pi))]
      with θ hθ
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [ENNReal.toReal_ofReal hsin.le,Complex.real_smul]
    rfl
  constructor
  · exact ((integrable_withDensity_iff_integrable_smul' hρ hfin).mp hI).congr hEqρ
  · rw [← integral_congr_ae hEqρ,← integral_withDensity_eq_integral_toReal_smul₀ hρ.aemeasurable hfin]
    change (∫ θ, q θ ∂polarArea) = _
    rw [← integral_congr_ae hEq]
    change (∫ θ, ⟪e θ,u θ⟫_ℂ ∂polarArea) = polarFourier m u n
    rw [← L2.inner_def]
    exact ((sphericalPolarBasis m).repr_apply_apply u n).symm

/-- Integration against every spherical mode identifies the angular operator
on the physical \(L^2\) representative. Only the regular endpoint traces
of the field and its first polar derivative are needed. -/
theorem polarFourier_domain_of_polarEquation (m : ℤ)
    {u K : PolarHilbert} {f df g : ℝ → ℂ}
    (hf : u =ᵐ[polarArea] f) (hg : K =ᵐ[polarArea] g)
    (hfc : ContinuousOn f (Icc 0 Real.pi)) (hdfc : ContinuousOn df (Icc 0 Real.pi))
    (hfd : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt f (df θ) θ)
    (hEq : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt (Radial.angularMomentum df)
      ((((m:ℝ)^2/Real.sin θ : ℝ):ℂ)*f θ - (Real.sin θ:ℂ)*g θ) θ) :
    ∃ hDom : SphericalDomain m (polarFourier m u),
      sphericalOperator m (polarFourier m u) hDom = polarFourier m K := by
  have hCoord (n : ℕ) : (sphericalValue m n:ℂ)*polarFourier m u n = polarFourier m K n := by
    let e := sphericalPolarMode m n
    let de := sphericalPolarSlope m n
    let val := (sphericalValue m n:ℂ)
    have he := sphericalPolarMode_eigenfunction 0 m n
    let W := fun θ => conj (e θ)*Radial.angularMomentum df θ -
      conj (Radial.angularMomentum de θ)*f θ
    have hWc : ContinuousOn W (Icc 0 Real.pi) := by
      have hSin : ContinuousOn (fun θ => (Real.sin θ:ℂ)) (Icc 0 Real.pi) :=
        (continuous_ofReal.comp Real.continuous_sin).continuousOn
      exact ((continuous_conj.comp_continuousOn he.cont).mul (hSin.mul hdfc)).sub
        ((continuous_conj.comp_continuousOn (hSin.mul he.dcont)).mul hfc)
    let dW := fun θ => val*polarPair e f θ - polarPair e g θ
    have hWd (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : HasDerivAt W (dW θ) θ := by
      have hE : HasDerivAt (Radial.angularMomentum de)
          (((((m:ℝ)^2/Real.sin θ : ℝ):ℂ)-val*(Real.sin θ:ℂ))*e θ) θ := by
        simpa [Radial.angularRhs,val,e,de] using he.equation θ hθ
      have h := (((he.first θ hθ).star).mul (hEq θ hθ)).sub ((hE.star).mul (hfd θ hθ))
      apply h.congr_deriv
      change conj (de θ)*Radial.angularMomentum df θ +
        conj (e θ)*((((m:ℝ)^2/Real.sin θ : ℝ):ℂ)*f θ - (Real.sin θ:ℂ)*g θ) -
        (conj (((((m:ℝ)^2/Real.sin θ : ℝ):ℂ)-val*(Real.sin θ:ℂ))*e θ)*f θ +
          conj (Radial.angularMomentum de θ)*df θ) = dW θ
      simp only [dW,val,Radial.angularMomentum,polarPair,map_mul,map_sub,conj_ofReal]
      ring
    obtain ⟨hiF,hIF⟩ := polarPair_of_Lp n hf
    obtain ⟨hiG,hIG⟩ := polarPair_of_Lp n hg
    have hiW : Integrable dW Radial.polarMeasure := (hiF.const_mul val).sub hiG
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hWc hWd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr hiW)
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at ht
    have hz : (∫ θ, dW θ ∂Radial.polarMeasure) = 0 := by
      simpa only [Radial.polarMeasure,W,Radial.angularMomentum,Real.sin_zero,Real.sin_pi,ofReal_zero,
        zero_mul,map_zero,mul_zero,sub_self] using ht
    rw [show (∫ θ, dW θ ∂Radial.polarMeasure) =
      val*(∫ θ, polarPair e f θ ∂Radial.polarMeasure) -
        (∫ θ, polarPair e g θ ∂Radial.polarMeasure) by
          unfold dW; rw [integral_sub (hiF.const_mul val) hiG,integral_const_mul],
      hIF,hIG] at hz
    exact sub_eq_zero.mp hz
  have hDom : SphericalDomain m (polarFourier m u) := by
    unfold SphericalDomain
    rw [funext hCoord]
    exact lp.memℓp _
  refine ⟨hDom,lp.ext ?_⟩
  exact funext hCoord

/-- The classical polar differential expression identifies the diagonal
spherical operator whenever the expression has an angular \(L^2\) representative. -/
theorem polarFourier_domain_of_angularExpression (m : ℤ)
    {u K : PolarHilbert} {f df ddf : ℝ → ℂ}
    (hf : u =ᵐ[polarArea] f)
    (hg : K =ᵐ[polarArea] fun θ => -ddf θ -
      ((Real.cos θ/Real.sin θ : ℝ):ℂ)*df θ + (m:ℂ)^2/(Real.sin θ:ℂ)^2*f θ)
    (hfc : ContinuousOn f (Icc 0 Real.pi)) (hdfc : ContinuousOn df (Icc 0 Real.pi))
    (hfd : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt f (df θ) θ)
    (hdd : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt df (ddf θ) θ) :
    ∃ hDom : SphericalDomain m (polarFourier m u),
      sphericalOperator m (polarFourier m u) hDom = polarFourier m K := by
  apply polarFourier_domain_of_polarEquation m hf hg hfc hdfc hfd
  intro θ hθ
  have hSin := (Real.hasDerivAt_sin θ).ofReal_comp
  have hne : (Real.sin θ:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  apply (hSin.mul (hdd θ hθ)).congr_deriv
  push_cast
  simp only [ofReal_sin] at hne
  field_simp [hne]
  ring

end
end ExtremalKerr.AngularSpectral
