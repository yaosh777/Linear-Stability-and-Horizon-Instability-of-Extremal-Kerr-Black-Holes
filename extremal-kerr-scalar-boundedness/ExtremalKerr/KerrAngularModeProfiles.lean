import ExtremalKerr.KerrPolarProfiles
import ExtremalKerr.KerrModeJet

/-! Angular coefficient representatives of the continuous stationary profiles. -/

namespace ExtremalKerr.Chart
noncomputable section
open Complex

theorem profileMode_continuous (m : ℤ) (U V : C(Energy.Point,ℝ)) :
    Continuous (fun p : ℝ × ℝ => profileMode m U V p.1 p.2) := by
  apply chartMode_continuous_parameter
  unfold combine
  fun_prop

end
end ExtremalKerr.Chart

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set Filter MeasureTheory

/-- The bounded cosine-squared operator is multiplication in the polar Hilbert space. -/
theorem polarFourier_cosineSquared_ae (m : ℤ) (u : PolarHilbert) :
    (polarFourier m).symm (coefficientCosineSquared m (polarFourier m u)) =ᵐ[polarArea]
      fun θ => (Real.cos θ:ℂ)^2*u θ := by
  let v := (jacobiPolarIsometry m).symm u
  change (polarFourier m).symm (coefficientCosineSquared m (jacobiFourier m v)) =ᵐ[polarArea] _
  rw [coefficientCosineSquared_intertwines]
  change jacobiPolarIsometry m ((jacobiFourier m).symm (jacobiFourier m (jacobiCosineSquared m v)))
    =ᵐ[polarArea] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  have h := jacobiPolarIsometry_cosineSquared m v
  change jacobiPolarIsometry m (jacobiCosineSquared m v) =ᵐ[polarArea]
    (fun θ => (Real.cos θ:ℂ)^2*(jacobiPolarIsometry m ((jacobiPolarIsometry m).symm u)) θ) at h
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

def cosineSquaredPolar : C(PolarInterval,ℂ) :=
  ⟨fun θ => (Real.cos θ:ℂ)^2,by fun_prop⟩

theorem polarCoefficients_cosineSquared (m : ℤ) (f : C(PolarInterval,ℂ)) :
    polarCoefficients m (cosineSquaredPolar*f) = coefficientCosineSquared m (polarCoefficients m f) := by
  apply (polarFourier m).symm.injective
  apply Lp.ext
  have h := polarFourier_cosineSquared_ae m (continuousPolarToLp f)
  change (polarFourier m).symm (coefficientCosineSquared m (polarCoefficients m f)) =ᵐ[polarArea] _ at h
  filter_upwards [polarCoefficients_ae m f,polarCoefficients_ae m (cosineSquaredPolar*f),h]
    with θ hf hgf he
  obtain ⟨hθ,hf⟩ := hf
  obtain ⟨_,hgf⟩ := hgf
  change (polarFourier m).symm (polarCoefficients m (cosineSquaredPolar*f)) θ =
    (Real.cos θ:ℂ)^2 * f ⟨θ,hθ⟩ at hgf
  change (polarFourier m).symm (polarFourier m (continuousPolarToLp f)) θ = _ at hf
  rw [LinearIsometryEquiv.symm_apply_apply] at hf
  rw [hgf,he,hf]

end
end ExtremalKerr.AngularSpectral
