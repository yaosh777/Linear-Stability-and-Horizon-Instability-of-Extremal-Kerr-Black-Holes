import ExtremalKerr.KerrContourGreenCenter
import ExtremalKerr.KerrWeightedAxis
import ExtremalKerr.RadialFiniteUniqueness

/-! Weighted uniqueness on the finite angular spectral subspaces of extremal Kerr. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set MeasureTheory
open Radial Radial.Entire

/-- At an admissible closed upper-half-plane frequency, the restricted
angular operator has only radially regular eigenvalues. -/
theorem kerrContour_restriction_regular_closed {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ c : ℂ} {r : ℝ}
    (hPar : (ζ,0) ∈ kerrModeParameters M (m:ℝ)) (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    (hP : let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
          P*P = P) :
    let R := angularResolvent m (kerrModePotential M m ζ)
    let S := LinearMap.range (normalizedCircle R c r).toLinearMap
    ∃ A : S →L[ℂ] S,
      (∀ u : S, (A u : AngularCoefficients) = normalizedCircle (fun z => z • R z) c r u) ∧
      (∀ u : S, ∃ hu : SphericalDomain m (u : AngularCoefficients),
        sphericalOperator m u hu+kerrModePotential M m ζ u = (A u : AngularCoefficients)) ∧
      ∀ ν, Module.End.HasEigenvalue A.toLinearMap ν → (ζ,ν) ∈ kerrModeRegular hM (m:ℝ) := by
  let R := angularResolvent m (kerrModePotential M m ζ)
  let S := LinearMap.range (normalizedCircle R c r).toLinearMap
  obtain ⟨A,hA,hAction⟩ := angularContour_restrict hr hSep hUnit hP
  refine ⟨A,hA,hAction,?_⟩
  intro ν hν
  obtain ⟨u,hu⟩ := hν.exists_hasEigenvector
  have hu₁ : u ≠ 0 := (Module.End.hasEigenvector_iff.mp hu).2
  have hu₂ : 0 < ‖u‖ := norm_pos_iff.mpr hu₁
  let un : S := ((‖u‖⁻¹ : ℝ):ℂ) • u
  have hn : ‖(un : AngularCoefficients)‖ = 1 := by
    change ‖un‖ = 1
    dsimp only [un]
    rw [norm_smul,norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hu₂.le),inv_mul_cancel₀ hu₂.ne']
  have he : A un = ν • un := by
    have h := hu.apply_eq_smul
    change A u = ν • u at h
    dsimp only [un]
    rw [map_smul,h,smul_comm ((‖u‖⁻¹ : ℝ):ℂ) ν]
  have he' : normalizedCircle (fun z => z • R z) c r un = ν • (un : AngularCoefficients) := by
    rw [← hA]
    exact congrArg Subtype.val he
  exact angularContour_kerrModeRegular hM m hPar hr hSep hUnit hP un hn un.property he'

/-- At positive imaginary frequency the restricted angular operator has only
radially regular eigenvalues. -/
theorem kerrContour_restriction_regular {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ c : ℂ} {r : ℝ}
    (hζ : 0 < ζ.im) (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    (hP : let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
          P*P = P) :
    let R := angularResolvent m (kerrModePotential M m ζ)
    let S := LinearMap.range (normalizedCircle R c r).toLinearMap
    ∃ A : S →L[ℂ] S,
      (∀ u : S, (A u : AngularCoefficients) = normalizedCircle (fun z => z • R z) c r u) ∧
      (∀ u : S, ∃ hu : SphericalDomain m (u : AngularCoefficients),
        sphericalOperator m u hu+kerrModePotential M m ζ u = (A u : AngularCoefficients)) ∧
      ∀ ν, Module.End.HasEigenvalue A.toLinearMap ν → (ζ,ν) ∈ kerrModeRegular hM (m:ℝ) :=
  kerrContour_restriction_regular_closed hM m (kerrModeParameters_of_pos_im hM hζ) hr hSep hUnit hP

/-- Homogeneous solutions in the entire finite angular cluster are uniquely
determined by weighted square integrability. -/
theorem kerrCluster_unique_weighted {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ : ℂ} (hζ : 0 < ζ.im)
    {S : Submodule ℂ AngularCoefficients} [FiniteDimensional ℂ S] (A : S →L[ℂ] S)
    (hA : ∀ ν, Module.End.HasEigenvalue A.toLinearMap ν → (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    {u v : ℝ → S} (hu : ∀ y, HasDerivAt u (v y) y)
    (hv : ∀ y, HasDerivAt v (A (u y) - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u y) y)
    (hi : Integrable fun y => ‖(kerrAxisWeight M ζ.im y:ℂ) • u y‖^2) :
    u = 0 ∧ v = 0 := by
  have hw : Continuous (kerrAxisWeight M ζ.im) := by unfold kerrAxisWeight; fun_prop
  apply finite_radial_unique hw A _ hu hv hi
  intro ν hν f g hf hI
  apply (kerrModeAxis_unique_weighted hM (m:ℝ) (hA ν hν) hζ (u := f) (v := g) ?_ hI).1
  refine ⟨hf.first,fun y => ?_⟩
  rw [kerrModeAxisQ_sub M (m:ℝ) ζ ν y]
  exact hf.second y

end
end ExtremalKerr.AngularSpectral
