import ExtremalKerr.KerrJointGreen
import ExtremalKerr.AngularRegularEigenfunction
import ExtremalKerr.Pairing
import ExtremalKerr.RealModePair

/-! The joint radial Green kernel is regular at the actual angular spectral pairs. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set

theorem kerr_separated_eigenfunction_wronskian {M m : ℝ} (hM : 0 < M) {ζ Λ : ℂ}
    (hζ : 0 ≤ ζ.im) (hζn : ζ ≠ 0) (hκ : kappa M m ζ ≠ 0)
    {f df : ℝ → ℂ} (h : Radial.Eigenfunction M m ζ Λ f df)
    (H : SeparatedHorizonEnd M m ζ Λ) (G : SeparatedInfinityEnd M m ζ Λ) (Y : ℂ) :
    wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2 ≠ 0 := by
  have hE := h.energy_nonneg
  have hS := h.moment_bounds.2
  have hL := h.eigenvalue
  subst Λ
  rcases hζ.eq_or_lt with hi|hi
  · have hRe : (ζ.re:ℂ) = ζ := Complex.ext rfl (by rw [ofReal_im]; exact hi)
    revert hζn hκ H G
    rw [← hRe]
    intro hn hk H G
    have hω : ζ.re ≠ 0 := ofReal_ne_zero.mp hn
    have hκ' : realKappa M m ζ.re ≠ 0 := by rwa [kappa_real,ofReal_ne_zero] at hk
    let A := H.withPotential (kerrSeparatedQ_eigenvalue M m (energy m f df) (sineMoment f) (ζ.re:ℂ))
    let B := G.withPotential (kerrSeparatedQ_eigenvalue M m (energy m f df) (sineMoment f) (ζ.re:ℂ))
    exact real_wronskian_ne_zero hM hE hS hω hκ' A B Y
  · exact kerr_separated_wronskian_ne_zero hM hE hS hi H G Y

theorem kerrModeRegular_of_eigenfunction {M : ℝ} (hM : 0 < M) (m : ℝ) {ζ ν : ℂ}
    (hp : (ζ,ν) ∈ kerrModeParameters M m)
    {f df : ℝ → ℂ} (h : Radial.Eigenfunction M m ζ (radialSeparation M m ζ ν) f df) :
    (ζ,ν) ∈ kerrModeRegular hM m := by
  refine ⟨hp,?_⟩
  unfold kerrModeWronskian parameterWronskian logStateAt
  simp only [dite_eq_left hp]
  exact kerr_separated_eigenfunction_wronskian hM hp.1 hp.2.1 hp.2.2 h
    (kerrModeHorizon hM _ hp) (kerrModeInfinity hM _ hp) 0

end
end ExtremalKerr.Radial.Entire

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set
open Radial.Entire

/-- The bounded potential of the physical angular operator, with the frequency left as a variable. -/
def kerrModePotential (M : ℝ) (m : ℤ) (ζ : ℂ) : CoefficientEnd :=
  kerrAngularPerturbation M (coefficientCosineSquared m) ζ

/-- The physical angular potential is symmetric at every real frequency. -/
theorem kerrModePotential_real_symmetric (M : ℝ) (m : ℤ) (ω : ℝ) :
    (kerrModePotential M m (ω:ℂ)).toLinearMap.IsSymmetric := by
  change ((-(M:ℂ)^2*(ω:ℂ)^2) • (coefficientCosineSquared m).toLinearMap).IsSymmetric
  apply LinearMap.IsSymmetric.smul _ (T := (coefficientCosineSquared m).toLinearMap)
    (coefficientCosineSquared_symmetric m)
  simp

/-- Nonsingularity at a spectral pair of the actual Kerr angular operator. -/
theorem angularContour_kerrModeRegular {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ ν c : ℂ} {r : ℝ}
    (hp : (ζ,ν) ∈ kerrModeParameters M (m:ℝ))
    (hr : 0 ≤ r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    (hP : let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
          P*P = P)
    (u : AngularCoefficients) (hNorm : ‖u‖ = 1)
    (hu : u ∈ LinearMap.range
      (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap)
    (he : normalizedCircle (fun z => z • angularResolvent m (kerrModePotential M m ζ) z) c r u = ν • u) :
    (ζ,ν) ∈ kerrModeRegular hM (m:ℝ) :=
  kerrModeRegular_of_eigenfunction hM (m:ℝ) hp
    (angularContour_kerrEigenfunction M m ζ ν hr hSep hUnit hP u hNorm hu he)

end
end ExtremalKerr.AngularSpectral

