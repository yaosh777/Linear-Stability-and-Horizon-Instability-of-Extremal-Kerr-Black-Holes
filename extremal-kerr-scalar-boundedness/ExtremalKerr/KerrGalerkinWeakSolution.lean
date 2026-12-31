import ExtremalKerr.KerrGalerkin
import ExtremalKerr.GalerkinWeakSolution

/-! Weak Galerkin solutions with the geometric Kerr initial data. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open MeasureTheory Set StationarySymmetricSystem InnerProductSpace
open scoped ContDiff RealInnerProductSpace

/-- A compact-slab weak solution of the Kerr first-order system.
The initial term uses the original displacement and normal datum.
The same field satisfies the identity for all separated tests with
spatial support in the chosen compact set. -/
theorem exists_kerrGalerkin_weakSolution {M : ℝ} (hM : 0 < M)
    {K : Set WaveCoordinates} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T)
    (f g : Smooth Ambient) {K₀ : Set WaveCoordinates} (hK₀ : IsCompact K₀)
    (hf : ∀ x ∉ K₀, f.val (waveEvent 0 x) = 0) (hg : ∀ x ∉ K₀, g.val (waveEvent 0 x) = 0) :
    let c := kerrCoordinateSystem M hM
    let u₀ := coordinateState (kerrInitialState M hM f g) 0
    ∃ w : GalerkinSlabL2 (Fin 6) volume K T,
      ∀ (v : WaveCoordinates → Fin 6 → ℝ), (∀ i, ContDiff ℝ ∞ (fun x => v x i)) →
        (∀ x ∉ K, v x = 0) → ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
          (∫ z, ⟪w z, c.slabTest v η z⟫_ℝ ∂galerkinSlabMeasure volume K T) =
            -(η 0*(∫ x, matrixPair (c.mass x) (v x) (u₀ x))) := by
  have h₀ := contDiff_pi.mp (coordinateState_smooth (kerrInitialState M hM f g) 0)
  exact GalerkinBasis.exists_galerkin_weakSolution volume (kerrCoordinateSystem M hM)
    hK hT h₀ (kerrInitial_coordinate_support hM f g hK₀ hf hg)

end
end ExtremalKerr.Chart.Energy.Frame
