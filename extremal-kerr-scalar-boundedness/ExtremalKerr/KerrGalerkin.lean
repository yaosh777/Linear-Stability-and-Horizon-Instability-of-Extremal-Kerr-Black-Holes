import ExtremalKerr.KerrSystemMatrices
import ExtremalKerr.GalerkinInitialProjection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Galerkin approximations with the prescribed geometric initial data. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set StationarySymmetricSystem
open scoped ContDiff Topology

private theorem spatial_act_zero_off_support (f : Smooth Ambient) {K : Set WaveCoordinates}
    (hK : IsClosed K) (hf : ∀ x ∉ K, f.val (waveEvent 0 x) = 0)
    {x : WaveCoordinates} (hx : x ∉ K) (i : Fin 4) :
    (f.act (kerrSpatialDir i)).val (waveEvent 0 x) = 0 := by
  have hd := (f.gradient (waveEvent 0 x)).comp x (waveEvent_hasFDerivAt 0 x)
  have he : (fun z => f.val (waveEvent 0 z)) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hx) (fun z hz => hf z hz)
  have hF : (fderiv ℝ f.val (waveEvent 0 x)).comp spatialLift = 0 := by
    calc
      _ = fderiv ℝ (fun z => f.val (waveEvent 0 z)) x := hd.fderiv.symm
      _ = _ := by rw [he.fderiv_eq]; exact (hasFDerivAt_const (0:ℝ) x).fderiv
  change (fderiv ℝ f.val (waveEvent 0 x)) (vector (kerrSpatialDir i) (waveEvent 0 x)) = 0
  rw [vector_eq_coordinate_sum,_root_.map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul]
  have hz : (fderiv ℝ f.val (waveEvent 0 x)) (spatialLift (Pi.single a 1)) = 0 :=
    DFunLike.congr_fun hF (Pi.single a 1)
  rw [hz,smul_zero]

/-- The first-order initial vector vanishes off the compact support of
the two smooth ambient data restricted to the initial slice. -/
theorem kerrInitial_coordinate_support {M : ℝ} (hM : 0 < M) (f g : Smooth Ambient)
    {K : Set WaveCoordinates} (hK : IsCompact K)
    (hf : ∀ x ∉ K, f.val (waveEvent 0 x) = 0)
    (hg : ∀ x ∉ K, g.val (waveEvent 0 x) = 0) :
    ∀ i, HasCompactSupport (fun x => coordinateState (kerrInitialState M hM f g) 0 x i) := by
  have hzero (x : WaveCoordinates) (hx : x ∉ K) :
      coordinateState (kerrInitialState M hM f g) 0 x = 0 := by
    unfold coordinateState
    rw [← map_zero stateCoordinates]
    congr 1
    change (f.val (waveEvent 0 x),
      kerrMomentumScale M (waveEvent 0 x)*g.val (waveEvent 0 x),
      fun i => (f.act (kerrSpatialDir i)).val (waveEvent 0 x)) = 0
    rw [hf x hx,hg x hx,mul_zero]
    exact Prod.ext rfl (Prod.ext rfl (funext fun i => spatial_act_zero_off_support f hK.isClosed hf hx i))
  intro i
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (congrFun (hzero x hn) i)

/-- For smooth compactly supported initial displacement and normal
data in the ambient chart, project the initial state into each finite
trial space. The estimate uses the unprojected initial energy and a
constant independent of the trial space and its dimension. -/
theorem exists_kerrGalerkin_from_data {M : ℝ} (hM : 0 < M)
    {K : Set WaveCoordinates} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (B : GalerkinBasis WaveCoordinates (Fin 6) κ),
        (∀ k x, x ∉ K → B.basis k x = 0) →
        ∀ (f g : Smooth Ambient) {K₀ : Set WaveCoordinates}, IsCompact K₀ →
          (∀ x ∉ K₀, f.val (waveEvent 0 x) = 0) →
          (∀ x ∉ K₀, g.val (waveEvent 0 x) = 0) →
          let c := kerrCoordinateSystem M hM
          let d := coordinateState (kerrInitialState M hM f g) 0
          ∃ u : ℝ → κ → ℝ, u 0 = B.initialProjection volume c d ∧
            B.GalerkinEvolution volume c u ∧ ∀ t ≥ 0,
              (∫ x, c.massDensity (B.synth (u t)) x) ≤ Real.exp (2*C*t)*(∫ x, c.massDensity d x) := by
  let c := kerrCoordinateSystem M hM
  obtain ⟨C,hC,hE⟩ := GalerkinBasis.exists_galerkinEvolution_on_compact volume c hK
  refine ⟨C,hC,?_⟩
  intro κ _ _ B hB f g K₀ hK₀ hf hg
  let d := coordinateState (kerrInitialState M hM f g) 0
  have hd : ∀ i, ContDiff ℝ ∞ (fun x => d x i) :=
    contDiff_pi.mp (coordinateState_smooth (kerrInitialState M hM f g) 0)
  have hc := kerrInitial_coordinate_support hM f g hK₀ hf hg
  obtain ⟨u,h₀,hu,henergy⟩ := hE B hB (B.initialProjection volume c d)
  exact ⟨u,h₀,hu,fun t ht => (henergy t ht).trans
    (mul_le_mul_of_nonneg_left (B.initialProjection_energy_le volume c hd hc) (Real.exp_pos _).le)⟩

end
end ExtremalKerr.Chart.Energy.Frame
