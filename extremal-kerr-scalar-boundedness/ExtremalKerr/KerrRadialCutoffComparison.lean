import ExtremalKerr.KerrRadialCutoffs
import ExtremalKerr.StationaryRadialDomainOfDependence
import ExtremalKerr.StationaryAmbientCoordinateEvolution

/-! The compact Kerr cutoff solutions agree on the common radial domain
of dependence. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Filter MeasureTheory Set Matrix StationarySymmetricSystem
open scoped ContDiff BoundedContinuousFunction Topology

/-- A smooth ambient solution of one Kerr cutoff system with compact spatial
support and the specified initial state. -/
structure KerrRadialCutoffSolution (M : ℝ) (hM : 0 < M) (R : ℝ)
    (u₀ : Fin 6 → WaveCoordinates →ᵇ ℝ) where
  u : ℝ → Fin 6 → WaveCoordinates →ᵇ ℝ
  du : ℝ → Fin 6 → WaveCoordinates →ᵇ ℝ
  initial : u 0 = u₀
  smooth : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × WaveCoordinates => u z.1 i z.2)
  timeDerivative : ∀ t ≥ 0, HasDerivAt u (du t) t
  equation : ∀ t ≥ 0, ∀ x, (kerrRadialCutoffSystem M hM R).mass x *ᵥ (fun i => du t i x) =
    (kerrRadialCutoffSystem M hM R).unitMassSystem.normalizedSpatialAction (fun y i => u t i y) x
  support : ∃ Q : Set WaveCoordinates, IsCompact Q ∧ ∀ t ≥ 0, ∀ x ∉ Q, ∀ i, u t i x = 0

theorem exists_kerrRadialCutoffSolution {M : ℝ} (hM : 0 < M) (R : ℝ)
    (u₀ : Fin 6 → WaveCoordinates →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : WaveCoordinates → ℝ))
    {K : Set WaveCoordinates} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    Nonempty (KerrRadialCutoffSolution M hM R u₀) := by
  obtain ⟨u,du,hInit,hSmooth,hDer,hEq,hQ⟩ :=
    (kerrRadialCutoffSystem_constantOutside M hM R).exists_ambientSmoothCoordinateEvolution
      (kerrRadialCutoffSystem M hM R) (isCompact_closedBall _ _) id (fun _ => rfl) u₀ hu₀ hK hK₀
  exact ⟨⟨u,du,hInit,hSmooth,hDer,hEq,hQ⟩⟩

variable {M R R' : ℝ} {hM : 0 < M} {u₀ : Fin 6 → WaveCoordinates →ᵇ ℝ}

/-- Evaluating the supremum-norm time derivative gives the pointwise time derivative. -/
theorem KerrRadialCutoffSolution.timeDerivative_eval (f : KerrRadialCutoffSolution M hM R u₀)
    (t : ℝ) (ht : 0 ≤ t) (x : WaveCoordinates) (i : Fin 6) :
    HasDerivAt (fun s => f.u s i x) (f.du t i x) t := by
  let ev := (BoundedContinuousFunction.evalCLM ℝ x).comp
    (ContinuousLinearMap.proj i : (Fin 6 → WaveCoordinates →ᵇ ℝ) →L[ℝ] (WaveCoordinates →ᵇ ℝ))
  exact ev.hasFDerivAt.comp_hasDerivAt t (f.timeDerivative t ht)

private theorem KerrRadialCutoffSolution.du_continuousOn (f : KerrRadialCutoffSolution M hM R u₀)
    (T : ℝ) (i : Fin 6) :
    ContinuousOn (fun z : ℝ × WaveCoordinates => f.du z.1 i z.2) (Icc 0 T ×ˢ univ) := by
  let F (z : ℝ × WaveCoordinates) := f.u z.1 i z.2
  have hC : Continuous (fun z => fderiv ℝ F z (1,0)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1,0)).continuous.comp ((f.smooth i).continuous_fderiv (by simp))
  apply hC.continuousOn.congr
  intro z hz
  have hSect : HasDerivAt (fun s : ℝ => (s,z.2)) (1,0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hF : ContDiff ℝ ∞ F := f.smooth i
  have hh := (hF.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hSect
  exact (f.timeDerivative_eval z.1 hz.1.1 z.2 i).unique hh

private theorem rawSpatial_sub {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype J] (c : StationarySymmetricSystem E ι J)
    {u v : E → ι → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (fun y => u y i)) (hv : ∀ i, ContDiff ℝ ∞ (fun y => v y i))
    (x : E) :
    c.unitMassSystem.normalizedSpatialAction (fun y i => u y i-v y i) x =
      c.unitMassSystem.normalizedSpatialAction u x-c.unitMassSystem.normalizedSpatialAction v x := by
  have h (a : J) (i : ι) : directional (c.direction a) (fun y => u y i-v y i) x =
      directional (c.direction a) (fun y => u y i) x-directional (c.direction a) (fun y => v y i) x := by
    change fderiv ℝ ((fun y => u y i)-(fun y => v y i)) x (c.direction a) = _
    rw [fderiv_sub ((hu i).differentiable (by simp) x) ((hv i).differentiable (by simp) x)]
    rfl
  funext i
  change c.unitMassSystem.normalizedSpatialAction (fun y j => u y j-v y j) x i =
    c.unitMassSystem.normalizedSpatialAction u x i-c.unitMassSystem.normalizedSpatialAction v x i
  simp_rw [unitMassSystem_normalizedSpatialAction,h,mul_sub,Finset.sum_sub_distrib]
  ring

/-- Two radial cutoff solutions with the same initial state agree where the
backwards radial cone stays inside their common coefficient strip. -/
theorem KerrRadialCutoffSolution.agree (f : KerrRadialCutoffSolution M hM R u₀)
    (g : KerrRadialCutoffSolution M hM R' u₀)
    (t : ℝ) (ht : 0 ≤ t) (x : WaveCoordinates) (hx : |x 0| < min R R'-128*t) :
    (fun i => f.u t i x) = fun i => g.u t i x := by
  let u (z : ℝ × WaveCoordinates) (i : Fin 6) := f.u z.1 i z.2-g.u z.1 i z.2
  let du (z : ℝ × WaveCoordinates) (i : Fin 6) := f.du z.1 i z.2-g.du z.1 i z.2
  let c := kerrRadialCutoffSystem M hM R
  have hS (F : KerrRadialCutoffSolution M hM R u₀) (s : ℝ) (i : Fin 6) :
      ContDiff ℝ ∞ (fun y => F.u s i y) := (F.smooth i).comp (contDiff_const.prodMk contDiff_id)
  have hS' (s : ℝ) (i : Fin 6) : ContDiff ℝ ∞ (fun y => g.u s i y) :=
    (g.smooth i).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Q,hQ,hQu⟩ := f.support
  obtain ⟨Q',hQ',hQv⟩ := g.support
  have h₀ (y : WaveCoordinates) (_ : |y 0| < min R R') : u (0,y) = 0 := by
    funext i
    simp [u,f.initial,g.initial]
  have hEq (s : ℝ) (hs : s ∈ Icc 0 t) (y : WaveCoordinates) (hy : |y 0| < min R R') :
      c.mass y *ᵥ du (s,y) = c.unitMassSystem.normalizedSpatialAction (fun z => u (s,z)) y := by
    have hy' := lt_min_iff.mp hy
    obtain ⟨hm,hf,hl⟩ := kerrRadialCutoffSystem_overlap M hM hy'.1.le hy'.2.le
    have hgEq : c.mass y *ᵥ (fun i => g.du s i y) =
        c.unitMassSystem.normalizedSpatialAction (fun z i => g.u s i z) y := by
      change (kerrRadialCutoffSystem M hM R).mass y *ᵥ _ = _
      rw [hm,g.equation s hs.1 y]
      funext i
      simp only [c,unitMassSystem_normalizedSpatialAction,hf,hl]
      rfl
    change c.mass y *ᵥ ((fun i => f.du s i y) - (fun i => g.du s i y)) = _
    rw [Matrix.mulVec_sub,f.equation s hs.1 y,hgEq]
    exact (rawSpatial_sub c (hS f s) (hS' s) y).symm
  have hQ₀ (s : ℝ) (hs : s ∈ Icc 0 t) (y : WaveCoordinates) (hy : y ∉ Q ∪ Q') :
      u (s,y) = 0 := by
    funext i
    simp [u,hQu s hs.1 y (fun h => hy (Or.inl h)) i,hQv s hs.1 y (fun h => hy (Or.inr h)) i]
  have hDir (j : Fin 4) : (ContinuousLinearMap.proj (0 : Fin 4) : WaveCoordinates →L[ℝ] ℝ)
      (c.direction j) = if j = 0 then 1 else 0 := by
    change (Pi.single j (1 : ℝ) : WaveCoordinates) 0 = _
    simp [Pi.single_apply,eq_comm]
  have hz := zero_on_contracting_radialStrip volume c (ContinuousLinearMap.proj (0 : Fin 4)) 0 hDir
    (R := min R R') (v := 128) (by norm_num) ht (hQ.union hQ') h₀
    (fun i => ((f.smooth i).sub (g.smooth i)).continuous.continuousOn)
    (fun i => (f.du_continuousOn t i).sub (g.du_continuousOn t i))
    (fun s hs y i => (f.timeDerivative_eval s hs.1.le y i).sub (g.timeDerivative_eval s hs.1.le y i))
    (fun s _ i => (hS f s i).sub (hS' s i)) hQ₀ hEq
    (fun y _ w => kerrRadialCutoffSystem_flux_bound M hM R y w)
  exact sub_eq_zero.mp (hz t ⟨ht,le_rfl⟩ x hx)

end
end ExtremalKerr.Chart.Energy.Frame
