import ExtremalKerr.GalerkinSpacetimeTesting
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The mass and spatial-adjoint profiles of a spacetime test. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype J]

/-- A fixed directional derivative of a smooth scalar function is smooth. -/
theorem directional_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} (hF : ContDiff ℝ ∞ F) (d : X) : ContDiff ℝ ∞ (directional d F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The partial time derivative in product coordinates. -/
theorem joint_time_hasDerivAt {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : E) :
    HasDerivAt (fun s => F (s,x)) (directional (1,0) F (t,x)) t :=
  ((hF.differentiable (by simp) (t,x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

/-- Restriction to a time slice preserves spatial directional derivatives. -/
theorem joint_spatial_directional {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F)
    (d : E) (t : ℝ) (x : E) :
    directional d (fun y => F (t,y)) x = directional (0,d) F (t,x) := by
  have h := (hF.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  exact congrArg (fun A : E →L[ℝ] ℝ => A d) h.fderiv

/-- Fixed directions commute on smooth scalar functions. -/
theorem directional_commute {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} (hF : ContDiff ℝ ∞ F) (a b x : X) :
    directional a (directional b F) x = directional b (directional a F) x := by
  have hd (v w : X) : directional v (directional w F) x = fderiv ℝ (fderiv ℝ F) x v w := by
    change fderiv ℝ (fun y => fderiv ℝ F y ((fun _ : X => w) y)) x v = _
    rw [fderiv_clm_apply ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      (differentiableAt_const (c := w))]
    simp
  rw [hd a b,hd b a]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b

/-- The time derivative of a spacetime test in the product coordinates. -/
def spacetimeTestTimeDeriv (ψ : ℝ × E → ι → ℝ) (z : ℝ × E) (i : ι) : ℝ :=
  directional (1,0) (fun y => ψ y i) z

omit [Fintype ι] in
theorem spacetimeTestTimeDeriv_smooth {ψ : ℝ × E → ι → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (fun z => ψ z i)) (i : ι) :
    ContDiff ℝ ∞ (fun z => spacetimeTestTimeDeriv ψ z i) :=
  directional_smooth (hψ i) (1,0)

private theorem spatialAdjoint_hasDerivAt (c : StationarySymmetricSystem E ι J)
    {ψ : ℝ × E → ι → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (fun z => ψ z i))
    (t : ℝ) (x : E) (j : ι) :
    HasDerivAt (fun s => c.spatialAdjoint (fun y => ψ (s,y)) x j)
      (c.spatialAdjoint (fun y => spacetimeTestTimeDeriv ψ (t,y)) x j) t := by
  unfold spatialAdjoint
  refine HasDerivAt.add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (joint_time_hasDerivAt (hψ i) t x).mul_const _) ?_
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro i _
  let F (z : ℝ × E) := ψ z i*c.flux a z.2 i j
  let G (z : ℝ × E) := spacetimeTestTimeDeriv ψ z i*c.flux a z.2 i j
  have hF : ContDiff ℝ ∞ F := (hψ i).mul ((c.flux_smooth a i j).comp contDiff_snd)
  have hG : ContDiff ℝ ∞ G :=
    (spacetimeTestTimeDeriv_smooth hψ i).mul ((c.flux_smooth a i j).comp contDiff_snd)
  have hFG : directional (1,0) F = G := by
    funext z
    exact (joint_time_hasDerivAt hF z.1 z.2).deriv.symm.trans
      ((joint_time_hasDerivAt (hψ i) z.1 z.2).mul_const (c.flux a z.2 i j)).deriv
  have hd := joint_time_hasDerivAt (directional_smooth hF (0,c.direction a)) t x
  rw [directional_commute hF (1,0) (0,c.direction a),hFG,
    ← joint_spatial_directional hG (c.direction a) t x] at hd
  change HasDerivAt (fun s => directional (c.direction a) (fun y => F (s,y)) x)
    (directional (c.direction a) (fun y => G (t,y)) x) t
  simp_rw [joint_spatial_directional hF (c.direction a)]
  exact hd

/-- The two profiles of a test, before the time derivative is applied
to the mass profile. -/
def spacetimeTestProfiles (c : StationarySymmetricSystem E ι J) (ψ : ℝ × E → ι → ℝ)
    (z : ℝ × E) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (WithLp.toLp 2 (fun j => ∑ i, ψ z i*c.mass z.2 i j),
    WithLp.toLp 2 (c.spatialAdjoint (fun y => ψ (z.1,y)) z.2))

theorem spacetimeTestProfiles_continuous (c : StationarySymmetricSystem E ι J)
    {ψ : ℝ × E → ι → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (fun z => ψ z i)) :
    Continuous (c.spacetimeTestProfiles ψ) := by
  apply Continuous.prodMk
  · exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => continuous_finsetSum _ fun i _ =>
        (hψ i).continuous.mul ((c.mass_smooth i j).continuous.comp continuous_snd))
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    unfold spatialAdjoint
    refine (continuous_finsetSum _ fun i _ =>
      (hψ i).continuous.mul ((c.lower_smooth i j).continuous.comp continuous_snd)).add ?_
    apply continuous_finsetSum
    intro a _
    apply continuous_finsetSum
    intro i _
    let F (z : ℝ × E) := ψ z i*c.flux a z.2 i j
    have hF : ContDiff ℝ ∞ F := (hψ i).mul ((c.flux_smooth a i j).comp contDiff_snd)
    change Continuous (fun z : ℝ × E => directional (c.direction a) (fun y => F (z.1,y)) z.2)
    simp_rw [joint_spatial_directional hF (c.direction a)]
    exact directional_continuous hF (0,c.direction a)

theorem spacetimeTestProfiles_hasDerivAt (c : StationarySymmetricSystem E ι J)
    {ψ : ℝ × E → ι → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (fun z => ψ z i)) (t : ℝ) (x : E) :
    HasDerivAt (fun s => c.spacetimeTestProfiles ψ (s,x))
      (c.spacetimeTestProfiles (spacetimeTestTimeDeriv ψ) (t,x)) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
  apply HasDerivAt.prodMk
  · apply L.hasFDerivAt.comp_hasDerivAt t
    apply hasDerivAt_pi.mpr
    intro j
    apply HasDerivAt.fun_sum
    intro i _
    change HasDerivAt (fun s => ψ (s,x) i*c.mass x i j)
      (spacetimeTestTimeDeriv ψ (t,x) i*c.mass x i j) t
    exact (joint_time_hasDerivAt (hψ i) t x).mul_const (c.mass x i j)
  · apply L.hasFDerivAt.comp_hasDerivAt t
    exact hasDerivAt_pi.mpr (c.spatialAdjoint_hasDerivAt hψ t x)

theorem spacetimeTestProfiles_end (c : StationarySymmetricSystem E ι J)
    {ψ : ℝ × E → ι → ℝ} {T : ℝ} (h : ∀ x, ψ (T,x) = 0) (x : E) :
    c.spacetimeTestProfiles ψ (T,x) = 0 := by
  apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;> funext j
  · simp [spacetimeTestProfiles,h]
  · simp [spacetimeTestProfiles,spatialAdjoint,h,directional]

theorem spacetimeTestProfiles_inner_mass (c : StationarySymmetricSystem E ι J)
    (ψ : ℝ × E → ι → ℝ) (t : ℝ) (x : E) (u : ι → ℝ) :
    ⟪WithLp.toLp 2 u,(c.spacetimeTestProfiles ψ (t,x)).1⟫_ℝ =
      matrixPair (c.mass x) (ψ (t,x)) u := by
  simp only [PiLp.inner_apply,spacetimeTestProfiles,Real.inner_apply,matrixPair]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The mass time derivative and the spatial adjoint evaluated on a
general smooth spacetime test. -/
def fullSlabTest (c : StationarySymmetricSystem E ι J) (ψ : ℝ × E → ι → ℝ)
    (z : ℝ × E) : EuclideanSpace ℝ ι :=
  (c.spacetimeTestProfiles (spacetimeTestTimeDeriv ψ) z).1+(c.spacetimeTestProfiles ψ z).2

end
end ExtremalKerr.StationarySymmetricSystem
