import ExtremalKerr.StationarySystemNormalization
import ExtremalKerr.GalerkinSpacetimeProfiles

/-! Spatial commutation for the normalized stationary operator. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Matrix
open scoped ContDiff

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The strong spatial operator in the equation for the mass-weighted state. -/
def normalizedSpatialAction (c : StationarySymmetricSystem E ι J) (u : E → ι → ℝ)
    (x : E) (i : ι) : ℝ :=
  (∑ j, c.normalizedLower x i j*u x j) -
    ∑ a, ∑ j, c.normalizedFlux a x i j*directional (c.direction a) (fun y => u y j) x

omit [DecidableEq ι] in
private theorem directional_product_sum {A : E → ι → ℝ} {u : E → ι → ℝ}
    (hA : ∀ j, ContDiff ℝ ∞ (fun x => A x j))
    (hu : ∀ j, ContDiff ℝ ∞ (fun x => u x j)) (d x : E) :
    directional d (fun y => ∑ j, A y j*u y j) x =
      (∑ j, directional d (fun y => A y j) x*u x j) +
        ∑ j, A x j*directional d (fun y => u y j) x := by
  rw [directional_sum d Finset.univ fun j _ =>
    ((hA j).mul (hu j)).differentiable (by simp) x, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact directional_mul d ((hA j).differentiable (by simp) x) ((hu j).differentiable (by simp) x)

/-- Differentiating the normalized operator produces the same
operator on the differentiated state and a forcing involving one
derivative of a coefficient in each summand. -/
theorem directional_normalizedSpatialAction (c : StationarySymmetricSystem E ι J)
    {u : E → ι → ℝ} (hu : ∀ j, ContDiff ℝ ∞ (fun x => u x j)) (d x : E) (i : ι) :
    directional d (fun y => c.normalizedSpatialAction u y i) x =
      c.normalizedSpatialAction (fun y j => directional d (fun z => u z j) y) x i +
        ((∑ j, directional d (fun y => c.normalizedLower y i j) x*u x j) -
          ∑ a, ∑ j, directional d (fun y => c.normalizedFlux a y i j) x *
            directional (c.direction a) (fun y => u y j) x) := by
  let l (y : E) := ∑ j, c.normalizedLower y i j*u y j
  let b (a : J) (y : E) := ∑ j, c.normalizedFlux a y i j*directional (c.direction a) (fun z => u z j) y
  have hl : ContDiff ℝ ∞ l :=
    ContDiff.sum fun j _ => (c.normalizedLower_smooth i j).mul (hu j)
  have hb (a : J) : ContDiff ℝ ∞ (b a) :=
    ContDiff.sum fun j _ => (c.normalizedFlux_smooth a i j).mul (directional_smooth (hu j) (c.direction a))
  have hB : ContDiff ℝ ∞ (fun y => ∑ a, b a y) := ContDiff.sum fun a _ => hb a
  have hd : directional d (fun y => l y-∑ a, b a y) x =
      directional d l x-∑ a, directional d (b a) x := by
    unfold directional
    change fderiv ℝ (l-(fun y => ∑ a, b a y)) x d = _
    rw [fderiv_sub (hl.differentiable (by simp) x) (hB.differentiable (by simp) x), _root_.sub_apply]
    have h := directional_sum d Finset.univ (fun a _ => (hb a).differentiable (by simp) x)
    exact congrArg (fun z => _ - z) h
  have hdL := directional_product_sum (c.normalizedLower_smooth i) hu d x
  have hdB (a : J) := directional_product_sum (c.normalizedFlux_smooth a i)
    (fun j => directional_smooth (hu j) (c.direction a)) d x
  change directional d (fun y => l y-∑ a, b a y) x = _
  rw [hd]
  unfold l b
  rw [hdL]
  simp_rw [hdB,Finset.sum_add_distrib,directional_commute (hu _) d (c.direction _)]
  unfold normalizedSpatialAction
  ring

/-- A forced normalized equation gives the spatial pairing of the
symmetric system, with the force multiplied by the inverse time matrix. -/
theorem normalizedSpatialAction_energyIdentity (c : StationarySymmetricSystem E ι J)
    (u : E → ι → ℝ) {du F : ι → ℝ} (x : E)
    (h : du = c.normalizedSpatialAction u x + F) :
    matrixPair (c.normalizedSymmetricSystem.mass x) (u x) du =
      c.normalizedSymmetricSystem.spatialPair u u x +
        ∑ i, u x i*(c.inverseMass x *ᵥ F) i := by
  have hpair (A : Matrix ι ι ℝ) (v w : ι → ℝ) : matrixPair A v w = v ⬝ᵥ (A *ᵥ w) := by
    simp only [matrixPair,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]
  have hAction : c.normalizedSpatialAction u x =
      c.normalizedLower x *ᵥ u x -
        ∑ a, c.normalizedFlux a x *ᵥ (fun j => directional (c.direction a) (fun y => u y j) x) := by
    funext j
    simp only [normalizedSpatialAction,Pi.sub_apply,Finset.sum_apply,Matrix.mulVec,dotProduct]
  rw [h,hAction]
  simp only [spatialPair,hpair,normalizedSymmetricSystem,Matrix.mulVec_add,Matrix.mulVec_sub,
    Matrix.mulVec_sum,dotProduct_add,dotProduct_sub,dotProduct_sum,Matrix.mulVec_mulVec]
  rfl

end
end ExtremalKerr.StationarySymmetricSystem
