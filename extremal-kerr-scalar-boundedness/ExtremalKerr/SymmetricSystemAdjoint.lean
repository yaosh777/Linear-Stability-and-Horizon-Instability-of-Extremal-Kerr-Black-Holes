import ExtremalKerr.SymmetricSystemEnergy

/-! The spatial formal adjoint on compactly supported test fields. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ContDiff

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype J]

/-- The spatial differential expression with the derivative on the
test field and the coefficient. -/
def spatialAdjoint (c : StationarySymmetricSystem E ι J) (v : E → ι → ℝ) (x : E) (j : ι) : ℝ :=
  (∑ i, v x i*c.lower x i j) +
    ∑ a, ∑ i, directional (c.direction a) (fun y => v y i*c.flux a y i j) x

/-- Only the test field needs compact support for the adjoint identity.
The right-hand side contains no derivatives of the state. -/
theorem integral_spatialPair_eq_adjoint [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] (c : StationarySymmetricSystem E ι J) {v u : E → ι → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (fun x => v x i)) (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i))
    (hcv : ∀ i, HasCompactSupport (fun x => v x i)) :
    (∫ x, c.spatialPair v u x ∂μ) = ∫ x, ∑ j, c.spatialAdjoint v x j*u x j ∂μ := by
  let F (a : J) (i j : ι) (x : E) := v x i*c.flux a x i j
  let G (i j : ι) (x : E) := v x i*c.lower x i j*u x j
  have hF (a : J) (i j : ι) : ContDiff ℝ ∞ (F a i j) := (hv i).mul (c.flux_smooth a i j)
  have hFc (a : J) (i j : ι) : HasCompactSupport (F a i j) := (hcv i).mul_right
  have h₀ (i j : ι) : Integrable (G i j) μ :=
    (((hv i).mul (c.lower_smooth i j)).mul (hu j)).continuous.integrable_of_hasCompactSupport
      ((hcv i).mul_right (f' := fun x => c.lower x i j)).mul_right
  have h₁ (a : J) (i j : ι) :
      Integrable (fun x => F a i j x*directional (c.direction a) (fun y => u y j) x) μ :=
    ((hF a i j).continuous.mul (directional_continuous (hu j) (c.direction a))).integrable_of_hasCompactSupport
      (hFc a i j).mul_right
  have h₂ (a : J) (i j : ι) :
      Integrable (fun x => directional (c.direction a) (F a i j) x*u x j) μ :=
    ((directional_continuous (hF a i j) (c.direction a)).mul (hu j).continuous).integrable_of_hasCompactSupport
      ((hFc a i j).fderiv_apply ℝ (c.direction a)).mul_right
  have hparts (a : J) (i j : ι) :
      (∫ x, F a i j x*directional (c.direction a) (fun y => u y j) x ∂μ) =
        -(∫ x, directional (c.direction a) (F a i j) x*u x j ∂μ) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h₂ a i j) (h₁ a i j)
      (((hF a i j).continuous.mul (hu j).continuous).integrable_of_hasCompactSupport
        (hFc a i j).mul_right) (fun x _ => (hF a i j).differentiable (by simp) x)
      (fun x _ => (hu j).differentiable (by simp) x)
  let lower (x : E) := ∑ i, ∑ j, G i j x
  let incoming (x : E) := ∑ a, ∑ i, ∑ j,
    F a i j x*directional (c.direction a) (fun y => u y j) x
  let outgoing (x : E) := ∑ a, ∑ i, ∑ j, directional (c.direction a) (F a i j) x*u x j
  have hi : c.spatialPair v u = fun x => lower x-incoming x := rfl
  have ho (x : E) : (∑ j, c.spatialAdjoint v x j*u x j) = lower x+outgoing x := by
    unfold spatialAdjoint lower outgoing G F
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hL : Integrable lower μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h₀ i j
  have hI : Integrable incoming μ :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h₁ a i j
  have hO : Integrable outgoing μ :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h₂ a i j
  simp_rw [hi,ho]
  rw [integral_sub hL hI,integral_add hL hO]
  suffices he : (∫ x, incoming x ∂μ) = -(∫ x, outgoing x ∂μ) by rw [he,sub_neg_eq_add]
  unfold incoming outgoing
  rw [integral_finsetSum _,integral_finsetSum _]
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum _,integral_finsetSum _]
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => h₁ a i j),integral_finsetSum _ (fun j _ => h₂ a i j)]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hparts a i j
    · intro i _
      exact integrable_finsetSum _ fun j _ => h₂ a i j
    · intro i _
      exact integrable_finsetSum _ fun j _ => h₁ a i j
  · intro a _
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h₂ a i j
  · intro a _
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h₁ a i j

end
end ExtremalKerr.StationarySymmetricSystem
