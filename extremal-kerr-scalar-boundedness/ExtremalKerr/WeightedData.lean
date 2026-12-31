import ExtremalKerr.JetReduction

/-!
# The weighted initial-data sum in the quantitative bound

The family D can contain components of an initial Sobolev norm, and
Dφ is its azimuthal derivative. One commutation supplies the m² weight.
The estimates on each projected short-time solution and on the source
norm are separate PDE problems.
-/

namespace ExtremalKerr
noncomputable section
open Real MeasureTheory Set
attribute [local instance] positivePeriod

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {D Dφ : X → RingField}

def commutedSize (μ : Measure X) (D Dφ : X → RingField) :=
  √(fullSize μ D ^ 2 + fullSize μ Dφ ^ 2)

theorem axial_derivative_sq (h : ∀ᵐ x ∂μ, AzDerivative (D x) (Dφ x))
    (m : ℤ) (hm : m ≠ 0) :
    axialSize μ Dφ m ^ 2 = (m:ℝ)^2 * axialSize μ D m ^ 2 := by
  rw [axialSize_sq, axialSize_sq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  unfold axialDensity
  rw [hx.coeff_mul hm, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow, sq_abs]

theorem FiniteEnergy.commuted_budget (hf : FiniteEnergy μ D) (hg : FiniteEnergy μ Dφ)
    (h : ∀ᵐ x ∂μ, AzDerivative (D x) (Dφ x)) :
    InitialBudget (axialSize μ D) (commutedSize μ D Dφ) := by
  refine ⟨sqrt_nonneg _, hf.budget.2.1, ?_⟩
  intro S
  rw [commutedSize, Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (add_le_add (hf.budget.2.2 S) (hg.budget.2.2 S))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  rw [add_mul, one_mul]
  by_cases hm : m = 0
  · subst m
    simpa using sq_nonneg (axialSize μ Dφ 0)
  · rw [axial_derivative_sq h m hm]

theorem InitialBudget.const_mul {A : ℤ → ℝ} {N K : ℝ}
    (h : InitialBudget A N) (hK : 0 ≤ K) :
    InitialBudget (fun m => K * A m) (K*N) := by
  refine ⟨mul_nonneg hK h.1, fun m => mul_nonneg hK (h.2.1 m), ?_⟩
  intro S
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.2.2 S) (sq_nonneg K))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [mul_pow,mul_left_comm]

variable {M R₀ v γ b t₀ K C : ℝ} {χ : ℝ → ℂ} {F G H : Field}
  {J : Fin 7 → Field} {E : ℝ → ℝ}

/-- A short-time estimate using only the uncommuted data components. -/
def EarlyBound (M b K : ℝ) (F : Field) (μ : Measure X) (D : X → RingField) : Prop :=
  ∀ m (x : Point M), x.τ ≤ b → sizeAt F m x ≤ K * axialSize μ D m

theorem EarlyBound.cut (h : EarlyBound M b K F μ D) (hM : 0 < M) (hK : 0 ≤ K)
    (hc : Switch χ b) (m : ℤ) (x : Point M) :
    x.r * ‖shortPart F χ m x‖ ≤ K * axialSize μ D m := by
  rcases le_total x.τ b with ht|ht
  · rw [shortPart,norm_mul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (hc.remainder _)) (hM.le.trans x.outside)).trans
      (h m x ht)
  · simpa [shortPart,hc.after _ ht] using
      (mul_nonneg hK (sqrt_nonneg _) : 0 ≤ K * axialSize μ D m)

def sourceSize (M R₀ v b : ℝ) (J : Fin 7 → Field) :=
  fullSize (cylinderMeasure M b (outerRadius M R₀ v b)) (weightedComponents J)

/-- The constant for each projected mode is independent of the angular
truncation. We also control the sum of the spacetime suprema. -/
theorem weighted_scalar_estimate (hM : 0 < M)
    (h : CauchyEstimates M R₀ v γ b χ F G H J E)
    (hf : FiniteEnergy μ D) (hg : FiniteEnergy μ Dφ)
    (hp : ∀ᵐ x ∂μ, AzDerivative (D x) (Dφ x))
    (hK : 0 ≤ K) (hshort : EarlyBound M b K F μ D)
    (hC : 0 ≤ C) (hs : RegularResponse M t₀ J (sourceCost M R₀ v b C J)) :
    AbsoluteBound M F (inversionBound (K * commutedSize μ D Dφ) (C * sourceSize M R₀ v b J)) ∧
    ∀ m, modeSup M F m ≤ K * axialSize μ D m +
      inversionCost * (late m * sourceCost M R₀ v b C J m) := by
  have hgr := h.energy.growth h.slices.control
  have hi := ((h.regular_test hM (h.spatial.regular_transform h) hs).imaginary hM).continuation
    hM h.switch h.cont hgr
  have hj := component_energy M b (outerRadius M R₀ v b) h.components.continuous
  obtain ⟨W,hw⟩ := hi.to_input hM h.switch h.cont hgr (hshort.cut hM hK h.switch)
  have ha := (hf.commuted_budget hg hp).const_mul hK
  have hb := hj.budget.const_mul hC
  refine ⟨hw.resolve.absolute hM (h.cont.trace M) ha hb, ?_⟩
  intro m
  exact ciSup_le (extend_by_trace (h.cont.trace M) (hw.resolve.individual hM hb m))

end
end ExtremalKerr

