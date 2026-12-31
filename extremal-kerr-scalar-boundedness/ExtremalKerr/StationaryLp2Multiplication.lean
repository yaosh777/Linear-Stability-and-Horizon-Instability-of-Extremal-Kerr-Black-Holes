import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Bounded spatial coefficients and compact restrictions as linear maps on real square-integrable states. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory Set Filter
open scoped BoundedContinuousFunction InnerProductSpace

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E)

private theorem memLp_boundedProduct (a : E →ᵇ ℝ) (v : Lp ℝ 2 μ) :
    MemLp (fun x => a x*v x) 2 μ := by
  apply (Lp.memLp v).of_le_mul (c := ‖a‖)
    (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
  exact Eventually.of_forall fun x => by
    change ‖a x*v x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

private def lp2MultiplyLinear (a : E →ᵇ ℝ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun v := (memLp_boundedProduct μ a v).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(memLp_boundedProduct μ a (v+w)).coeFn_toLp,
      (memLp_boundedProduct μ a v).coeFn_toLp, (memLp_boundedProduct μ a w).coeFn_toLp,
      Lp.coeFn_add v w, Lp.coeFn_add ((memLp_boundedProduct μ a v).toLp _)
        ((memLp_boundedProduct μ a w).toLp _)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃,h₄,Pi.add_apply]
    exact mul_add _ _ _
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(memLp_boundedProduct μ a (c • v)).coeFn_toLp,
      (memLp_boundedProduct μ a v).coeFn_toLp, Lp.coeFn_smul c v,
      Lp.coeFn_smul c ((memLp_boundedProduct μ a v).toLp _)] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₄,Pi.smul_apply,h₂,h₃,Pi.smul_apply]
    change a x*(c*v x) = c*(a x*v x)
    ring

/-- Pointwise multiplication by a bounded continuous real function in `L²`. -/
def lp2Multiply (a : E →ᵇ ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (lp2MultiplyLinear μ a).mkContinuous ‖a‖ fun v => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_boundedProduct μ a v).coeFn_toLp] with x hx
    change ‖((memLp_boundedProduct μ a v).toLp _) x‖ ≤ ‖a‖*‖v x‖
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

theorem lp2Multiply_coeFn (a : E →ᵇ ℝ) (v : Lp ℝ 2 μ) :
    ⇑(lp2Multiply μ a v) =ᵐ[μ] fun x => a x*v x :=
  (memLp_boundedProduct μ a v).coeFn_toLp

variable {Q : Set E} (hQ : MeasurableSet Q) (hQμ : μ Q ≠ ⊤)

private def lp2CutoffLinear : (E →ᵇ ℝ) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := lp2Multiply μ f (indicatorConstLp 2 hQ hQμ (1 : ℝ))
  map_add' f g := by
    let q := indicatorConstLp 2 hQ hQμ (1 : ℝ)
    apply Lp.ext
    filter_upwards [lp2Multiply_coeFn μ (f+g) q, lp2Multiply_coeFn μ f q,
      lp2Multiply_coeFn μ g q, Lp.coeFn_add (lp2Multiply μ f q)
        (lp2Multiply μ g q)] with x h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃,BoundedContinuousFunction.add_apply,add_mul]
  map_smul' c f := by
    let q := indicatorConstLp 2 hQ hQμ (1 : ℝ)
    apply Lp.ext
    filter_upwards [lp2Multiply_coeFn μ (c • f) q, lp2Multiply_coeFn μ f q,
      Lp.coeFn_smul c (lp2Multiply μ f q)] with x h₁ h₂ h₃
    rw [RingHom.id_apply,h₁,h₃,Pi.smul_apply,h₂]
    change (c*f x)*q x = c*(f x*q x)
    exact mul_assoc _ _ _

/-- Restriction to a measurable spatial set of finite measure, extended by zero. -/
def lp2Cutoff : (E →ᵇ ℝ) →L[ℝ] Lp ℝ 2 μ :=
  (lp2CutoffLinear μ hQ hQμ).mkContinuous ‖indicatorConstLp 2 hQ hQμ (1 : ℝ)‖ fun f => by
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [lp2Multiply_coeFn μ f (indicatorConstLp 2 hQ hQμ (1 : ℝ))] with x hx
    change ‖(lp2Multiply μ f (indicatorConstLp 2 hQ hQμ (1 : ℝ))) x‖ ≤ _
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

theorem lp2Cutoff_coeFn (f : E →ᵇ ℝ) :
    ⇑(lp2Cutoff μ hQ hQμ f) =ᵐ[μ] Q.indicator f := by
  change ⇑(lp2Multiply μ f (indicatorConstLp 2 hQ hQμ (1 : ℝ))) =ᵐ[μ] _
  filter_upwards [lp2Multiply_coeFn μ f (indicatorConstLp 2 hQ hQμ (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hQ) (hμs := hQμ) (c := (1 : ℝ))]
    with x h₁ h₂
  rw [h₁,h₂]
  by_cases hx : x ∈ Q <;> simp [hx]

theorem lp2Cutoff_coeFn_of_zero_outside (f : E →ᵇ ℝ) (hf : ∀ x ∉ Q, f x = 0) :
    ⇑(lp2Cutoff μ hQ hQμ f) =ᵐ[μ] f := by
  refine (lp2Cutoff_coeFn μ hQ hQμ f).trans (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Q
  · simp [hx]
  · simp [hx,hf x hx]

variable {ι : Type*} [Fintype ι]

/-- Apply a matrix of bounded coefficients to a finite family of square-integrable states. -/
def lp2Matrix (A : ι → ι → E →ᵇ ℝ) : (ι → Lp ℝ 2 μ) →L[ℝ] (ι → Lp ℝ 2 μ) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, (lp2Multiply μ (A i j)).comp (ContinuousLinearMap.proj j)

theorem lp2Matrix_coeFn (A : ι → ι → E →ᵇ ℝ) (v : ι → Lp ℝ 2 μ) (i : ι) :
    ⇑(lp2Matrix μ A v i) =ᵐ[μ] fun x => ∑ j, A i j x*v j x := by
  simp only [lp2Matrix,ContinuousLinearMap.pi_apply,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun j => lp2Multiply_coeFn μ (A i j) (v j)] with x hx
  simp only [Finset.sum_apply, hx]

end
end ExtremalKerr.StationarySymmetricSystem
