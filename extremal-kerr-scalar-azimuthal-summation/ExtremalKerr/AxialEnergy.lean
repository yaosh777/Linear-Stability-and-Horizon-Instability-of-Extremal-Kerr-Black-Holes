import ExtremalKerr.Azimuthal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Axial Parseval identity with auxiliary variables

X may carry radius, polar angle, time and a discrete index for components
of an axially invariant Sobolev norm. The azimuthal coefficients are
defined by integration, not by choosing a spectral decomposition.
-/

namespace ExtremalKerr
noncomputable section
attribute [local instance] positivePeriod
open Real MeasureTheory

variable {X : Type*} [MeasurableSpace X]

def axialDensity (J : X → RingField) (m : ℤ) (x : X) := ‖coeff (J x) m‖ ^ 2
def axialSize (μ : Measure X) (J : X → RingField) (m : ℤ) :=
  √(∫ x, axialDensity J m x ∂μ)
def fullSize (μ : Measure X) (J : X → RingField) :=
  √(∫ x, meanSquare (J x) ∂μ)

structure FiniteEnergy (μ : Measure X) (J : X → RingField) : Prop where
  meas : AEStronglyMeasurable J μ
  energy : Integrable (fun x => meanSquare (J x)) μ

variable {μ : Measure X} {J : X → RingField}

theorem finite_parseval_le (f : RingField) (s : Finset ℤ) :
    ∑ m ∈ s, ‖coeff f m‖ ^ 2 ≤ meanSquare f :=
  ((ring_parseval f).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq
    (ring_parseval f).tsum_eq

theorem meanSquare_nonneg (f : RingField) : 0 ≤ meanSquare f := by
  simpa using finite_parseval_le f ∅

theorem FiniteEnergy.mode_int (h : FiniteEnergy μ J) (m : ℤ) :
    Integrable (axialDensity J m) μ := by
  have hc : Continuous (fun f : RingField => ‖coeff f m‖ ^ 2) :=
    (coeff_lipschitz m).continuous.norm.pow 2
  apply h.energy.mono' (hc.comp_aestronglyMeasurable h.meas)
  filter_upwards with x
  change ‖‖coeff (J x) m‖ ^ 2‖ ≤ meanSquare (J x)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa using finite_parseval_le (J x) {m}

theorem axialSize_sq (μ : Measure X) (J : X → RingField) (m : ℤ) :
    axialSize μ J m ^ 2 = ∫ x, axialDensity J m x ∂μ :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem fullSize_sq (μ : Measure X) (J : X → RingField) :
    fullSize μ J ^ 2 = ∫ x, meanSquare (J x) ∂μ :=
  Real.sq_sqrt (integral_nonneg (fun _ => meanSquare_nonneg _))

theorem FiniteEnergy.budget (h : FiniteEnergy μ J) :
    SquareBudget (axialSize μ J) (fullSize μ J) := by
  refine ⟨sqrt_nonneg _, fun _ => sqrt_nonneg _, ?_⟩
  intro s
  simp_rw [axialSize_sq, fullSize_sq]
  rw [← integral_finsetSum s (fun i _ => h.mode_int i)]
  exact integral_mono (integrable_finsetSum s (fun i _ => h.mode_int i))
    h.energy (fun x => finite_parseval_le (J x) s)

theorem FiniteEnergy.parseval (h : FiniteEnergy μ J) :
    HasSum (fun m => axialSize μ J m ^ 2) (fullSize μ J ^ 2) := by
  have hs : Summable (fun m => axialSize μ J m ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) h.budget.2.2
  have hi : Summable (fun m => ∫ x, ‖axialDensity J m x‖ ∂μ) := by
    simpa only [axialSize_sq,axialDensity,Real.norm_eq_abs,abs_pow,abs_norm] using hs
  have hh := hasSum_integral_of_summable_integral_norm h.mode_int hi
  have he (x : X) : (∑' m, axialDensity J m x) = meanSquare (J x) :=
    (ring_parseval _).tsum_eq
  simp_rw [he] at hh
  simpa only [axialSize_sq, fullSize_sq] using hh

theorem SquareBudget.const_mul {E : ℤ → ℝ} {N K : ℝ}
    (h : SquareBudget E N) (hK : 0 ≤ K) :
    SquareBudget (fun m => K * E m) (K*N) := by
  refine ⟨mul_nonneg hK h.1,fun m => mul_nonneg hK (h.2.1 m),?_⟩
  intro s
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.2.2 s) (sq_nonneg _)

end
end ExtremalKerr

