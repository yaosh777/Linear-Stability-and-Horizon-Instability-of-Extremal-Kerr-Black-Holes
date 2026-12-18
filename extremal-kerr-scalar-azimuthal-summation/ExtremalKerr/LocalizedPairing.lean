import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! Recovering a pointwise bound on a continuous function from its spatial tests. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology

/-- Nonnegative compactly supported tests recover the norm at any point
where arbitrarily small balls have positive measure. -/
theorem norm_le_of_local_test_integrals {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {s : Set ℝ} (hs : IsOpen s) {x : ℝ} (hx : x ∈ s)
    (hμ : ∀ {r : ℝ}, 0 < r → 0 < μ (ball x r)) {f : ℝ → ℂ} (hf : Continuous f)
    {B : ℝ}
    (h : ∀ ρ : ℝ → ℝ, Continuous ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) →
      tsupport ρ ⊆ s → ‖∫ y, (ρ y:ℂ)*f y ∂μ‖ ≤ B*(∫ y, ρ y ∂μ)) :
    ‖f x‖ ≤ B := by
  by_contra! hB
  let ε := (‖f x‖-B)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hB)
  let N := s ∩ {y | ‖f y-f x‖ < ε}
  have hN : IsOpen N := hs.inter
    (isOpen_lt (hf.sub continuous_const).norm continuous_const)
  have hxN : x ∈ N := by
    refine ⟨hx,?_⟩
    change ‖f x-f x‖ < ε
    simpa only [sub_self,norm_zero] using hε
  obtain ⟨r,hr,hrN⟩ := Metric.isOpen_iff.mp hN x hxN
  let ρ := fun y : ℝ => max 0 (r/2-dist y x)
  have hρ : Continuous ρ := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hρ₀ (y : ℝ) : 0 ≤ ρ y := le_max_left _ _
  have hSupp : Function.support ρ = ball x (r/2) := by
    ext y
    change max 0 (r/2-dist y x) ≠ 0 ↔ dist y x < r/2
    refine ⟨fun hny => lt_of_not_ge fun hy => hny (max_eq_left (sub_nonpos.mpr hy)),?_⟩
    exact fun hy => (lt_max_of_lt_right (sub_pos.mpr hy)).ne'
  have hClosed : tsupport ρ ⊆ closedBall x (r/2) := by
    apply closure_minimal _ isClosed_closedBall
    rw [hSupp]
    exact ball_subset_closedBall
  have hInside : tsupport ρ ⊆ N :=
    hClosed.trans ((closedBall_subset_ball (half_lt_self hr)).trans hrN)
  have hρc : HasCompactSupport ρ :=
    (isCompact_closedBall x (r/2)).of_isClosed_subset isClosed_closure hClosed
  have hi : Integrable ρ μ := hρ.integrable_of_hasCompactSupport hρc
  have hp : 0 < ∫ y, ρ y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hρ₀ hi).mpr
    rw [hSupp]
    exact hμ (half_pos hr)
  have hc : HasCompactSupport (fun y => (ρ y:ℂ)) := by
    have hsupp : Function.support (fun y => (ρ y:ℂ)) = Function.support ρ := by
      ext y
      change (↑(ρ y):ℂ) ≠ 0 ↔ ρ y ≠ 0
      exact not_congr Complex.ofReal_eq_zero
    rw [HasCompactSupport,tsupport,hsupp]
    exact hρc
  have hfc : Continuous (fun y => (ρ y:ℂ)) := Complex.continuous_ofReal.comp hρ
  have hfI : Integrable (fun y => (ρ y:ℂ)*f y) μ :=
    (hfc.mul hf).integrable_of_hasCompactSupport (hc.mul_right)
  have heI : Integrable (fun y => (ρ y:ℂ)*(f x-f y)) μ :=
    (hfc.mul (continuous_const.sub hf)).integrable_of_hasCompactSupport (hc.mul_right)
  have he : ‖∫ y, (ρ y:ℂ)*(f x-f y) ∂μ‖ ≤ ε*(∫ y, ρ y ∂μ) := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul ε)
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hρ₀ y),mul_comm ε]
    by_cases hy : ρ y = 0
    · simp [hy]
    have hyN := hInside (subset_closure (show y ∈ Function.support ρ from hy))
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hyN.2.le (hρ₀ y)
  have hEq : (∫ y, (ρ y:ℂ)*f y ∂μ)+(∫ y, (ρ y:ℂ)*(f x-f y) ∂μ) =
      ∫ y, (ρ y:ℂ)*f x ∂μ := by
    rw [← integral_add hfI heI]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  have hA : ‖∫ y, (ρ y:ℂ)*f x ∂μ‖ = (∫ y, ρ y ∂μ)*‖f x‖ := by
    rw [integral_mul_const,integral_complex_ofReal,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hp.le]
  have hSum : (∫ y, ρ y ∂μ)*‖f x‖ ≤ (B+ε)*(∫ y, ρ y ∂μ) := by
    rw [← hA,← hEq]
    exact (norm_add_le _ _).trans ((add_le_add (h ρ hρ hρc hρ₀
      (hInside.trans inter_subset_left)) he).trans_eq (add_mul _ _ _).symm)
  have hX := le_of_mul_le_mul_left (hSum.trans_eq (mul_comm _ _)) hp
  dsimp only [ε] at hX
  linarith

end
end ExtremalKerr

