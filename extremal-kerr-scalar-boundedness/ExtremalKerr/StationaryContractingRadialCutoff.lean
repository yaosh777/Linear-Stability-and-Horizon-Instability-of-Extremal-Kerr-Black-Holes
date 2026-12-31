import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A smooth nonnegative weight for finite propagation in the radial variable. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Set
open scoped ContDiff

/-- A smooth weight positive in the interior of a shrinking radial interval. -/
def contractingRadialCutoff (R v t r : ℝ) : ℝ :=
  Real.smoothTransition (R-v*t-r)*Real.smoothTransition (R-v*t+r)

theorem contractingRadialCutoff_smooth (R v : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => contractingRadialCutoff R v z.1 z.2) := by
  unfold contractingRadialCutoff
  fun_prop

theorem contractingRadialCutoff_nonnegative (R v t r : ℝ) :
    0 ≤ contractingRadialCutoff R v t r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem contractingRadialCutoff_positive_iff (R v t r : ℝ) :
    0 < contractingRadialCutoff R v t r ↔ |r| < R-v*t := by
  constructor
  · intro h
    apply abs_lt.mpr
    constructor
    · by_contra! hbad
      apply h.ne'
      unfold contractingRadialCutoff
      rw [Real.smoothTransition.zero_of_nonpos (show R-v*t+r ≤ 0 by linarith),mul_zero]
    · by_contra! hbad
      apply h.ne'
      unfold contractingRadialCutoff
      rw [Real.smoothTransition.zero_of_nonpos (show R-v*t-r ≤ 0 by linarith),zero_mul]
  · intro h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
      (Real.smoothTransition.pos_of_pos (by linarith))

theorem contractingRadialCutoff_zero_of_le_abs {R v t r : ℝ} (h : R-v*t ≤ |r|) :
    contractingRadialCutoff R v t r = 0 :=
  le_antisymm (le_of_not_gt fun hpos => not_lt_of_ge h
    ((contractingRadialCutoff_positive_iff R v t r).mp hpos))
    (contractingRadialCutoff_nonnegative R v t r)

/-- The time loss of the weight dominates the boundary flux at radial speed
at most `v`. -/
theorem contractingRadialCutoff_deriv_le (R : ℝ) {v : ℝ} (hv : 0 ≤ v) (t r : ℝ) :
    deriv (fun s => contractingRadialCutoff R v s r) t +
      v*|deriv (contractingRadialCutoff R v t) r| ≤ 0 := by
  let κ := Real.smoothTransition
  let A := deriv κ (R-v*t-r)*κ (R-v*t+r)
  let B := κ (R-v*t-r)*deriv κ (R-v*t+r)
  have hκ : Differentiable ℝ κ :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hκ₀ (x : ℝ) : 0 ≤ deriv κ x := Real.smoothTransition.monotone.deriv_nonneg
  have hA : 0 ≤ A := mul_nonneg (hκ₀ _) (Real.smoothTransition.nonneg _)
  have hB : 0 ≤ B := mul_nonneg (Real.smoothTransition.nonneg _) (hκ₀ _)
  have hLin : HasDerivAt (fun s : ℝ => R-v*s) (-v) t := by
    simpa only [neg_mul,sub_eq_add_neg] using (hasDerivAt_const_mul (x := t) (-v)).const_add R
  have hP : HasDerivAt (fun s : ℝ => R-v*s-r) (-v) t := hLin.sub_const r
  have hQ : HasDerivAt (fun s : ℝ => R-v*s+r) (-v) t := hLin.add_const r
  have hTime : deriv (fun s => contractingRadialCutoff R v s r) t = -v*(A+B) := by
    have h := (((hκ _).hasDerivAt.comp t hP).mul ((hκ _).hasDerivAt.comp t hQ)).deriv
    unfold contractingRadialCutoff
    change deriv (fun s : ℝ => κ (R-v*s-r)*κ (R-v*s+r)) t = _
    change deriv (fun s : ℝ => κ (R-v*s-r)*κ (R-v*s+r)) t =
      deriv κ (R-v*t-r) * -v * κ (R-v*t+r) + κ (R-v*t-r) * (deriv κ (R-v*t+r) * -v) at h
    rw [h]
    unfold A B
    ring
  have hP' : HasDerivAt (fun s : ℝ => R-v*t-s) (-1) r := by
    simpa only [sub_eq_add_neg,Pi.neg_apply,id_eq] using ((hasDerivAt_id r).neg).const_add (R-v*t)
  have hQ' : HasDerivAt (fun s : ℝ => R-v*t+s) 1 r := (hasDerivAt_id r).const_add (R-v*t)
  have hSpace : deriv (contractingRadialCutoff R v t) r = B-A := by
    have h := (((hκ _).hasDerivAt.comp r hP').mul ((hκ _).hasDerivAt.comp r hQ')).deriv
    change deriv (fun s : ℝ => κ (R-v*t-s)*κ (R-v*t+s)) r = _
    change deriv (fun s : ℝ => κ (R-v*t-s)*κ (R-v*t+s)) r =
      deriv κ (R-v*t-r) * (-1) * κ (R-v*t+r) + κ (R-v*t-r) * (deriv κ (R-v*t+r) * 1) at h
    rw [h]
    unfold A B
    ring
  have hAbs : |B-A| ≤ A+B := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [hTime,hSpace]
  have hv' := mul_le_mul_of_nonneg_left hAbs hv
  linarith

/-- Multiplying a state by the contracting cutoff adds a nonpositive
term to its energy production whenever the radial flux is bounded by the speed
times the energy density. -/
theorem contractingRadialCutoff_work_nonpos (R : ℝ) {v e f : ℝ} (hv : 0 ≤ v)
    (he : 0 ≤ e) (hf : |f| ≤ v*e) (t r : ℝ) :
    contractingRadialCutoff R v t r *
      (deriv (fun s => contractingRadialCutoff R v s r) t*e +
        deriv (contractingRadialCutoff R v t) r*f) ≤ 0 := by
  let a := deriv (fun s => contractingRadialCutoff R v s r) t
  let b := deriv (contractingRadialCutoff R v t) r
  have hD : a+v*|b| ≤ 0 := contractingRadialCutoff_deriv_le R hv t r
  have hBF : b*f ≤ |b| * (v*e) := by
    calc
      _ ≤ |b*f| := le_abs_self _
      _ = |b| * |f| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (abs_nonneg _)
  change contractingRadialCutoff R v t r*(a*e+b*f) ≤ 0
  refine mul_nonpos_of_nonneg_of_nonpos (contractingRadialCutoff_nonnegative R v t r) ?_
  calc
    _ ≤ a*e+|b| * (v*e) := add_le_add_right hBF _
    _ = (a+v*|b|)*e := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD he

end
end ExtremalKerr.StationarySymmetricSystem
