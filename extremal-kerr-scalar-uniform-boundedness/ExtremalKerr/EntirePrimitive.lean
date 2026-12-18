import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Straight-segment primitives and the estimate needed for entire Picard iteration. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set MeasureTheory Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

def segment (o z : ℂ) (t : ℝ) := o + (t:ℂ)*(z-o)

theorem segment_deriv (o z : ℂ) (t : ℝ) : HasDerivAt (segment o z) (z-o) t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z-o)
  rw [ofRealCLM_apply,ofReal_one,one_mul] at h
  exact h.const_add o

@[simp] theorem segment_zero (o z : ℂ) : segment o z 0 = o := by simp [segment]
@[simp] theorem segment_one (o z : ℂ) : segment o z 1 = z := by simp [segment]

theorem segment_norm (o z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖segment o z t-o‖ = t*‖z-o‖ := by
  simp [segment,abs_of_nonneg ht]

def primitive (o : ℂ) (g : ℂ → F) (z : ℂ) : F :=
  ∫ t in (0:ℝ)..1, (z-o) • g (segment o z t)

@[simp] theorem primitive_zero (o : ℂ) (g : ℂ → F) : primitive o g o = 0 := by
  simp [primitive]

theorem primitive_deriv [CompleteSpace F] {g : ℂ → F} (hg : Differentiable ℂ g) (o z : ℂ) :
    HasDerivAt (primitive o g) (g z) z := by
  obtain ⟨G,hG₀,hG⟩ := hg.isExactOn_univ.with_val_at o (0:F)
  have hEq (w : ℂ) : primitive o g w = G w := by
    have hD (t : ℝ) : HasDerivAt (G ∘ segment o w) ((w-o) • g (segment o w t)) t :=
      (hG _ (mem_univ _)).scomp t (segment_deriv o w t)
    unfold primitive
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
      (((hg.continuous.comp (by unfold segment; fun_prop)).const_smul _).intervalIntegrable _ _)]
    simp [hG₀]
  exact (hG _ (mem_univ _)).congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)

theorem primitive_bound {o z : ℂ} {g : ℂ → F}
    {R B : ℝ} (hz : z ∈ closedBall o R) (n : ℕ)
    (h : ∀ w ∈ closedBall o R, ‖g w‖ ≤ B*‖w-o‖^n) :
    ‖primitive o g z‖ ≤ B*‖z-o‖^(n+1)/((n:ℝ)+1) := by
  let C := B*‖z-o‖^(n+1)
  have hloc : Continuous (fun t : ℝ => C*t^n) := by fun_prop
  have hdom : ∀ t ∈ Ioc (0:ℝ) 1, ‖(z-o) • g (segment o z t)‖ ≤ C*t^n := by
    intro t ht
    have hs : segment o z t ∈ closedBall o R := by
      rw [mem_closedBall,dist_eq_norm,segment_norm o z ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
        (by simpa only [mem_closedBall,dist_eq_norm] using hz)
    rw [norm_smul]
    apply (mul_le_mul_of_nonneg_left (h _ hs) (norm_nonneg _)).trans_eq
    rw [segment_norm o z ht.1.le,mul_pow]
    unfold C
    rw [pow_succ]
    ring
  unfold primitive
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hdom) (hloc.intervalIntegrable 0 1)).trans_eq
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp [C,div_eq_mul_inv]

end
end ExtremalKerr.Radial.Entire
