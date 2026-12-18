import ExtremalKerr.Signal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Integration of the finite-time energy inequality. No uniform
future-time energy estimate is used in the Laplace inversion. -/

namespace ExtremalKerr
noncomputable section
open Real Set
attribute [local instance] positivePeriod

/-- E can be a sum of energies after commutation. The derivative
inequality is needed only for positive times. -/
structure EnergyInequality (E : ℝ → ℝ) (γ : ℝ) : Prop where
  initial : 0 ≤ E 0
  cont : ContinuousOn E (Ici 0)
  diff : ∀ t, 0 < t → DifferentiableAt ℝ E t
  inequality : ∀ t, 0 < t → deriv E t ≤ 2*γ * E t

variable {E : ℝ → ℝ} {γ M : ℝ} {F : Field}

theorem EnergyInequality.comparison (h : EnergyInequality E γ)
    (t : ℝ) (ht : 0 ≤ t) : E t ≤ E 0 * exp (2*γ*t) := by
  let D := fun s => exp (-(2*γ)*s) * E s
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt D
      (exp (-(2*γ)*s) * (deriv E s - 2*γ*E s)) s := by
    have hp := ((hasDerivAt_const_mul (x := s) (-(2*γ))).exp).mul (h.diff s hs).hasDerivAt
    convert hp using 1
    ring
  have hc : ContinuousOn D (Ici 0) :=
    (continuous_const.mul continuous_id').rexp.continuousOn.mul h.cont
  have hm : AntitoneOn D (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc
    · rw [interior_Ici]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hd s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (h.inequality s hs))
  have he := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  unfold D at he
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_zero,Real.exp_zero,one_mul,
    mul_comm] at he
  exact he

/-- A slice Sobolev bound with constants allowed to depend on the point. -/
def SliceControl (M : ℝ) (F : Field) (E : ℝ → ℝ) : Prop :=
  ∀ r, M < r → ∀ θ ∈ Icc 0 π, ∃ A : ℝ, 0 ≤ A ∧
    ∀ t, 0 ≤ t → ‖F t r θ‖ ^ 2 ≤ A * E t

theorem EnergyInequality.growth (h : EnergyInequality E γ)
    (hc : SliceControl M F E) : Growth M γ F := by
  intro r hr θ hθ
  obtain ⟨A,hA,hs⟩ := hc r hr θ hθ
  refine ⟨√(A * E 0),sqrt_nonneg _,fun t ht => ?_⟩
  have he : (exp (γ*t))^2 = exp (2*γ*t) := by
    rw [sq, ← Real.exp_add, show γ*t+γ*t = 2*γ*t by ring]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hA h.initial),he,mul_assoc]
  exact (hs t ht).trans (mul_le_mul_of_nonneg_left (h.comparison t ht) hA)

/-- Applied to a difference energy this gives uniqueness from zero data.
The estimate for the difference energy itself must be established separately. -/
theorem EnergyInequality.zero_field (h : EnergyInequality E γ)
    (hc : SliceControl M F E) (h0 : E 0 = 0) {r t θ : ℝ}
    (hr : M < r) (ht : 0 ≤ t) (hθ : θ ∈ Icc 0 π) : F t r θ = 0 := by
  obtain ⟨A,hA,hf⟩ := hc r hr θ hθ
  have hu := (hf t ht).trans (mul_le_mul_of_nonneg_left (h.comparison t ht) hA)
  rw [h0,zero_mul,mul_zero] at hu
  exact norm_eq_zero.mp (by nlinarith)

end
end ExtremalKerr

