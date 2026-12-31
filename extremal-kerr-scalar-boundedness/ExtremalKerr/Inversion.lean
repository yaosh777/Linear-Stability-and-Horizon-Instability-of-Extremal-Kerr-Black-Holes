import ExtremalKerr.Response
import ExtremalKerr.Synthesis

/-!
# From a resolved frequency response to the uniform field estimate

The analytic input is explicit: a finite-time estimate, an axial energy
estimate, a pointwise frequency estimate and identification of the
retarded inverse. This file proves their consequence for the full field.
-/

namespace ExtremalKerr
noncomputable section
open Real MeasureTheory Set

def dFactor (x : ℝ) : ℝ := x + 2 + 2/x

theorem radial_weight {M r : ℝ} (hM : 0 < M) (hr : M < r) :
    M * √(r/M-1) * √(dFactor (r/M-1)) = √(r^2+M^2) := by
  have hx : 0 < r/M - 1 := sub_pos.mpr ((one_lt_div hM).mpr hr)
  have hroot (a : ℝ) : M * √a = √(M^2*a) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM.le]
  rw [mul_assoc, ← Real.sqrt_mul hx.le, hroot]
  congr 1
  rw [dFactor, mul_add (r/M-1) _ (2/(r/M-1)), mul_div_cancel₀ _ hx.ne']
  field_simp
  ring

def InitialBudget (A : ℤ → ℝ) (N : ℝ) : Prop :=
  0 ≤ N ∧ (∀ m, 0 ≤ A m) ∧
    ∀ s : Finset ℤ, ∑ m ∈ s, (1+(m:ℝ)^2) * A m ^ 2 ≤ N^2

theorem InitialBudget.scaled {A : ℤ → ℝ} {N : ℝ} (h : InitialBudget A N) :
    SquareBudget (fun m => scale m * A m) (√2 * N) := by
  refine ⟨mul_nonneg (sqrt_nonneg _) h.1,
    fun m => mul_nonneg (scale_pos m).le (h.2.1 m), ?_⟩
  intro s
  calc
    _ ≤ ∑ m ∈ s, 2 * ((1+(m:ℝ)^2) * A m ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (scale_sq_le i) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (h.2.2 s) (by norm_num)

theorem initial_sum {A : ℤ → ℝ} {N : ℝ} (h : InitialBudget A N) :
    Summable A ∧ (∑' m, A m) ≤ l2size early * (√2 * N) := by
  have hh := weighted_sum early_nonneg early_sq_summable h.scaled
  have he : (fun m => early m * (scale m * A m)) = A := by
    funext m
    rw [early, ← mul_assoc, one_div, inv_mul_cancel₀ (scale_pos m).ne', one_mul]
  rwa [he] at hh

/-- The input W includes the inverse phase, the Fourier normalization
and the factor M√D. Thus the physical prefactor is 1/√(r²+M²).
Values at the two exceptional frequencies are immaterial. -/
structure Resolved (M : ℝ) (F : Field) (A E : ℤ → ℝ)
    (W : ℤ → Point M → ℝ → ℂ) (U : ℤ → Point M → ℂ) : Prop where
  initial : ∀ m (x : Point M), M < x.r → x.r * ‖U m x‖ ≤ A m
  meas : ∀ m (x : Point M), M < x.r → AEStronglyMeasurable (W m x)
  response : ∀ m (x : Point M), M < x.r →
    ∀ᵐ ω : ℝ, ‖W m x ω‖ ≤ E m * contourWeight m 0 ω
  identify : ∀ m (x : Point M), M < x.r →
    coeff (ringAt F x) m = U m x + (√(x.r^2 + M^2))⁻¹ • (∫ ω, W m x ω)

variable {M N₀ N : ℝ} {F : Field} {A E : ℤ → ℝ}
  {W : ℤ → Point M → ℝ → ℂ} {U : ℤ → Point M → ℂ}

theorem Resolved.individual (h : Resolved M F A E W U)
    (hM : 0 < M) (hE : SquareBudget E N) (m : ℤ) (x : Point M) (hx : M < x.r) :
    sizeAt F m x ≤ A m + inversionCost * (late m * E m) := by
  have hi := horizontal_integral (hE.2.1 m) (h.meas m x hx) (h.response m x hx)
  have hr := hM.trans hx
  have hR : x.r ≤ √(x.r^2 + M^2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hq : x.r * (√(x.r^2 + M^2))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (hr.trans_le hR)]
    exact hR
  unfold sizeAt
  rw [h.identify m x hx]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le)
  rw [mul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
  apply add_le_add (h.initial m x hx)
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans
    ((norm_integral_le_integral_norm _).trans hi.2)

def inversionBound (N₀ N : ℝ) : ℝ :=
  l2size early * (√2 * N₀) + inversionCost * (l2size late * N)

theorem Resolved.absolute (h : Resolved M F A E W U)
    (hM : 0 < M) (hreg : RegularTrace M F)
    (hA : InitialBudget A N₀) (hE : SquareBudget E N) :
    AbsoluteBound M F (inversionBound N₀ N) := by
  have ha := initial_sum hA
  have he := weighted_sum late_nonneg late_sq_summable hE
  have hs := he.1.mul_left inversionCost
  apply synthesize hM hreg (ha.1.add hs) _ (h.individual hM hE)
  rw [ha.1.tsum_add hs, tsum_mul_left]
  exact add_le_add ha.2 (mul_le_mul_of_nonneg_left he.2 inversionCost_nonneg)

/-- The set of observed absolute values in the question. -/
def exteriorValues (M δ : ℝ) (F : Field) : Set ℝ :=
  {v | ∃ τ r θ φ, 0 ≤ τ ∧ M+δ ≤ r ∧ θ ∈ Icc 0 π ∧ v = ‖F τ r θ φ‖}

theorem AbsoluteBound.supremum {B δ : ℝ} (h : AbsoluteBound M F B)
    (hM : 0 < M) (hδ : 0 < δ) :
    BddAbove (exteriorValues M δ F) ∧ sSup (exteriorValues M δ F) ≤ B / (M+δ) := by
  have hne : (exteriorValues M δ F).Nonempty :=
    ⟨_,0,M+δ,0,0,le_rfl,le_rfl,⟨le_rfl,Real.pi_pos.le⟩,rfl⟩
  have hu : B / (M+δ) ∈ upperBounds (exteriorValues M δ F) := by
    rintro _ ⟨τ,r,θ,φ,hτ,hr,hθ,rfl⟩
    exact h.exterior hM hδ hτ hr hθ φ
  exact ⟨⟨_,hu⟩,csSup_le hne hu⟩

theorem exterior_of_resolved (h : Resolved M F A E W U)
    (hM : 0 < M) (hreg : RegularTrace M F)
    (hA : InitialBudget A N₀) (hE : SquareBudget E N) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove (exteriorValues M δ F) ∧
      sSup (exteriorValues M δ F) ≤ inversionBound N₀ N / (M+δ) :=
  (h.absolute hM hreg hA hE).supremum hM hδ

end
end ExtremalKerr

