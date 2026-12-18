import ExtremalKerr.BarrierLogKernel
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The forbidden interval and the two oscillatory regions of the real scalar profile. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

theorem negative_profile_strictMono {A b C : ℝ} (hA : 0 < A) (hC : C < 0) :
    StrictMono (expProfile A b C) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(exp_profile_deriv A b C y).deriv,expSlope]
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos hC (Real.exp_pos _)).trans
    (mul_pos hA (Real.exp_pos _)))

theorem negative_profile_level {A b C : ℝ} (hA : 0 < A) (hC : C < 0) (u : ℝ) :
    ∃ y, expProfile A b C y = u := by
  let d := Real.sqrt ((u-b)^2-4*A*C)
  have hgap : 0 < -4*A*C := mul_pos_of_neg_of_neg (by linarith) hC
  have hdisc : 0 < (u-b)^2-4*A*C := by linarith [sq_nonneg (u-b)]
  have hd : d^2 = (u-b)^2-4*A*C := Real.sq_sqrt hdisc.le
  have hd' : 0 < d := Real.sqrt_pos.mpr hdisc
  have habs : |u-b| < d := by
    have h := sq_lt_sq.mp (show (u-b)^2 < d^2 by linarith)
    rwa [abs_of_pos hd'] at h
  let x := (u-b+d)/(2*A)
  have hx : 0 < x := div_pos (by linarith [(neg_le_abs (u-b)).trans_lt habs]) (by positivity)
  have hquad : A*x^2+(b-u)*x+C = 0 := by
    dsimp only [x]
    field_simp [hA.ne']
    linear_combination hd
  refine ⟨Real.log x,?_⟩
  unfold expProfile
  rw [Real.exp_neg,Real.exp_log hx]
  apply eq_of_sub_eq_zero
  field_simp [hx.ne']
  linear_combination hquad

theorem positive_profile_cosh {A b C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    let k := Real.sqrt (A*C)
    let y₀ := Real.log (k/A)
    ∀ y, expProfile A b C y = b+2*k*Real.cosh (y-y₀) := by
  dsimp only
  let k := Real.sqrt (A*C)
  let y₀ := Real.log (k/A)
  have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos hA hC)
  have hk₂ : k^2 = A*C := Real.sq_sqrt (mul_nonneg hA.le hC.le)
  have hy₀ : Real.exp y₀ = k/A := Real.exp_log (div_pos hk hA)
  have h₁ : A*Real.exp y₀ = k := by rw [hy₀]; field_simp
  have h₂ : C*Real.exp (-y₀) = k := by
    rw [Real.exp_neg,hy₀,inv_div]
    apply (mul_right_cancel₀ hk.ne')
    rw [mul_assoc,div_mul_cancel₀ _ hk.ne',← sq,hk₂,mul_comm]
  intro y
  change expProfile A b C y = b+2*k*Real.cosh (y-y₀)
  have hy : y-y₀ + y₀ = y := by ring
  have hy' : -(y-y₀) + -y₀ = -y := by ring
  conv_lhs =>
    rw [expProfile,← hy,Real.exp_add]
    arg 2
    rw [hy,← hy',Real.exp_add]
  rw [Real.cosh_eq]
  linear_combination Real.exp (y-y₀)*h₁+Real.exp (-(y-y₀))*h₂

theorem profile_turning_partition {A b C μ : ℝ} (hA : 0 < A) (hC : C ≠ 0)
    (hb : 0 ≤ b) (hμ : 0 < μ) :
    (∀ y, μ ≤ |expProfile A b C y|) ∨
      ∃ a z : ℝ, a < z ∧ (∀ t ∈ Icc a z, |expProfile A b C t| ≤ μ) ∧
        (∀ t, barrierExterior a z t → μ ≤ |expProfile A b C t|) ∧
        (0 ≤ C → expProfile A b C a = μ ∧ expProfile A b C z = μ) := by
  rcases lt_or_gt_of_ne hC with hc|hc
  · obtain ⟨a,ha⟩ := negative_profile_level (b := b) hA hc (-μ)
    obtain ⟨z,hz⟩ := negative_profile_level (b := b) hA hc μ
    have hmono := negative_profile_strictMono (b := b) hA hc
    have haz := hmono.lt_iff_lt.mp (show expProfile A b C a < expProfile A b C z by rw [ha,hz]; linarith)
    refine Or.inr ⟨a,z,haz,?_,?_,fun hh => (not_le_of_gt hc hh).elim⟩
    · intro t ht
      have h₁ := hmono.monotone ht.1
      have h₂ := hmono.monotone ht.2
      rw [ha] at h₁
      rw [hz] at h₂
      exact abs_le.mpr ⟨h₁,h₂⟩
    · rintro t (ht|ht)
      · have hh := hmono.monotone ht
        rw [ha] at hh
        exact (show μ ≤ -expProfile A b C t by linarith).trans (neg_le_abs _)
      · have hh := hmono.monotone ht
        rw [hz] at hh
        exact hh.trans (le_abs_self _)
  · let k := Real.sqrt (A*C)
    let y₀ := Real.log (k/A)
    have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos hA hc)
    have hF (y : ℝ) : expProfile A b C y = b+2*k*Real.cosh (y-y₀) :=
      positive_profile_cosh hA hc y
    have hmin (t : ℝ) : b+2*k ≤ expProfile A b C t := by
      rw [hF]
      nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh (t-y₀)) hk.le]
    have hF₀ (t : ℝ) : 0 < expProfile A b C t := (by linarith : 0 < b+2*k).trans_le (hmin t)
    by_cases hμ₁ : μ ≤ b+2*k
    · exact Or.inl (fun t => (hμ₁.trans (hmin t)).trans (le_abs_self _))
    let r := Real.arcosh ((μ-b)/(2*k))
    have hratio : 1 < (μ-b)/(2*k) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hr : 0 < r := Real.arcosh_pos hratio
    have hcosh : Real.cosh r = (μ-b)/(2*k) := Real.cosh_arcosh hratio.le
    have hEdge : b+2*k*Real.cosh r = μ := by rw [hcosh]; field_simp; ring
    have hIf (t : ℝ) (ht : |t-y₀| ≤ r) : expProfile A b C t ≤ μ := by
      have hh := Real.cosh_le_cosh.mpr (ht.trans_eq (abs_of_pos hr).symm)
      rw [hF,← hEdge]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
    have hOnly (t : ℝ) (ht : r ≤ |t-y₀|) : μ ≤ expProfile A b C t := by
      have hh := Real.cosh_le_cosh.mpr ((abs_of_pos hr).le.trans ht)
      rw [hF,← hEdge]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
    refine Or.inr ⟨y₀-r,y₀+r,by linarith,?_,?_,fun _ => ⟨?_,?_⟩⟩
    · intro t ht
      rw [abs_of_pos (hF₀ t)]
      exact hIf t (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    · intro t ht
      apply (hOnly t ?_).trans (le_abs_self _)
      rcases ht with h|h
      · exact (show r ≤ -(t-y₀) by linarith).trans (neg_le_abs _)
      · exact (show r ≤ t-y₀ by linarith).trans (le_abs_self _)
    · rw [hF,show y₀-r-y₀ = -r by ring,Real.cosh_neg,hEdge]
    · rw [hF,show y₀+r-y₀ = r by ring,hEdge]

end
end ExtremalKerr.Radial.Entire
