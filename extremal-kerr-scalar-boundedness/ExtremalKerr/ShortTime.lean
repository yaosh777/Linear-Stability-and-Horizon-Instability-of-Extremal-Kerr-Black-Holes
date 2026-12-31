import ExtremalKerr.Azimuthal
import ExtremalKerr.Inversion

/-! Short-time modal bounds from compact support and two azimuthal derivatives.
This argument supplies qualitative boundedness. A sharp Sobolev constant
requires the separate finite-time energy estimate. -/

namespace ExtremalKerr
noncomputable section
local instance periodPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

open Real Set

theorem azimuthal_decay {f g u : RingField} (h : AzDerivative f g) (h' : AzDerivative g u)
    (m : ℤ) : (1+(m:ℝ)^2) * ‖coeff f m‖ ≤ ‖f‖ + ‖u‖ := by
  by_cases hm : m = 0
  · subst m
    simpa using (coeff_le f 0).trans (le_add_of_nonneg_right (norm_nonneg u))
  have he : ‖coeff u m‖ = (m:ℝ)^2 * ‖coeff f m‖ := by
    rw [h'.coeff_mul hm,h.coeff_mul hm]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [← mul_assoc, ← sq, sq_abs]
  rw [add_mul, one_mul, ← he]
  exact add_le_add (coeff_le f m) (coeff_le u m)

def shortWeight (K : ℝ) (m : ℤ) := K / (1 + (m:ℝ)^2)
def shortBudget (K : ℝ) := √(2*K^2 * ∑' m, early m ^ 2)

theorem short_initial {K : ℝ} (hK : 0 ≤ K) :
    InitialBudget (shortWeight K) (shortBudget K) := by
  have ht : 0 ≤ ∑' m, early m ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  refine ⟨sqrt_nonneg _,fun i => div_nonneg hK (by positivity),?_⟩
  intro s
  rw [shortBudget,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ i ∈ s, 2*K^2 * early i ^ 2 := by
      apply Finset.sum_le_sum
      intro m _
      have hs := scale_pos m
      unfold shortWeight early
      have hE := mul_le_mul_of_nonneg_left (scale_sq_le m) (sq_nonneg K)
      field_simp
      nlinarith only [hE]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (early_sq_summable.sum_le_tsum s (fun _ _ => sq_nonneg _)) (by positivity)

/-- Smoothness is used through continuity and two axial derivatives.
At the horizon and the axes only continuity in the spatial arguments is used. -/
def Joint (F : Field) := Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)

theorem Joint.trace {F : Field} (h : Joint F) (M : ℝ) : RegularTrace M F := by
  intro t _ θ _
  have hc : Continuous (fun r => F t r θ) := by
    exact Continuous.comp h (continuous_const.prodMk (continuous_id'.prodMk continuous_const))
  exact hc.continuousAt.continuousWithinAt

structure Switch (χ : ℝ → ℂ) (b : ℝ) : Prop where
  cont : Continuous χ
  before : ∀ t, t ≤ 0 → χ t = 0
  after : ∀ t, b ≤ t → χ t = 1
  size : ∀ t, ‖χ t‖ ≤ 1
  remainder : ∀ t, ‖1 - χ t‖ ≤ 1

structure EarlyRegular (M b L : ℝ) (F G H : Field) : Prop where
  field : Joint F
  second : Joint H
  first_deriv : ∀ t ∈ Icc 0 b, ∀ r ∈ Icc M L, ∀ θ ∈ Icc 0 π,
    AzDerivative (F t r θ) (G t r θ)
  second_deriv : ∀ t ∈ Icc 0 b, ∀ r ∈ Icc M L, ∀ θ ∈ Icc 0 π,
    AzDerivative (G t r θ) (H t r θ)
  support : ∀ t ∈ Icc 0 b, ∀ r, L < r → ∀ θ ∈ Icc 0 π, F t r θ = 0

def shortPart {M : ℝ} (F : Field) (χ : ℝ → ℂ) (m : ℤ) (x : Point M) :=
  (1 - χ x.τ) * coeff (ringAt F x) m

variable {M b L : ℝ} {F G H : Field} {χ : ℝ → ℂ}

theorem EarlyRegular.short (h : EarlyRegular M b L F G H)
    (hM : 0 < M) (hc : Switch χ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m (x : Point M), x.r * ‖shortPart F χ m x‖ ≤ shortWeight K m := by
  let S : Set (ℝ × ℝ × ℝ) := (Icc 0 b) ×ˢ (Icc M L) ×ˢ (Icc 0 π)
  let q := fun p : ℝ × ℝ × ℝ =>
    p.2.1 * (‖F p.1 p.2.1 p.2.2‖ + ‖H p.1 p.2.1 p.2.2‖)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hq : Continuous q :=
    continuous_snd.fst.mul ((Continuous.norm h.field).add (Continuous.norm h.second))
  obtain ⟨B,hB⟩ := (hS.image hq).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro m x
  have hz : 0 ≤ shortWeight (max B 0) m :=
    div_nonneg (le_max_right _ _) (by positivity)
  rcases le_or_gt b x.τ with ht|ht
  · simpa [shortPart, hc.after _ ht] using hz
  have ht' : x.τ ∈ Icc 0 b := ⟨x.future,ht.le⟩
  rcases le_or_gt x.r L with hr|hr
  · have hr' : x.r ∈ Icc M L := ⟨x.outside,hr⟩
    have hdec := azimuthal_decay (h.first_deriv _ ht' _ hr' _ x.polar)
      (h.second_deriv _ ht' _ hr' _ x.polar) m
    have hbound : q (x.τ,x.r,x.θ) ≤ B := hB (mem_image_of_mem q
      (show (x.τ,x.r,x.θ) ∈ S from ⟨ht',hr',x.polar⟩))
    rw [shortWeight,le_div_iff₀ (by positivity : (0:ℝ) < 1+(m:ℝ)^2),
      shortPart,norm_mul,mul_assoc,mul_comm _ (1+(m:ℝ)^2)]
    apply le_trans _ (hbound.trans (le_max_left _ _))
    apply mul_le_mul_of_nonneg_left _ (hM.le.trans x.outside)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (hc.remainder _)) (by positivity)).trans hdec
  · have hf : ringAt F x = 0 := h.support _ ht' _ hr _ x.polar
    have he : coeff 0 m = 0 := by simp [coeff,fourierCoeff]
    simpa [shortPart,hf,he] using hz

end
end ExtremalKerr

