import ExtremalKerr.CauchyData
import ExtremalKerr.WeightedData

/-!
# Reduction starting with compactly supported Cauchy data

Finite propagation is a consequence of the equation. The spatial jet
bounds for the switched field imply an exponential majorant at late
times. We use a scalar exponential as the comparison function E, not
an assumed geometric energy estimate for the evolving field.
-/

namespace ExtremalKerr
noncomputable section
open Set Real Filter
attribute [local instance] positivePeriod

variable {M R₀ b t₀ : ℝ} {F G H : Field} {f g : Datum} {χ : ℝ → ℂ}
  {J : Fin 7 → Field}

theorem SpatialEstimates.late (he : SpatialEstimates M χ F) (hc : Switch χ b) :
    ∃ B k : ℝ, 0 ≤ B ∧ 0 ≤ k ∧ ∀ t, b ≤ t → ∀ r, M < r → ∀ θ ∈ Icc 0 π,
      ‖F t r θ‖ ≤ B * exp (k*t) := by
  obtain ⟨⟨u,U,hu,huv⟩,⟨v,V,hv,hvv⟩⟩ := he
  obtain ⟨A,hA,ha⟩ := hu.u.growth
  obtain ⟨B,hB,hb⟩ := hv.u.growth
  let k := max 0 (max u v)
  refine ⟨A+B,k,add_nonneg hA hB,le_max_left _ _,?_⟩
  intro t ht r hr θ hθ
  have ht' : 0 < t := by
    by_contra! hn
    exact zero_ne_one ((hc.before t hn).symm.trans (hc.after t ht))
  have hk : u ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk' : v ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  apply (ContinuousMap.norm_le_of_nonempty (F t r θ)).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    have hr₁ := ha t ht' (r,θ,a)
    have hr₂ := hb t ht' (r,θ,a)
    rw [huv t r hr θ hθ a,Chart.cut,hc.after t ht,one_mul] at hr₁
    rw [hvv t r hr θ hθ a,Chart.cut,hc.after t ht,one_mul] at hr₂
    rw [add_mul]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    exact add_le_add
      (hr₁.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hk ht'.le)) hA))
      (hr₂.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hk' ht'.le)) hB))

def exponentialComparison (γ : ℝ) := fun t => exp (2*γ*t)

theorem exponential_inequality (γ : ℝ) : EnergyInequality (exponentialComparison γ) γ := by
  have hd (t : ℝ) : HasDerivAt (exponentialComparison γ) (exp (2*γ*t)*(2*γ)) t :=
    (hasDerivAt_const_mul (x := t) (2*γ)).exp
  refine ⟨(exp_pos _).le, (show Continuous (exponentialComparison γ) by
    unfold exponentialComparison; fun_prop).continuousOn, fun t _ => (hd t).differentiableAt, ?_⟩
  intro t _
  rw [(hd t).deriv,mul_comm]
  exact le_rfl

theorem Chart.CauchySolution.slices (h : Chart.CauchySolution M f g F)
    (hM : 0 < M) (hs : Localized M R₀ f g) (he : SpatialEstimates M χ F)
    (hc : Switch χ b) (hf : Joint F) :
    ∃ k : ℝ, SliceEstimate M R₀ 128 F (exponentialComparison k) := by
  obtain ⟨B,k,hB,hk,hl⟩ := he.late hc
  let S : Set (ℝ × ℝ × ℝ) := Icc 0 b ×ˢ Icc M (R₀+128*b) ×ˢ Icc 0 π
  have hs' : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨A,hA⟩ := hs'.exists_bound_of_continuousOn
    (show Continuous (fun x : ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2) from hf).continuousOn
  have hb := hB.trans (le_max_right A B)
  refine ⟨k, by norm_num, fun _ ht _ hr hx _ hθ => h.front hM hs ht hr hx hθ,
    (max A B)^2,sq_nonneg _,?_⟩
  intro t ht r hr θ hθ
  have hz : ‖F t r θ‖ ≤ max A B * exp (k*t) := by
    rcases le_total b t with hlate|hearly
    · exact (hl t hlate r hr θ hθ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    rcases le_or_gt r (R₀+128*b) with hrad|hrad
    · have hi := hA (t,r,θ) (show (t,r,θ) ∈ S from ⟨⟨ht,hearly⟩,⟨hr.le,hrad⟩,hθ⟩)
      exact (hi.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hb (one_le_exp_iff.mpr (mul_nonneg hk ht)))
    · rw [h.front hM hs ht hr (by linarith) hθ,norm_zero]
      positivity
  apply (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq
  rw [mul_pow,sq (exp (k*t)),← Real.exp_add,exponentialComparison]
  ring_nf

/-- The remaining regularity and growth hypotheses are on the
classical solution and its time cutoff. -/
structure EvolutionEstimates (M b : ℝ) (χ : ℝ → ℂ) (F G H : Field) (J : Fin 7 → Field) :
    Prop where
  switch : Switch χ b
  first : Differentiable ℝ χ
  second : Differentiable ℝ (deriv χ)
  cont : Joint F
  axial_cont : Joint H
  axial : ∀ t ∈ Icc 0 b, ∀ r, M ≤ r → ∀ θ ∈ Icc 0 π,
    AzDerivative (F t r θ) (G t r θ) ∧ AzDerivative (G t r θ) (H t r θ)
  components : Chart.SourceComponents M χ F J
  spatial : SpatialEstimates M χ F

theorem EvolutionEstimates.cauchy (he : EvolutionEstimates M b χ F G H J)
    (hM : 0 < M) (hs : Localized M R₀ f g) (h : Chart.CauchySolution M f g F) :
    ∃ k : ℝ, CauchyEstimates M R₀ 128 k b χ F G H J (exponentialComparison k) := by
  obtain ⟨k,hk⟩ := h.slices hM hs he.spatial he.switch he.cont
  exact ⟨k,h.equation,he.switch,he.first,he.second,he.cont,he.axial_cont,he.axial,
    he.components,exponential_inequality k,hk,he.spatial⟩

theorem scalar_cauchy_reduction (hM : 0 < M) (hs : Localized M R₀ f g)
    (h : Chart.CauchySolution M f g F) (he : EvolutionEstimates M b χ F G H J)
    {C : ℝ} (hC : 0 ≤ C)
    (hr : RegularResponse M t₀ J (sourceCost M R₀ 128 b C J)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) := by
  obtain ⟨k,hk⟩ := he.cauchy hM hs h
  exact scalar_jet_reduction hM hk hC hr

end
end ExtremalKerr

