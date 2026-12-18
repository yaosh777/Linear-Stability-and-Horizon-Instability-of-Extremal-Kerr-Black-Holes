import ExtremalKerr.Forcing
import ExtremalKerr.EnergyGrowth

/-!
# Spatial conditions selected by the high Laplace parameter

A finite outward support speed and a slice bound of exponential order
imply exponential radial decay of the direct transform, uniformly in the
polar angle. They also give continuity at the axes by dominated convergence.
-/

namespace ExtremalKerr
noncomputable section
open Filter Set MeasureTheory Real Topology
attribute [local instance] positivePeriod

structure SliceEstimate (M R v : ℝ) (F : Field) (E : ℝ → ℝ) : Prop where
  speed : 0 ≤ v
  front : ∀ t, 0 ≤ t → ∀ r, M < r → R+v*t < r → ∀ θ ∈ Icc 0 π, F t r θ = 0
  sobolev : ∃ A, 0 ≤ A ∧ ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Icc 0 π,
    ‖F t r θ‖^2 ≤ A * E t

variable {M R v γ b s r θ : ℝ} {F : Field} {E : ℝ → ℝ} {χ : ℝ → ℂ}

theorem SliceEstimate.control (h : SliceEstimate M R v F E) : SliceControl M F E := by
  obtain ⟨A,hA,hs⟩ := h.sobolev
  exact fun r hr θ hθ => ⟨A,hA,fun t ht => hs t ht r hr θ hθ⟩

theorem SliceEstimate.weighted (h : SliceEstimate M R v F E) (he : EnergyInequality E γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Icc 0 π,
      ‖F t r θ‖ ≤ B * exp (-r) * exp ((γ+v)*t) := by
  obtain ⟨A,hA,hs⟩ := h.sobolev
  refine ⟨√(A*E 0)*exp R,by positivity,?_⟩
  intro t ht r hr θ hθ
  rcases le_or_gt r (R+v*t) with hi|hi
  · have hn : ‖F t r θ‖ ≤ √(A*E 0)*exp (γ*t) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (mul_nonneg hA he.initial),sq (exp (γ*t)),← exp_add,
        show γ*t+γ*t = 2*γ*t by ring,mul_assoc]
      exact (hs t ht r hr θ hθ).trans (mul_le_mul_of_nonneg_left (he.comparison t ht) hA)
    apply hn.trans
    simp only [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    rw [Real.exp_le_exp]
    linarith
  · rw [h.front t ht r hr hi θ hθ,norm_zero]
    positivity

def radialWeight (B r t : ℝ) := (B*exp (-r)) *
  (Ioi (0:ℝ)).indicator (fun x => exp (-x)) t

theorem radialWeight_int (B r : ℝ) : Integrable (radialWeight B r) :=
  ((integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi 0)).const_mul _

theorem radialWeight_total (B r : ℝ) : (∫ t, radialWeight B r t) = B*exp (-r) := by
  unfold radialWeight
  rw [integral_const_mul,integral_indicator measurableSet_Ioi,integral_exp_neg_Ioi_zero,mul_one]

theorem SliceEstimate.dominated (h : SliceEstimate M R v F E) (he : EnergyInequality E γ)
    (hc : Switch χ b) (hs : γ+v+1 ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r, M < r → ∀ θ ∈ Icc 0 π, ∀ t,
      ‖switchedRing s χ F r θ t‖ ≤ radialWeight B r t := by
  obtain ⟨B,hB,hf⟩ := h.weighted he
  refine ⟨B,hB,?_⟩
  intro r hr θ hθ t
  by_cases ht : 0 < t
  · rw [radialWeight,indicator_of_mem (mem_Ioi.mpr ht),switchedRing,norm_smul,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) (hc.size t)).trans (hf t ht.le r hr θ hθ))
      (exp_pos _).le).trans
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
  · rw [radialWeight,indicator_of_notMem (by exact ht : t ∉ Ioi 0),mul_zero,
      switchedRing,hc.before t (not_lt.mp ht),zero_smul,smul_zero,norm_zero]

theorem SliceEstimate.end_control (h : SliceEstimate M R v F E) (he : EnergyInequality E γ)
    (hf : Joint F) (hc : Switch χ b) (hs : γ+v+1 ≤ s) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ r, M < r → ∀ θ ∈ Icc 0 π,
      ‖directRing s χ F r θ‖ ≤ B*exp (-r)) ∧
    (∀ r, M < r → ContinuousOn (directRing s χ F r) (Icc 0 π)) := by
  obtain ⟨B,hB,hd⟩ := h.dominated he hc hs
  constructor
  · refine ⟨B,hB,?_⟩
    intro r hr θ hθ
    exact (norm_integral_le_of_norm_le (radialWeight_int B r)
      (ae_of_all _ (hd r hr θ hθ))).trans_eq (radialWeight_total B r)
  · intro r hr θ hθ
    have hγ : γ < s := by linarith [h.speed]
    have hi {x : ℝ} (hx : x ∈ Icc 0 π) := switchedRing_int hf hc (he.growth h.control) hγ hr hx
    unfold directRing
    apply tendsto_integral_filter_of_dominated_convergence (radialWeight B r)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hi hx).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ae_of_all _ (hd r hr x hx)
    · exact radialWeight_int B r
    · filter_upwards with t
      have h1 : Continuous (fun x => F t r x) :=
        (show Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) from hf).comp
          (show Continuous (fun x : ℝ => (t,r,x)) by fun_prop)
      have hu : Continuous (fun x => switchedRing s χ F r x t) :=
        by unfold switchedRing; fun_prop
      exact hu.continuousAt.continuousWithinAt

end
end ExtremalKerr

