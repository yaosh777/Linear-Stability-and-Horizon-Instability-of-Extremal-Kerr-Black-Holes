import ExtremalKerr.EntireEquation
import Mathlib.Analysis.Analytic.Uniqueness

/-! Uniqueness of the logarithmic radial initial-value problem on a connected domain. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Metric
open scoped Topology

variable {q : ℂ → ℂ} {F G : ℂ → State} {U : Set ℂ} {o z : ℂ}

theorem rhs_sub (q : ℂ → ℂ) (z : ℂ) (u v : State) :
    rhs q z (u-v) = rhs q z u - rhs q z v := by
  ext <;> simp [rhs,mul_sub]

theorem primitive_from {H : ℂ → State} (hQ : Continuous q)
    (hD : ∀ w ∈ U, HasDerivAt H (rhs q w (H w)) w)
    (hseg : ∀ t ∈ Icc (0:ℝ) 1, segment o z t ∈ U) :
    primitive o (fun w => rhs q w (H w)) z = H z - H o := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (H ∘ segment o z) ((z-o) • rhs q (segment o z t) (H (segment o z t))) t :=
    (hD _ (hseg t ht)).scomp t (segment_deriv o z t)
  have hc : ContinuousOn (H ∘ segment o z) (Icc (0:ℝ) 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have ha : Continuous (segment o z) := continuous_iff_continuousAt.mpr fun t =>
    (segment_deriv o z t).continuousAt
  have hcont : ContinuousOn (fun t : ℝ => (z-o) • rhs q (segment o z t) (H (segment o z t)))
      (Icc (0:ℝ) 1) := by
    unfold rhs
    exact ((hc.snd.prodMk ((hQ.comp ha).continuousOn.neg.mul hc.fst)).const_smul (z-o)).congr
      (fun _ _ => rfl)
  unfold primitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc (fun t ht => hd t (Ioo_subset_Icc_self ht))
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  simp

theorem eq_locally (hU : IsOpen U) (ho : o ∈ U) (hQ : Continuous q)
    (hF : ∀ z ∈ U, HasDerivAt F (rhs q z (F z)) z)
    (hG : ∀ z ∈ U, HasDerivAt G (rhs q z (G z)) z)
    (he : F o = G o) : F =ᶠ[𝓝 o] G := by
  let H := F-G
  have h0 : H o = 0 := sub_eq_zero.mpr he
  have hH (z : ℂ) (hz : z ∈ U) : HasDerivAt H (rhs q z (H z)) z := by
    change HasDerivAt (F-G) (rhs q z (F z-G z)) z
    rw [rhs_sub]
    exact (hF z hz).sub (hG z hz)
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ho)
  have hclosed : closedBall o (R/2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRU
  obtain ⟨p,hp,hpmax⟩ := (isCompact_closedBall o (R/2)).exists_isMaxOn
    ⟨o,mem_closedBall_self (by positivity)⟩ hQ.norm.continuousOn
  let C := max 1 ‖q p‖
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 < C := one_pos.trans_le hc
  let r := min (R/2) (1/(2*C))
  have hr : 0 < r := lt_min (half_pos hR) (by positivity)
  have hsub : closedBall o r ⊆ closedBall o (R/2) :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hq (z : ℂ) (hz : z ∈ closedBall o r) : ‖q z‖ ≤ C :=
    (hpmax (hsub hz)).trans (le_max_right _ _)
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall o r).exists_isMaxOn
    ⟨o,mem_closedBall_self hr.le⟩ (f := fun z => ‖H z‖)
    (fun z hz => (hH z (hclosed (hsub hz))).continuousAt.norm.continuousWithinAt)
  let B := ‖H w‖
  have hB : 0 ≤ B := norm_nonneg _
  have hCB : 0 ≤ C*B := mul_nonneg hc'.le hB
  have hd (z : ℂ) (hz : z ∈ closedBall o r) :
      ‖rhs q z (H z)‖ ≤ (C*B)*‖z-o‖^0 := by
    rw [pow_zero,mul_one]
    exact (rhs_bound hc (hq z hz) _).trans (mul_le_mul_of_nonneg_left (hmax hz) hc'.le)
  have hm : ‖H w‖ ≤ (C*r)*B := by
    have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : segment o w t ∈ U := by
      apply hclosed
      apply hsub
      rw [mem_closedBall,dist_eq_norm,segment_norm _ _ ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_closedBall_iff_norm.mp hw)
    have heq := primitive_from hQ hH hseg
    rw [h0,sub_zero] at heq
    have hprim := primitive_bound (o := o) hw 0 hd
    rw [heq] at hprim
    simp only [zero_add,pow_one,Nat.cast_zero,zero_add,div_one] at hprim
    calc
      _ ≤ C*B*‖w-o‖ := hprim
      _ ≤ C*B*r := mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) hCB
      _ = _ := by ring
  have hr' : C*r ≤ 1/2 := by
    have h := min_le_right (R/2) (1/(2*C))
    calc
      _ ≤ C*(1/(2*C)) := mul_le_mul_of_nonneg_left h hc'.le
      _ = _ := by field_simp
  have hz₀ : B = 0 := by
    have hb := mul_le_mul_of_nonneg_right hr' hB
    change B ≤ C*r*B at hm
    linarith
  filter_upwards [ball_mem_nhds o hr] with z hz
  have hZ := (hmax (ball_subset_closedBall hz)).trans_eq hz₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hZ (norm_nonneg _)))

theorem eq_on (hU : IsOpen U) (hc : IsPreconnected U) (ho : o ∈ U) (hQ : Continuous q)
    (hF : ∀ z ∈ U, HasDerivAt F (rhs q z (F z)) z)
    (hG : ∀ z ∈ U, HasDerivAt G (rhs q z (G z)) z)
    (he : F o = G o) : EqOn F G U := by
  have hf : DifferentiableOn ℂ F U := fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ G U := fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hU) hc ho (eq_locally hU ho hQ hF hG he)

end
end ExtremalKerr.Radial.Entire
