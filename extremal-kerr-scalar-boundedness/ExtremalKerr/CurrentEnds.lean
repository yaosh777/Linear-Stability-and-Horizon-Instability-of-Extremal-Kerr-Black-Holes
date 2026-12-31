import ExtremalKerr.Current

/-! Strict current signs from one-sided decay of a nontrivial solution. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Filter
open scoped Topology

variable {q w v : ℝ → ℂ} {γ : ℂ}

theorem current_strict_deriv (h : Solves q w v) (hγ : γ.im ≤ 0)
    (hq : ∀ t, 0 < (γ*q t).im) {t : ℝ} (hw : w t ≠ 0) :
    deriv (fun y => current γ (w y) (v y)) t < 0 := by
  rw [(current_deriv h γ t).deriv]
  exact sub_neg_of_lt
    ((mul_nonpos_of_nonpos_of_nonneg hγ (normSq_nonneg _)).trans_lt
      (mul_pos (hq t) (normSq_pos.mpr hw)))

theorem current_antitone (h : Solves q w v) (hγ : γ.im ≤ 0) (hq : ∀ t, 0 < (γ*q t).im) :
    Antitone (fun y => current γ (w y) (v y)) := by
  have hd := current_deriv h γ
  apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hγ (normSq_nonneg _)).trans
    (mul_nonneg (hq t).le (normSq_nonneg _)))

theorem current_of_right (h : Solves q w v) (hγ : γ.im ≤ 0) (hq : ∀ t, 0 < (γ*q t).im)
    (ht : Tendsto (fun t => current γ (w t) (v t)) atTop (𝓝 0))
    (hn : ∀ᶠ t in atTop, w t ≠ 0) (y : ℝ) : 0 < current γ (w y) (v y) := by
  let J := fun t => current γ (w t) (v t)
  have hm : Antitone J := current_antitone h hγ hq
  by_contra hc
  have hy : J y ≤ 0 := le_of_not_gt hc
  obtain ⟨t,hnt,hyt⟩ := (hn.and (eventually_gt_atTop y)).exists
  have hz : J =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hyt] with u hu
    exact le_antisymm ((hm hu.le).trans hy) (hm.le_of_tendsto ht u)
  have he := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hz
  have hh := current_strict_deriv h hγ hq hnt
  rw [he.deriv] at hh
  exact (lt_irrefl _ hh)

theorem current_of_left (h : Solves q w v) (hγ : γ.im ≤ 0) (hq : ∀ t, 0 < (γ*q t).im)
    (ht : Tendsto (fun t => current γ (w t) (v t)) atBot (𝓝 0))
    (hn : ∀ᶠ t in atBot, w t ≠ 0) (y : ℝ) : current γ (w y) (v y) < 0 := by
  let J := fun t => current γ (w t) (v t)
  have hm : Antitone J := current_antitone h hγ hq
  by_contra hc
  have hy : 0 ≤ J y := le_of_not_gt hc
  obtain ⟨t,hnt,hyt⟩ := (hn.and (eventually_lt_atBot y)).exists
  have hz : J =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hyt] with u hu
    exact le_antisymm (hm.ge_of_tendsto ht u) (hy.trans (hm hu.le))
  have he := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hz
  have hh := current_strict_deriv h hγ hq hnt
  rw [he.deriv] at hh
  exact (lt_irrefl _ hh)

theorem current_continuous (γ : ℂ) : Continuous (fun u : ℂ × ℂ => current γ u.1 u.2) := by
  unfold current
  fun_prop

end
end ExtremalKerr.Radial
