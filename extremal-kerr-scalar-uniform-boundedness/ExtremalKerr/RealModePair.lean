import ExtremalKerr.AxisFlux

/-! The real-frequency Wronskian away from the two critical frequencies. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter
open scoped Topology

def realKappa (M m ω : ℝ) := 2*M^2*ω-M*m

theorem kappa_real (M m ω : ℝ) : kappa M m (ω:ℂ) = (realKappa M m ω:ℂ) := by
  unfold realKappa kappa
  push_cast
  rfl

theorem axisQ_real (M m E S ω y : ℝ) : (axisQ M m E S (ω:ℂ) y).im = 0 := by
  let x := Real.exp y
  let q := (ω*x+2*M*ω+realKappa M m ω/x)^2 -
    (E+M^2*ω^2*S-2*M*m*ω)-1/4
  have h : axisQ M m E S (ω:ℂ) y = (q:ℂ) := by
    unfold axisQ logQ Radial.potential angularValue q x
    rw [kappa_real, ← ofReal_exp]
    push_cast
    rfl
  rw [h,ofReal_im]

theorem exact_axis_current {s : ℝ} {k b c lam : ℂ} {q : ℂ → ℂ}
    (hs : s^2 = 1) (hk : k ≠ 0) (hkr : k.im = 0) (hbr : b.im = 0)
    (hq : ∀ y : ℝ, (q (y:ℂ)).im = 0)
    (F : LogEnd s q k b c lam) (y : ℝ) :
    current 1 (onAxis F.state y).1 (onAxis F.state y).2 = s*k.re := by
  have hK : (k.re:ℂ) = k := Complex.ext rfl (by simpa using hkr.symm)
  have hB : (b.re:ℂ) = b := Complex.ext rfl (by simpa using hbr.symm)
  let K := k.re
  let B := b.re
  have hkEq : (K:ℂ) = k := hK
  have hbEq : (B:ℂ) = b := hB
  have hk₀ : K ≠ 0 := by
    intro he
    change (K:ℂ) = k at hkEq
    rw [he,ofReal_zero] at hkEq
    exact hk hkEq.symm
  clear_value K B
  subst k
  subst b
  have hSol : Solves (fun y : ℝ => q (y:ℂ))
      (fun y => (onAxis F.state y).1) (fun y => (onAxis F.state y).2) := by
    unfold onAxis
    simpa [line] using end_along_solves F.equation 0
  have hlim := axis_current_limit hs hk₀ F
  have ht : Tendsto (fun t : ℝ => current 1 (onAxis F.state (s*t)).1 (onAxis F.state (s*t)).2)
      atTop (𝓝 (current 1 (onAxis F.state y).1 (onAxis F.state y).2)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall
    fun t : ℝ => (conserved_flux hSol hq (s*t) y).symm)
  simpa only [ofReal_re] using tendsto_nhds_unique ht hlim

theorem real_ends {M m E S ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M m ω ≠ 0) :
    Nonempty (HorizonEnd M m E S (ω:ℂ) × InfinityEnd M m E S (ω:ℂ)) := by
  have hκ₀ : kappa M m (ω:ℂ) ≠ 0 := by rw [kappa_real]; exact ofReal_ne_zero.mpr hκ
  have hB : 0 ≤ (2*(M:ℂ)*(ω:ℂ)).im := by rw [b_im,ofReal_im,mul_zero]
  obtain ⟨H⟩ := horizon_end (E := E) (S := S) hκ₀ hB
  obtain ⟨G⟩ := infinity_end (M := M) (m := m) (E := E) (S := S) (ofReal_ne_zero.mpr hω) hB
  exact ⟨H,G⟩

theorem real_current_values {M m E S ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M m ω ≠ 0)
    (H : HorizonEnd M m E S (ω:ℂ)) (G : InfinityEnd M m E S (ω:ℂ)) (y : ℝ) :
    current 1 (onAxis H.state y).1 (onAxis H.state y).2 = -realKappa M m ω ∧
      current 1 (onAxis G.state y).1 (onAxis G.state y).2 = ω := by
  have hκ₀ : kappa M m (ω:ℂ) ≠ 0 := by rw [kappa_real]; exact ofReal_ne_zero.mpr hκ
  have hκI : (kappa M m (ω:ℂ)).im = 0 := by rw [kappa_real,ofReal_im]
  have hB : (2*(M:ℂ)*(ω:ℂ)).im = 0 := by rw [b_im,ofReal_im,mul_zero]
  have hL := exact_axis_current (s := -1) (by norm_num) hκ₀ hκI hB (axisQ_real M m E S ω) H y
  have hR := exact_axis_current (s := 1) (by norm_num) (ofReal_ne_zero.mpr hω) (ofReal_im _) hB
    (axisQ_real M m E S ω) G y
  have hkRe : (kappa M m (ω:ℂ)).re = realKappa M m ω := by rw [kappa_real,ofReal_re]
  rw [hkRe,neg_one_mul] at hL
  simpa only [ofReal_re,one_mul] using And.intro hL hR

theorem real_wronskian_lower {M m E S ω : ℝ} (hp : 0 < ω*realKappa M m ω)
    (H : HorizonEnd M m E S (ω:ℂ)) (G : InfinityEnd M m E S (ω:ℂ)) (Y : ℂ) :
    2*Real.sqrt (ω*realKappa M m ω) ≤
      ‖wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2‖ := by
  have hω : ω ≠ 0 := fun h => by simp [h] at hp
  have hκ : realKappa M m ω ≠ 0 := fun h => by simp [h] at hp
  obtain ⟨hH,hG⟩ := real_current_values hω hκ H G 0
  rw [entire_wronskian H.equation G.equation Y 0]
  let a := H.state 0
  let b := G.state 0
  have hH' : current 1 a.1 a.2 = -realKappa M m ω := by simpa [onAxis,a] using hH
  have hG' : current 1 b.1 b.2 = ω := by simpa [onAxis,b] using hG
  have hneg (w v : ℂ) : current (-1) w v = -current 1 w v := by
    unfold current
    rw [one_mul,neg_one_mul,neg_mul,neg_im]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨hω',hκ'⟩|⟨hω',hκ'⟩
  · have hh := wronskian_lower (norm_one (α := ℂ))
      (show current 1 a.1 a.2 < 0 by rw [hH']; exact neg_neg_of_pos hκ')
      (show 0 < current 1 b.1 b.2 by rwa [hG'])
    simpa only [hH',hG',neg_neg,mul_comm (realKappa M m ω)] using hh
  · have hh := wronskian_lower (show ‖(-1:ℂ)‖ = 1 by simp)
      (show current (-1) a.1 a.2 < 0 by rw [hneg,hH',neg_neg]; exact hκ')
      (show 0 < current (-1) b.1 b.2 by rw [hneg,hG']; exact neg_pos.mpr hω')
    simpa only [hneg,hH',hG',neg_neg,neg_mul_neg,mul_comm (realKappa M m ω)] using hh

theorem real_wronskian_ne_zero {M m E S ω : ℝ} (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1)
    (hω : ω ≠ 0) (hκ : realKappa M m ω ≠ 0)
    (H : HorizonEnd M m E S (ω:ℂ)) (G : InfinityEnd M m E S (ω:ℂ)) (Y : ℂ) :
    wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2 ≠ 0 := by
  rcases lt_or_gt_of_ne (mul_ne_zero hω hκ) with hn|hp
  · have hψ : meanAngle (ω:ℂ) (kappa M m (ω:ℂ)) = Real.pi/2 := by
      unfold meanAngle
      rw [kappa_real]
      rcases mul_neg_iff.mp hn with ⟨hn₁,hn₂⟩|⟨hn₁,hn₂⟩
      · rw [arg_ofReal_of_nonneg hn₁.le,arg_ofReal_of_neg hn₂,zero_add]
      · rw [arg_ofReal_of_neg hn₁,arg_ofReal_of_nonneg hn₂.le,add_zero]
    apply kerr_wronskian_ne_zero hM hE hS (by simp) (ofReal_ne_zero.mpr hω) _ _ _ H G Y
    · rw [kappa_real]; exact ofReal_ne_zero.mpr hκ
    · rw [hψ]; positivity [Real.pi_pos]
    · rw [hψ]; linarith [Real.pi_pos]
  · exact norm_pos_iff.mp ((mul_pos (by norm_num) (Real.sqrt_pos.mpr hp)).trans_le
      (real_wronskian_lower hp H G Y))

theorem real_pair_nonsingular {M m E S ω : ℝ} (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1)
    (hω : ω ≠ 0) (hκ : realKappa M m ω ≠ 0) :
    ∃ (H : HorizonEnd M m E S (ω:ℂ)) (G : InfinityEnd M m E S (ω:ℂ)),
      ∀ Y, wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2 ≠ 0 := by
  obtain ⟨H,G⟩ := real_ends (E := E) (S := S) hω hκ
  exact ⟨H,G,real_wronskian_ne_zero hM hE hS hω hκ H G⟩

end
end ExtremalKerr.Radial.Entire
