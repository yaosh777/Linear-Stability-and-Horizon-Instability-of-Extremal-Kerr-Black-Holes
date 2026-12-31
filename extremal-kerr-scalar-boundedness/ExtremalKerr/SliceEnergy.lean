import ExtremalKerr.FiniteSpeed

/-!
# Energy and horizon flux on a finite time interval

The constant in this estimate is exponential in the final time. It
does not require the frequency-response estimates. The upper radius
is taken outside the future of the initial support and may be chosen
arbitrarily large there.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Real Set MeasureTheory Topology Filter

variable {M R₀ L T k : ℝ} {e f et fr : ℝ → ℝ → ℝ}

theorem Balance.differential (h : Balance M k e f et fr)
    (hL : M < L) {t : ℝ} (ht : 0 < t) (hout : f t L ≤ 0) :
    (∫ r in M..L, et t r) + f t M ≤ k * ∫ r in M..L, e t r := by
  have he := frozen h.ce t
  have ht' := frozen h.cet t
  have hr := frozen h.cfr t
  have hw := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hL.le
    (ht'.intervalIntegrable _ _) ((hr.add (he.const_mul k)).intervalIntegrable _ _)
    (fun r hx => h.growth t ht r hx.1)
  change (∫ r in M..L, et t r) ≤ ∫ r in M..L, fr t r + k * e t r at hw
  rw [intervalIntegral.integral_add (hr.intervalIntegrable _ _)
    ((he.const_mul k).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le (frozen h.cf t).continuousOn
      (fun r hr => h.radial t ht r hr.1) (hr.intervalIntegrable _ _)] at hw
  linarith

def horizonIntegral (M k : ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0:ℝ)..t, exp (-k*x)*f x M

theorem Balance.estimate (h : Balance M k e f et fr)
    (h₀ : ∀ r, M < r → R₀ < r → e 0 r = 0)
    (hR : M ≤ R₀) (ht : 0 ≤ T) (hL : R₀+128*T < L) :
    exp (-k*T) * (∫ r in M..L, e T r) + horizonIntegral M k f T ≤
      ∫ r in M..R₀, e 0 r := by
  have hRL : R₀ < L := by linarith
  have hm := hR.trans_lt hRL
  let g := fun t => ∫ r in M..L, e t r
  let P := fun t => exp (-k*t)*f t M
  let H := horizonIntegral M k f
  let Q := fun t => exp (-k*t)*g t + H t
  have hg : Continuous g := mean_cont h.ce M L
  have hF : Continuous (fun t => f t M) := h.cf.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous P := by unfold P; fun_prop
  have hh (t) : HasDerivAt H (P t) t :=
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 t)
      hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have hd (t) (hy : 0 < t) : HasDerivAt Q
      (exp (-k*t)*((∫ r in M..L, et t r) + f t M - k*g t)) t := by
    have hgt : HasDerivAt g (∫ r in M..L, et t r) t :=
      mean_deriv hm.le h.ce h.cet (Ioi_mem_nhds hy)
        (fun y hy' r hr => h.time y hy' r hr.1)
    convert (((hasDerivAt_const_mul (x := t) (-k)).exp).mul hgt).add (hh t) using 1
    unfold P
    ring
  have hd' (t) (hy : t ∈ Ioo 0 T) : deriv Q t ≤ 0 := by
    have hz := h.propagation h₀ hy.1.le hm (by linarith [hy.2])
    have hout := h.speed t hy.1 L hm
    rw [hz,mul_zero] at hout
    have hs := h.differential hm hy.1 ((le_abs_self _).trans hout)
    rw [(hd t hy.1).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hs)
  have hq : AntitoneOn Q (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (show Continuous Q by unfold Q; fun_prop).continuousOn
    · rw [interior_Icc]
      exact fun t hy => (hd t hy.1).differentiableAt.differentiableWithinAt
    · rwa [interior_Icc]
  have hfinal := hq (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hi := frozen h.ce 0
  have he : (∫ r in R₀..L, e 0 r) = 0 := by
    have hz : EqOn (e 0) (fun _ => 0) (Ioi R₀) := fun r hr => h₀ r (hR.trans_lt hr) hr
    have eq : EqOn (e 0) (fun _ => 0) (uIcc R₀ L) := by
      rw [uIcc_of_le hRL.le]
      exact fun r hr => hz.closure hi continuous_const (by rw [closure_Ioi]; exact hr.1)
    exact (intervalIntegral.integral_congr eq).trans (by simp)
  have hin : g 0 = ∫ r in M..R₀, e 0 r := by
    unfold g
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable M R₀) (hi.intervalIntegrable R₀ L),he,add_zero]
  have hzero : H 0 = 0 := by simp [H,horizonIntegral]
  change Q T ≤ _
  simpa only [Q,hzero,hin,mul_zero,exp_zero,one_mul,add_zero] using hfinal

theorem Balance.horizon_nonneg (h : Balance M k e f et fr)
    (ht : 0 ≤ T) : 0 ≤ horizonIntegral M k f T := by
  rcases ht.eq_or_lt with he|he
  · subst T
    simp [horizonIntegral]
  let p := fun t => exp (-k*t)*f t M
  have hf : Continuous (fun t => f t M) := h.cf.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous p := by unfold p; fun_prop
  exact intervalIntegral.integral_nonneg ht (close_nonneg hp he
    (fun t hy => mul_nonneg (exp_pos _).le (h.sign t hy.1)))

namespace Scalar

def slice (U : Scalar) (M L t : ℝ) := ∫ r in M..L, avg 0 (U.E M) t r
def horizonLoss (U : Scalar) (M t : ℝ) := horizonIntegral M (64/M) (avg 0 (U.F M)) t

theorem Solution.finite_energy {U : Scalar} (h : Solution M U) (hM : 0 < M)
    (hz : ZeroData M R₀ U) (hR : M ≤ R₀) (ht : 0 ≤ T) (hL : R₀+128*T < L) :
    exp (-(64/M)*T) * U.slice M L T + U.horizonLoss M T ≤ U.slice M R₀ 0 :=
  (h.balance hM 0).estimate (fun _ hr hx => h.energy_initial hz hr hx 0) hR ht hL

theorem Solution.slice_bound {U : Scalar} (h : Solution M U) (hM : 0 < M)
    (hz : ZeroData M R₀ U) (hR : M ≤ R₀) (ht : 0 ≤ T) (hL : R₀+128*T < L) :
    U.slice M L T ≤ exp (64/M*T) * U.slice M R₀ 0 := by
  have hn : 0 ≤ U.horizonLoss M T := (h.balance hM 0).horizon_nonneg ht
  have he := (le_add_of_nonneg_right hn).trans (h.finite_energy hM hz hR ht hL)
  rwa [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he

def firstDensity (U : Scalar) (x : Event) :=
  sin x.2.2.1 * size x.2.1 (U.w x) (U.v x) (U.q x) (U.b x)

theorem Solution.first_derivatives {U : Scalar} (h : Solution M U) (hM : 0 < M)
    (hz : ZeroData M R₀ U) (hR : M ≤ R₀) (ht : 0 ≤ T) (hL : R₀+128*T < L) :
    (∫ r in M..L, avg 0 U.firstDensity T r) ≤ 8 * (exp (64/M*T) * U.slice M R₀ 0) := by
  have hf : Continuous U.firstDensity := by unfold firstDensity size; fun_prop
  have he := U.continuous_E M
  have hML : M ≤ L := by linarith
  have hh (r : ℝ) (hr : r ∈ Ioo M L) : avg 0 U.firstDensity T r ≤ 8 * avg 0 (U.E M) T r := by
    unfold avg
    rw [← sphere_scale]
    apply sphere_mono (onSlice hf _) ((onSlice he _).const_mul _)
    intro θ hθ a
    simp only [firstDensity,E]
    rw [mul_left_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (energy_control hM hr.1.le (h.axis_relation ht hr.1.le hθ a))
      (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.slice_bound hM hz hR ht hL) (by norm_num : (0:ℝ) ≤ 8))
  rw [slice,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hML
    ((frozen (avg_cont hf 0) T).intervalIntegrable _ _)
    (((frozen (avg_cont he 0) T).const_mul 8).intervalIntegrable _ _) hh

end Scalar
end
end ExtremalKerr.Chart.Energy

