import ExtremalKerr.KerrModePair
import ExtremalKerr.EndpointLower
import Mathlib.Analysis.ODE.Gronwall

/-! Polynomial bounds for the normalized endpoint states at small frequency. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Endpoint
open scoped BoundedContinuousFunction

private theorem endFactor_real_norm {s y : ℝ} {k b : ℂ} (hk : k ≠ 0) :
    ‖endFactor (s:ℂ) k b (y:ℂ)‖ =
      Real.exp (-(s*y)/2 - k.im*Real.exp (s*y) - b.im*(s*y)) := by
  have hx : endpointPosition (s:ℂ) (y:ℂ) = (Real.exp (s*y):ℂ) := by
    rw [endpointPosition,ofReal_exp,ofReal_mul]
  unfold endFactor
  rw [hx,phase_scaling hk (Real.exp_pos _),← mul_assoc (phaseConstant _ _) _ _,
    phaseConstant_cancel,one_mul,norm_mul,halfWeight,Endpoint.phase,norm_exp,norm_exp,
    ← ofReal_log (Real.exp_pos _).le,Real.log_exp,← Real.exp_add]
  congr 1
  simp only [add_re,div_ofNat_re,neg_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im]
  ring

private theorem logEnd_tail_field {s t : ℝ} {q : ℂ → ℂ} {k b c lam : ℂ}
    (G : LogEnd s q k b c lam) (hs : s^2 = 1) (hk : 0 < k.im) (hb : 0 ≤ b.im)
    (ht : 0 ≤ t) (hT : Real.log (cutoff k b c lam/‖k‖) < t) :
    ‖(G.state ((s*t:ℝ):ℂ)).1‖ ≤ 2*Real.exp (-t/2) := by
  have hkn : k ≠ 0 := by intro h; simp [h] at hk
  have hst : s*(s*t) = t := by rw [← mul_assoc,← sq,hs,one_mul]
  let Y : ℂ := ((s*t:ℝ):ℂ)
  have hY : Y ∈ strip s k (cutoff k b c lam) := by
    have h := upper_arg hk
    change _ < s*Y.re ∧ -k.arg < s*Y.im ∧ s*Y.im < Real.pi-k.arg
    simp only [Y,ofReal_re,ofReal_im,hst,mul_zero]
    exact ⟨hT, by linarith [h.1], by linarith [h.2]⟩
  let w : region (cutoff k b c lam) := ⟨toRay k (endpointPosition s Y),
    openRegion_subset _ (strip_maps hkn (cutoff_pos _ _ _ _) hY)⟩
  have ha : ‖extended G.amplitude w.val‖ ≤ 2 := by
    rw [extended_apply]
    exact (G.amplitude.norm_coe_le_norm w).trans G.bound.bounded
  rw [show ((s*t:ℝ):ℂ) = Y from rfl,G.agreement hY,
    state_formula G.amplitude (region_ne (cutoff_pos _ _ _ _) w)]
  change ‖endFactor s k b Y * extended G.amplitude w.val‖ ≤ _
  rw [norm_mul,endFactor_real_norm hkn,hst,mul_comm (2:ℝ)]
  exact mul_le_mul (Real.exp_le_exp.mpr (by
    linarith [mul_nonneg hk.le (Real.exp_pos t).le,mul_nonneg hb ht])) ha
      (norm_nonneg _) (Real.exp_pos _).le

private theorem matching_state_bound {s t : ℝ} {q : ℂ → ℂ} {k b c lam : ℂ}
    (G : LogEnd s q k b c lam) (hs : s^2 = 1) (hk : 0 < k.im) (hb : 0 ≤ b.im)
    (ht : 0 ≤ t) (hT : Real.log (cutoff k b c lam/‖k‖) < t) :
    ‖G.state ((s*t:ℝ):ℂ)‖ ≤ 3 + 2*(‖k‖*Real.exp t+‖b‖) + cost b (c*(-I*k)) lam := by
  have hkn : k ≠ 0 := by intro h; simp [h] at hk
  have hst : s*(s*t) = t := by rw [← mul_assoc,← sq,hs,one_mul]
  let Y : ℂ := ((s*t:ℝ):ℂ)
  have hY : Y ∈ strip s k (cutoff k b c lam) := by
    have h := upper_arg hk
    change _ < s*Y.re ∧ -k.arg < s*Y.im ∧ s*Y.im < Real.pi-k.arg
    simp only [Y,ofReal_re,ofReal_im,hst,mul_zero]
    exact ⟨hT, by linarith [h.1], by linarith [h.2]⟩
  let w : region (cutoff k b c lam) := ⟨toRay k (endpointPosition s Y),
    openRegion_subset _ (strip_maps hkn (cutoff_pos _ _ _ _) hY)⟩
  have hw : 1 ≤ ‖w.val‖ := (le_max_left _ _).trans w.property.2
  let a := extended G.amplitude w.val
  let p := deriv (extended G.amplitude) w.val
  let F := endFactor s k b Y
  let A := cost b (c*(-I*k)) lam
  have hA : 0 ≤ A := cost_nonneg _ _ _
  have hFn : ‖F‖ ≤ 1 := by
    rw [show F = endFactor (s:ℂ) k b (((s*t:ℝ):ℂ)) from rfl,
      endFactor_real_norm hkn,hst,Real.exp_le_one_iff]
    linarith [mul_nonneg hk.le (Real.exp_pos t).le, mul_nonneg hb ht]
  have ha : ‖a‖ ≤ 2 := by
    rw [show a = G.amplitude w from extended_apply G.amplitude w]
    exact (G.amplitude.norm_coe_le_norm w).trans G.bound.bounded
  have hp : ‖w.val*p‖ ≤ A := by
    rw [norm_mul]
    have hd := G.bound.derivative w (strip_maps hkn (cutoff_pos _ _ _ _) hY)
    refine (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hw) 2)]
    rw [mul_comm ‖w.val‖]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖w.val‖-1)]) hA
  have hs' : ‖(s:ℂ)‖ = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,hs,Real.sqrt_one]
  have hV : ‖-w.val + I*b-1/2‖ ≤ ‖w.val‖+‖b‖+1/2 := by
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans_eq ?_)
    rw [norm_neg,norm_mul,norm_I,one_mul,norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hW : ‖w.val‖ = ‖k‖*Real.exp t := by
    change ‖toRay k (endpointPosition s Y)‖ = _
    rw [toRay_norm,endpointPosition,Complex.norm_exp,← ofReal_mul,ofReal_re,hst]
  rw [show ((s*t:ℝ):ℂ) = Y from rfl,G.agreement hY,
    state_formula G.amplitude (region_ne (cutoff_pos _ _ _ _) w)]
  change ‖(F*a,(s:ℂ)*F*((-w.val+I*b-1/2)*a+w.val*p))‖ ≤ _
  rw [Prod.norm_def,hW.symm]
  have hAbs : 0 ≤ ‖w.val‖+‖b‖+1/2 := by positivity
  refine max_le ?_ ?_
  · rw [norm_mul]
    exact (mul_le_mul hFn ha (norm_nonneg _) zero_le_one).trans (by linarith [norm_nonneg w.val, norm_nonneg b])
  · rw [norm_mul,norm_mul,hs',one_mul]
    calc
      _ ≤ ‖(-w.val+I*b-1/2)*a+w.val*p‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hFn
      _ ≤ (‖w.val‖+‖b‖+1/2)*2 + A := by
        apply (norm_add_le _ _).trans
        rw [norm_mul]
        exact add_le_add (mul_le_mul hV ha (norm_nonneg _) hAbs) hp
      _ ≤ _ := by linarith

private theorem cutoff_uniform (K : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k b c lam : ℂ, ‖k‖ ≤ K → ‖b‖ ≤ K → ‖c‖ ≤ K → ‖lam‖ ≤ K →
      cutoff k b c lam ≤ A := by
  let F : ℂ × ℂ × ℂ × ℂ → ℝ := fun p => cutoff p.1 p.2.1 p.2.2.1 p.2.2.2
  have hF : Continuous F := by
    unfold F cutoff Endpoint.radius integralCost ratioBound residualBound
    fun_prop
  obtain ⟨A,hA⟩ := ((isCompact_closedBall (0 : ℂ × ℂ × ℂ × ℂ) K).image hF).bddAbove
  refine ⟨max 1 A,le_max_left _ _,fun k b c lam hk hb hc hl => ?_⟩
  apply le_trans _ (le_max_right 1 A)
  have hp : (k,b,c,lam) ∈ Metric.closedBall (0 : ℂ × ℂ × ℂ × ℂ) K := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact max_le hk (max_le hb (max_le hc hl))
  exact hA (mem_image_of_mem F hp)

/-- The same polynomial bounds the normalized state on a fixed shell and
its field component in the direction of the corresponding endpoint.
The matching radius is chosen at fixed scaled frequency. Its distance
from the shell in the logarithmic coordinate grows at most logarithmically
in the reciprocal endpoint frequency. -/
theorem logEnd_realShell_polynomial {K B : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ {s : ℝ} {q : ℂ → ℂ} {k b c lam : ℂ}
      (G : LogEnd s q k b c lam), s^2 = 1 → 0 < k.im → 0 ≤ b.im →
      ‖k‖ ≤ K → ‖b‖ ≤ K → ‖c‖ ≤ K → ‖lam‖ ≤ K →
      (∀ u : ℝ, q ((s*u:ℝ):ℂ) = (k*(Real.exp u:ℂ)+b+c/(Real.exp u:ℂ))^2-lam-1/4) →
      (∀ y : ℝ, |y| ≤ B → ‖G.state (y:ℂ)‖ ≤ C / ‖k‖^N) ∧
      (∀ y : ℝ, -B ≤ s*y → ‖(G.state (y:ℂ)).1‖ ≤ C / ‖k‖^N) := by
  obtain ⟨A,hA₀,hA⟩ := cutoff_uniform K
  let D := A+1+K*Real.exp B
  let P := 1+(D+K+K*Real.exp B)^2+K+1/4
  have hD : 0 < D := by dsimp [D]; positivity
  have hDA : A < D := by dsimp [D]; nlinarith [mul_nonneg (zero_le_one.trans hK) (Real.exp_pos B).le]
  have hDK : K*Real.exp B ≤ D := by dsimp [D]; linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge P
  let V := 3+2*(D+K)+A
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨V*Real.exp ((N:ℝ)*(Real.log D+B)), by positivity,N,?_⟩
  intro s q k b c lam G hs hk hb hkB hbB hcB hlB hq
  have hk₀ : 0 < ‖k‖ := norm_pos_iff.mpr (by intro h; simp [h] at hk)
  let T := Real.log (D/‖k‖)
  have hTE : Real.exp T = D/‖k‖ := Real.exp_log (by positivity)
  have hBT : B ≤ T := by
    apply Real.exp_le_exp.mp
    rw [hTE,le_div_iff₀ hk₀,mul_comm]
    exact (mul_le_mul_of_nonneg_right hkB (Real.exp_pos B).le).trans hDK
  have hAT : Real.log (cutoff k b c lam/‖k‖) < T :=
    Real.log_lt_log (div_pos (cutoff_pos _ _ _ _) hk₀)
      (div_lt_div_of_pos_right ((hA k b c lam hkB hbB hcB hlB).trans_lt hDA) hk₀)
  have hDmatch : ‖k‖ * Real.exp T = D := by
    rw [hTE,mul_comm ‖k‖,div_mul_cancel₀ _ hk₀.ne']
  have hcost : cost b (c*(-I*k)) lam ≤ A := by
    have hh := (le_max_right 1 (integralCost b (c*(-I*k)) lam)).trans (hA k b c lam hkB hbB hcB hlB)
    change integralCost b (c*(-I*k)) lam ≤ A at hh
    unfold integralCost at hh
    unfold cost
    linarith [cost_nonneg b (c*(-I*k)) lam]
  have hInit : ‖G.state (((s*T:ℝ):ℂ))‖ ≤ V := by
    have hh := matching_state_bound G hs hk hb (hB.trans hBT) hAT
    rw [hDmatch] at hh
    dsimp only [V]
    linarith
  have hQ (u : ℝ) (hu : u ∈ Icc (-B) T) : ‖q ((s*u:ℝ):ℂ)‖ ≤ P := by
    have hku : ‖k*(Real.exp u:ℂ)‖ ≤ D := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le, ← hDmatch]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) (norm_nonneg _)
    have hcu : ‖c/(Real.exp u:ℂ)‖ ≤ K*Real.exp B := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,div_eq_mul_inv,← Real.exp_neg]
      exact mul_le_mul hcB (Real.exp_le_exp.mpr (by linarith [hu.1]))
        (Real.exp_pos _).le (zero_le_one.trans hK)
    have hsum : ‖k*(Real.exp u:ℂ)+b+c/(Real.exp u:ℂ)‖ ≤ D+K+K*Real.exp B :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hku hbB)) hcu)
    rw [hq u]
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_sub_le _ _) _).trans
    rw [norm_pow,show ‖(1/4:ℂ)‖ = 1/4 by norm_num]
    have hp := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    dsimp only [P]
    linarith
  let f : ℝ → State := fun x => G.state (((s*(T-x):ℝ):ℂ))
  let f' : ℝ → State := fun x =>
    (-(s:ℂ)) • rhs q (((s*(T-x):ℝ):ℂ)) (f x)
  have hder (x : ℝ) : HasDerivAt f (f' x) x := by
    have hd := ((hasDerivAt_const x T).sub (hasDerivAt_id x)).const_mul s
    have he : HasDerivAt (Complex.ofRealCLM ∘ fun u : ℝ => s*(T-u)) (-s:ℂ) x := by
      simpa only [zero_sub,mul_neg,mul_one,ofReal_neg,Complex.ofRealCLM_apply,Pi.sub_apply,id_eq] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    change HasDerivAt (G.state ∘ (fun x : ℝ => ((s*(T-x):ℝ):ℂ)))
      ((-(s:ℂ)) • rhs q (((s*(T-x):ℝ):ℂ)) (f x)) x
    exact (G.equation _).scomp x he
  have hAbs : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs,hs,Real.sqrt_one]
  have hfB (x : ℝ) (hx : x ∈ Ico 0 (T+B)) : ‖f' x‖ ≤ P*‖f x‖+0 := by
    have hx' : T-x ∈ Icc (-B) T := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    dsimp only [f']
    rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,hAbs,one_mul,add_zero]
    have hP₁ : 1 ≤ P := by dsimp only [P]; nlinarith
    exact rhs_bound hP₁ (hQ _ hx') (f x)
  have hstart : ‖f 0‖ ≤ V := by simpa only [f,sub_zero] using hInit
  have hcf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hder x).continuousAt)
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    hcf.continuousOn (fun x _ => (hder x).hasDerivWithinAt) hstart hfB
  have hExpEq : V*Real.exp ((N:ℝ)*(T+B)) =
      V*Real.exp ((N:ℝ)*(Real.log D+B))/‖k‖^N := by
    have he : Real.exp ((N:ℝ)*Real.log ‖k‖) = ‖k‖^N := by
      rw [Real.exp_nat_mul,Real.exp_log hk₀]
    have hSplit : (N:ℝ)*(T+B) = (N:ℝ)*(Real.log D+B) - (N:ℝ)*Real.log ‖k‖ := by
      dsimp only [T]
      rw [Real.log_div hD.ne' hk₀.ne']
      ring
    rw [hSplit,Real.exp_sub,he,mul_div_assoc]
  have hLocal (y : ℝ) (hy₀ : -B ≤ s*y) (hy₁ : s*y ≤ T) :
      ‖G.state (y:ℂ)‖ ≤ V*Real.exp ((N:ℝ)*(Real.log D+B))/‖k‖^N := by
    let x := T-s*y
    have hx : x ∈ Icc 0 (T+B) := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
    have hyx : s*(T-x) = y := by dsimp [x]; rw [sub_sub_cancel,← mul_assoc,← sq,hs,one_mul]
    have hh := hG x hx
    rw [gronwallBound_ε0,sub_zero] at hh
    change ‖G.state (((s*(T-x):ℝ):ℂ))‖ ≤ V*Real.exp (P*x) at hh
    rw [hyx] at hh
    apply hh.trans
    calc
      _ ≤ V*Real.exp ((N:ℝ)*(T+B)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hV
        exact (mul_le_mul_of_nonneg_left hx.2 hP).trans
          (mul_le_mul_of_nonneg_right hN (hx.1.trans hx.2))
      _ = _ := hExpEq
  constructor
  · intro y hy
    have hsy : |s*y| ≤ B := by simpa only [abs_mul,hAbs,one_mul] using hy
    exact hLocal y (abs_le.mp hsy).1 ((abs_le.mp hsy).2.trans hBT)
  · intro y hy
    by_cases ht : s*y ≤ T
    · exact (norm_fst_le _).trans (hLocal y hy ht)
    have ht' : 0 ≤ s*y := hB.trans (hBT.trans (le_of_not_ge ht))
    have hsy : s*(s*y) = y := by rw [← mul_assoc,← sq,hs,one_mul]
    have h := logEnd_tail_field G hs hk hb ht' (hAT.trans (lt_of_not_ge ht))
    rw [hsy] at h
    calc
      _ ≤ 2*Real.exp (-(s*y)/2) := h
      _ ≤ 2 := by
        exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))
      _ ≤ V := by dsimp only [V]; linarith
      _ ≤ V*Real.exp ((N:ℝ)*(T+B)) := le_mul_of_one_le_right hV
        (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hB.trans hBT) hB)))
      _ = _ := hExpEq

end
end ExtremalKerr.Radial.Entire
