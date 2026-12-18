import ExtremalKerr.OutgoingLimit
import ExtremalKerr.CurrentEnds
import ExtremalKerr.Wronskian

/-! Actual outgoing modes on the common ray and their Wronskian for upper-half-plane frequencies. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter Endpoint
open scoped Topology ComplexConjugate BoundedContinuousFunction

structure LogEnd (s : ℝ) (q : ℂ → ℂ) (k b c lam : ℂ) where
  amplitude : Amplitude (cutoff k b c lam)
  state : ℂ → State
  bound : AmplitudeBound k b c lam amplitude
  equation : ∀ Y, HasDerivAt state (rhs q Y (state Y)) Y
  agreement : EqOn state
    (endpointState s (outgoingField k b amplitude) (outgoingMomentum k b amplitude))
    (strip s k (cutoff k b c lam))

abbrev HorizonEnd (M m E S : ℝ) (ζ : ℂ) :=
  LogEnd (-1) (logQ M m E S ζ) (kappa M m ζ) (2*M*ζ) ζ (angularValue M m E S ζ)
abbrev InfinityEnd (M m E S : ℝ) (ζ : ℂ) :=
  LogEnd 1 (logQ M m E S ζ) ζ (2*M*ζ) (kappa M m ζ) (angularValue M m E S ζ)

theorem horizon_end {M m E S : ℝ} {ζ : ℂ} (hk : kappa M m ζ ≠ 0) (hb : 0 ≤ (2*(M:ℂ)*ζ).im) :
    Nonempty (HorizonEnd M m E S ζ) := by
  obtain ⟨f,F,ha,hF,he⟩ := horizon_exists (E := E) (S := S) hk hb
  exact ⟨⟨f,F,ha,hF,by simpa only [ofReal_neg,ofReal_one] using he⟩⟩

theorem infinity_end {M m E S : ℝ} {ζ : ℂ} (hk : ζ ≠ 0) (hb : 0 ≤ (2*(M:ℂ)*ζ).im) :
    Nonempty (InfinityEnd M m E S ζ) := by
  obtain ⟨f,F,ha,hF,he⟩ := infinity_exists (M := M) (m := m) (E := E) (S := S) hk hb
  exact ⟨⟨f,F,ha,hF,he⟩⟩

theorem kappa_im (M m : ℝ) (ζ : ℂ) : (kappa M m ζ).im = 2*M^2*ζ.im := by
  unfold kappa
  rw [← ofReal_pow, ← ofReal_ofNat (n := 2), ← ofReal_mul, ← ofReal_mul M m]
  simp only [sub_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,sub_zero]

theorem b_im (M : ℝ) (ζ : ℂ) : (2*(M:ℂ)*ζ).im = 2*M*ζ.im := by
  rw [← ofReal_ofNat (n := 2), ← ofReal_mul]
  simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]

theorem logQ_along (M m E S : ℝ) (ζ : ℂ) (y : ℝ) :
    logQ M m E S ζ (line (angle ζ (kappa M m ζ)) y) =
      Radial.potential M m E S ζ (rayX ζ (kappa M m ζ) y) := by
  unfold logQ rayX
  rw [exp_parts,line_re,line_im,mul_comm (Real.exp y : ℂ)]

theorem fst_hasDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {F : 𝕜 → State} {D : State} {z : 𝕜} (h : HasDerivAt F D z) :
    HasDerivAt (fun w => (F w).1) D.1 z :=
  (ContinuousLinearMap.fst 𝕜 ℂ ℂ).hasFDerivAt.comp_hasDerivAt z h

theorem snd_hasDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {F : 𝕜 → State} {D : State} {z : 𝕜} (h : HasDerivAt F D z) :
    HasDerivAt (fun w => (F w).2) D.2 z :=
  (ContinuousLinearMap.snd 𝕜 ℂ ℂ).hasFDerivAt.comp_hasDerivAt z h

theorem end_along_solves {q : ℂ → ℂ} {F : ℂ → State}
    (hF : ∀ Y, HasDerivAt F (rhs q Y (F Y)) Y) (θ : ℝ) :
    Solves (fun y => q (line θ y)) (fun y => (F (line θ y)).1) (fun y => (F (line θ y)).2) := by
  have hd (y : ℝ) := (hF (line θ y)).scomp y (line_deriv θ y)
  constructor
  · intro y
    have h := fst_hasDerivAt (hd y)
    simpa only [one_smul,rhs,Function.comp_apply] using h
  · intro y
    have h := snd_hasDerivAt (hd y)
    simpa only [one_smul,rhs,Function.comp_apply] using h

theorem rotation_positive {M m E S : ℝ} {ζ : ℂ} (hM : 0 < M) (hE : 0 ≤ E)
    (hS : S ≤ 1) (hζ : 0 ≤ ζ.im) (hk : 0 ≤ (kappa M m ζ).im)
    (hn : ζ ≠ 0) (hψ₀ : 0 < meanAngle ζ (kappa M m ζ))
    (hψ₁ : meanAngle ζ (kappa M m ζ) < Real.pi) (y : ℝ) :
    0 < (conj (Radial.phase ζ.arg) *
      logQ M m E S ζ (line (angle ζ (kappa M m ζ)) y)).im := by
  let k := kappa M m ζ
  have hα : 0 ≤ ζ.arg := arg_nonneg_iff.mpr hζ
  have hβ : 0 ≤ k.arg := arg_nonneg_iff.mpr hk
  have ha : 0 ≤ (Radial.phase ζ.arg).im := by
    rw [Radial.phase,exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hα (arg_le_pi _)
  have hb : 0 ≤ (Radial.phase k.arg).im := by
    rw [Radial.phase,exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hβ (arg_le_pi _)
  have hu : Radial.phase (meanAngle ζ k)^2 = Radial.phase ζ.arg * Radial.phase k.arg := by
    rw [sq,← phase_add,← phase_add]
    congr 1
    unfold meanAngle
    ring
  rw [logQ_along,potential_along]
  exact ray_positive hM hE hS (norm_pos_iff.mpr hn) (by unfold rayA; positivity)
    (phase_unit _) hu ha hb (phase_pos hψ₀ hψ₁)

theorem entire_wronskian {q : ℂ → ℂ} {F G : ℂ → State}
    (hf : ∀ Y, HasDerivAt F (rhs q Y (F Y)) Y)
    (hg : ∀ Y, HasDerivAt G (rhs q Y (G Y)) Y) (x y : ℂ) :
    wr (F x).1 (F x).2 (G x).1 (G x).2 =
      wr (F y).1 (F y).2 (G y).1 (G y).2 := by
  have hd (z : ℂ) : HasDerivAt (fun w => wr (F w).1 (F w).2 (G w).1 (G w).2) 0 z := by
    have H := ((fst_hasDerivAt (hf z)).mul (snd_hasDerivAt (hg z))).sub
      ((snd_hasDerivAt (hf z)).mul (fst_hasDerivAt (hg z)))
    apply (H.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
    unfold rhs
    dsimp only
    ring
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) x y

theorem kerr_current_signs {M m E S : ℝ} {ζ : ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1)
    (hζ : 0 ≤ ζ.im) (hζn : ζ ≠ 0) (hkn : kappa M m ζ ≠ 0)
    (hψ₀ : 0 < meanAngle ζ (kappa M m ζ)) (hψ₁ : meanAngle ζ (kappa M m ζ) < Real.pi)
    (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ) (y : ℝ) :
    let θ := angle ζ (kappa M m ζ)
    let γ := conj (Radial.phase ζ.arg)
    let a := H.state (line θ y)
    let b := G.state (line θ y)
    current γ a.1 a.2 < 0 ∧ 0 < current γ b.1 b.2 := by
  let k := kappa M m ζ
  let θ := angle ζ k
  let γ := conj (Radial.phase ζ.arg)
  have hk : 0 ≤ k.im := by rw [kappa_im]; positivity
  have hb : 0 ≤ (2*(M:ℂ)*ζ).im := by rw [b_im]; positivity
  have hθI : ζ.arg+1*θ = meanAngle ζ k := by unfold θ angle meanAngle; ring
  have hθH : k.arg+(-1)*θ = meanAngle ζ k := by unfold θ angle meanAngle; ring
  have hγ : γ.im ≤ 0 := by
    unfold γ Radial.phase
    rw [conj_im, exp_ofReal_mul_I_im]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (arg_nonneg_iff.mpr hζ) (arg_le_pi _))
  have hd := rotation_positive hM hE hS hζ hk hζn hψ₀ hψ₁
  have hI := outgoing_limit (s := 1) (by norm_num) hζn hb (by rwa [hθI]) (by rwa [hθI])
    G.bound G.agreement
  have hIn := outgoing_nonzero (s := 1) (by norm_num) hζn (by rwa [hθI]) (by rwa [hθI])
    G.bound G.agreement
  have hH := outgoing_limit (s := -1) (by norm_num) hkn hb (by rwa [hθH]) (by rwa [hθH])
    H.bound (by simpa only [ofReal_neg,ofReal_one] using H.agreement)
  have hHn := outgoing_nonzero (s := -1) (by norm_num) hkn (by rwa [hθH]) (by rwa [hθH])
    H.bound (by simpa only [ofReal_neg,ofReal_one] using H.agreement)
  have hIR : Tendsto (fun y => G.state (line θ y)) atTop (𝓝 0) := by simpa only [one_mul] using hI
  have hHL : Tendsto (fun y => H.state (line θ y)) atBot (𝓝 0) := by
    simpa only [neg_one_mul,Function.comp_def,neg_neg] using
      hH.comp (tendsto_neg_atBot_atTop (G := ℝ))
  have hNL : ∀ᶠ y in atBot, (H.state (line θ y)).1 ≠ 0 := by
    simpa only [neg_one_mul,neg_neg,Function.comp_def] using
      (tendsto_neg_atBot_atTop (G := ℝ)).eventually hHn
  have hNR : ∀ᶠ y in atTop, (G.state (line θ y)).1 ≠ 0 := by simpa only [one_mul] using hIn
  have hcL := (current_continuous γ).continuousAt.tendsto.comp hHL
  have hcR := (current_continuous γ).continuousAt.tendsto.comp hIR
  have hzC : current γ (0:State).1 (0:State).2 = 0 := by simp [current]
  change Tendsto (fun y => current γ (H.state (line θ y)).1 (H.state (line θ y)).2)
    atBot (𝓝 (current γ (0:State).1 (0:State).2)) at hcL
  change Tendsto (fun y => current γ (G.state (line θ y)).1 (G.state (line θ y)).2)
    atTop (𝓝 (current γ (0:State).1 (0:State).2)) at hcR
  rw [hzC] at hcL hcR
  exact ⟨current_of_left (end_along_solves H.equation θ) hγ hd hcL hNL y,
    current_of_right (end_along_solves G.equation θ) hγ hd hcR hNR y⟩

theorem kerr_wronskian_ne_zero {M m E S : ℝ} {ζ : ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1)
    (hζ : 0 ≤ ζ.im) (hζn : ζ ≠ 0) (hkn : kappa M m ζ ≠ 0)
    (hψ₀ : 0 < meanAngle ζ (kappa M m ζ)) (hψ₁ : meanAngle ζ (kappa M m ζ) < Real.pi)
    (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ) (Y : ℂ) :
    wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2 ≠ 0 := by
  obtain ⟨hH,hG⟩ := kerr_current_signs hM hE hS hζ hζn hkn hψ₀ hψ₁ H G 0
  have hg : ‖conj (Radial.phase ζ.arg)‖ = 1 := by rw [norm_conj,phase_norm]
  have hc := wronskian_lower hg hH hG
  have hp := mul_pos (by norm_num : (0:ℝ) < 2)
    (Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr hH) hG))
  rw [entire_wronskian H.equation G.equation Y (line (angle ζ (kappa M m ζ)) 0)]
  exact norm_pos_iff.mp (hp.trans_le hc)

theorem nonsingular_outgoing_pair {M m E S : ℝ} (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1)
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∃ (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ),
      ∀ Y, wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2 ≠ 0 := by
  have hkim : 0 < (kappa M m ζ).im := by rw [kappa_im]; positivity
  have hzn : ζ ≠ 0 := by intro hh; simp [hh] at hζ
  have hkn : kappa M m ζ ≠ 0 := by intro hh; simp [hh] at hkim
  have hb : 0 ≤ (2*(M:ℂ)*ζ).im := by rw [b_im]; positivity
  obtain ⟨H⟩ := horizon_end (E := E) (S := S) hkn hb
  obtain ⟨G⟩ := infinity_end (m := m) (E := E) (S := S) hzn hb
  have hα := upper_arg hζ
  have hβ := upper_arg hkim
  refine ⟨H,G,kerr_wronskian_ne_zero hM hE hS hζ.le hzn hkn ?_ ?_ H G⟩
  · unfold meanAngle
    linarith [hα.1,hβ.1]
  · unfold meanAngle
    linarith [hα.2,hβ.2]

end
end ExtremalKerr.Radial.Entire
