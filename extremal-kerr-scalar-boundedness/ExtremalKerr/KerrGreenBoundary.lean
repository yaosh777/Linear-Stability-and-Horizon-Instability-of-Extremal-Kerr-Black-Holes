import ExtremalKerr.LogEndBoundary
import ExtremalKerr.KerrGreenParameter

/-! Boundary continuity of the separated Kerr Green kernel away from the two radial thresholds. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Metric Endpoint
open scoped Topology

theorem arg_continuous_upper_nonzero {z : ℂ} (hn : z ≠ 0) :
    ContinuousWithinAt arg {z : ℂ | 0 ≤ z.im} z := by
  by_cases hs : z ∈ slitPlane
  · exact (continuousAt_arg hs).continuousWithinAt
  · rw [mem_slitPlane_iff,not_or,not_ne_iff] at hs
    have hr : z.re < 0 := lt_of_le_of_ne (le_of_not_gt hs.1) (fun he => hn (Complex.ext he hs.2))
    exact continuousWithinAt_arg_of_re_neg_of_im_zero hr hs.2

theorem separated_end_along_continuous {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {U : Set X} {s : ℝ} (hs : s^2 = 1) {k b c lam : X → ℂ}
    (hk : Continuous k) (hb : Continuous b) (hc : Continuous c) (hl : Continuous lam)
    (hIm : ∀ p ∈ U, 0 ≤ (k p).im) (hn : ∀ p ∈ U, k p ≠ 0) (hDamp : ∀ p ∈ U, 0 ≤ (b p).im)
    (G : ∀ p ∈ U, LogEnd s (separatedQ s (k p) (b p) (c p) (lam p)) (k p) (b p) (c p) (lam p))
    {Y : X → ℂ} (hY : ContinuousOn Y U) : ContinuousOn (fun p => logStateAt G (Y p) p) U := by
  intro p hp
  let C := fun z => integralCost (b z) (c z*(-I*k z)) (lam z)
  let R := max 1 (C p+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hCR : C p < R := (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨o,ho⟩ := strip_point hs (k p) R
  have hcost : Continuous C := by
    unfold C integralCost ratioBound residualBound
    fun_prop
  have hrad : ContinuousAt (fun z => Real.log (R/‖k z‖)) p :=
    (continuousAt_const.div hk.continuousAt.norm (norm_ne_zero_iff.mpr (hn p hp))).log
      (div_ne_zero (ne_of_gt (zero_lt_one.trans_le hR)) (norm_ne_zero_iff.mpr (hn p hp)))
  have hArg : ContinuousWithinAt (fun z => (k z).arg) U p :=
    (arg_continuous_upper_nonzero (hn p hp)).comp hk.continuousWithinAt hIm
  have hStrip : ∀ᶠ z in 𝓝[U] p, o ∈ strip s (k z) R := by
    have h₁ : ∀ᶠ z in 𝓝[U] p, Real.log (R/‖k z‖) < s*o.re :=
      hrad.continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (show Real.log (R/‖k p‖) < s*o.re from ho.1))
    have h₂ := hArg.neg.tendsto.eventually (gt_mem_nhds (show -(k p).arg < s*o.im from ho.2.1))
    have h₃ := (continuousWithinAt_const.sub hArg).tendsto.eventually
      (lt_mem_nhds (show s*o.im < Real.pi-(k p).arg from ho.2.2))
    filter_upwards [h₁,h₂,h₃] with z h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  let V := {z | z ∈ U ∧ z ∈ ball p 1 ∧ C z < R ∧ o ∈ strip s (k z) R}
  have hV : V ∈ 𝓝[U] p := by
    have hC : ∀ᶠ z in 𝓝[U] p, C z < R :=
      hcost.continuousAt.continuousWithinAt.tendsto.eventually (gt_mem_nhds hCR)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p zero_lt_one),
      hC,hStrip] with z hz hbz hCz hsz
    exact ⟨hz,hbz,hCz,hsz⟩
  have hpV : p ∈ V := ⟨hp,mem_ball_self zero_lt_one,hCR,ho⟩
  have hVU : V ⊆ U := fun _ hz => hz.1
  let F : VolterraFamily V R := ⟨b,fun z => c z*(-I*k z),lam,hR,
    fun z hz => by linarith [hDamp z (hVU hz)],fun _ hz => hz.2.2.1.le⟩
  let q := fun z => separatedQ s (k z) (b z) (c z) (lam z)
  have hJoint : Continuous (fun z : X × ℂ => q z.1 z.2) := by
    have hZ : Continuous (fun z : X × ℂ => endpointPosition s z.2) :=
      continuous_snd.const_mul (s:ℂ) |>.cexp
    change Continuous (fun z : X × ℂ =>
      (k z.1*endpointPosition s z.2+b z.1+c z.1/endpointPosition s z.2)^2-lam z.1-1/4)
    exact (((((hk.comp continuous_fst).mul hZ).add (hb.comp continuous_fst)).add
      ((hc.comp continuous_fst).div hZ (fun _ => exp_ne_zero _))).pow 2).sub
      (hl.comp continuous_fst) |>.sub continuous_const
  have hBound (r : ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ V, ∀ Z ∈ closedBall o r, ‖q z Z‖ ≤ B := by
    let K := closedBall p 1 ×ˢ closedBall o (max 1 r)
    have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hKN : K.Nonempty := ⟨(p,o),mem_closedBall_self zero_le_one,
      mem_closedBall_self (zero_le_one.trans (le_max_left _ _))⟩
    obtain ⟨v,_,hMax⟩ := hK.exists_isMaxOn hKN hJoint.norm.continuousOn
    refine ⟨max 1 ‖q v.1 v.2‖,le_max_left _ _,?_⟩
    intro z hz Z hZ
    exact (hMax (show (z,Z) ∈ K from ⟨ball_subset_closedBall hz.2.1,
      closedBall_subset_closedBall (le_max_right _ _) hZ⟩)).trans (le_max_right _ _)
  have hSlit (z : X) (hz : z ∈ V) : -I*k z ∈ slitPlane := by
    have hr : 0 ≤ (-I*k z).re := by
      simpa only [mul_re,neg_re,I_re,neg_im,I_im,neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg] using
        (hIm z (hVU hz))
    rw [mem_slitPlane_iff]
    rcases hr.eq_or_lt with he|he
    · exact Or.inr fun hi => (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (hn z (hVU hz)))
        (Complex.ext he.symm hi)
    · exact Or.inl he
  let GV := fun z hz => G z (hVU hz)
  have hVcont := log_end_state_along_continuous F hb.continuousOn
    (hc.mul (continuous_const.mul hk)).continuousOn hl.continuousOn hk.continuousOn
    hSlit (fun _ _ => rfl) (fun z => separatedQ_hol s (k z) (b z) (c z) (lam z))
    hJoint.continuousOn GV (fun _ hz => hz.2.2.2) hBound (hY.mono hVU)
  have hEq : (fun z => logStateAt G (Y z) z) =ᶠ[𝓝[U] p] fun z => logStateAt GV (Y z) z := by
    filter_upwards [hV] with z hz
    simp only [logStateAt,dite_eq_left hz,dite_eq_left (hVU hz),GV]
  exact ((hVcont p hpV).mono_of_mem_nhdsWithin hV).congr_of_eventuallyEq_of_mem hEq hp

theorem separated_end_continuous {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {U : Set X} {s : ℝ} (hs : s^2 = 1) {k b c lam : X → ℂ}
    (hk : Continuous k) (hb : Continuous b) (hc : Continuous c) (hl : Continuous lam)
    (hIm : ∀ p ∈ U, 0 ≤ (k p).im) (hn : ∀ p ∈ U, k p ≠ 0) (hDamp : ∀ p ∈ U, 0 ≤ (b p).im)
    (G : ∀ p ∈ U, LogEnd s (separatedQ s (k p) (b p) (c p) (lam p)) (k p) (b p) (c p) (lam p))
    (Y : ℂ) : ContinuousOn (logStateAt G Y) U :=
  separated_end_along_continuous hs hk hb hc hl hIm hn hDamp G (Y := fun _ => Y) continuousOn_const

theorem kerr_separated_ends_closed {M m : ℝ} (hM : 0 < M) {ζ : ℂ} (hζ : 0 ≤ ζ.im)
    (hzn : ζ ≠ 0) (hkn : kappa M m ζ ≠ 0) (lam : ℂ) :
    Nonempty (SeparatedHorizonEnd M m ζ lam) ∧ Nonempty (SeparatedInfinityEnd M m ζ lam) := by
  have hb : 0 ≤ (2*(M:ℂ)*ζ).im := by rw [b_im]; positivity
  obtain ⟨H⟩ := separated_end_exists (s := -1) (c := ζ) (lam := lam) (by norm_num) hkn hb
  exact ⟨⟨H.withPotential (kerrSeparatedQ_horizon M m ζ lam)⟩,separated_end_exists (by norm_num) hzn hb⟩

theorem kerr_separated_ends_along_continuous {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {U : Set X} {M m : ℝ} (hM : 0 < M)
    {ζ lam : X → ℂ} (hζ : Continuous ζ) (hl : Continuous lam)
    (hIm : ∀ p ∈ U, 0 ≤ (ζ p).im) (hζn : ∀ p ∈ U, ζ p ≠ 0) (hkn : ∀ p ∈ U, kappa M m (ζ p) ≠ 0)
    (H : ∀ p ∈ U, SeparatedHorizonEnd M m (ζ p) (lam p))
    (G : ∀ p ∈ U, SeparatedInfinityEnd M m (ζ p) (lam p)) {Y : X → ℂ} (hY : ContinuousOn Y U) :
    ContinuousOn (fun p => logStateAt H (Y p) p) U ∧ ContinuousOn (fun p => logStateAt G (Y p) p) U := by
  have hk : Continuous (fun p => kappa M m (ζ p)) := by
    unfold kappa
    fun_prop
  have hkIm (p : X) (hp : p ∈ U) : 0 ≤ (kappa M m (ζ p)).im := by
    have h := hIm p hp
    rw [kappa_im]; positivity
  have hbIm (p : X) (hp : p ∈ U) : 0 ≤ (2*(M:ℂ)*ζ p).im := by
    have h := hIm p hp
    rw [b_im]; positivity
  let H' := fun p hp => (H p hp).withPotential (kerrSeparatedQ_horizon M m (ζ p) (lam p)).symm
  have hh := separated_end_along_continuous (s := -1) (by norm_num) hk
    (continuous_const.mul hζ) hζ hl hkIm hkn hbIm H' hY
  have he (p : X) (hp : p ∈ U) : logStateAt H (Y p) p = logStateAt H' (Y p) p := by
    simp only [logStateAt,dite_eq_left hp,H',LogEnd.withPotential]
  exact ⟨hh.congr he,separated_end_along_continuous (by norm_num) hζ
    (continuous_const.mul hζ) hk hl hIm hζn hbIm G hY⟩

theorem kerr_separated_ends_continuous {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {U : Set X} {M m : ℝ} (hM : 0 < M)
    {ζ lam : X → ℂ} (hζ : Continuous ζ) (hl : Continuous lam)
    (hIm : ∀ p ∈ U, 0 ≤ (ζ p).im) (hζn : ∀ p ∈ U, ζ p ≠ 0) (hkn : ∀ p ∈ U, kappa M m (ζ p) ≠ 0)
    (H : ∀ p ∈ U, SeparatedHorizonEnd M m (ζ p) (lam p))
    (G : ∀ p ∈ U, SeparatedInfinityEnd M m (ζ p) (lam p)) (Y : ℂ) :
    ContinuousOn (logStateAt H Y) U ∧ ContinuousOn (logStateAt G Y) U :=
  kerr_separated_ends_along_continuous hM hζ hl hIm hζn hkn H G
    (Y := fun _ => Y) continuousOn_const

theorem kerr_separated_green_continuous {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {U : Set X} {M m : ℝ} (hM : 0 < M)
    {ζ lam : X → ℂ} (hζ : Continuous ζ) (hl : Continuous lam)
    (hIm : ∀ p ∈ U, 0 ≤ (ζ p).im) (hζn : ∀ p ∈ U, ζ p ≠ 0) (hkn : ∀ p ∈ U, kappa M m (ζ p) ≠ 0)
    (H : ∀ p ∈ U, SeparatedHorizonEnd M m (ζ p) (lam p))
    (G : ∀ p ∈ U, SeparatedInfinityEnd M m (ζ p) (lam p)) (x y : ℝ) :
    let W := parameterWronskian (logStateAt H 0) (logStateAt G 0)
    ContinuousOn (fun p => greenKernel (fun z => (logStateAt H z p).1)
      (fun z => (logStateAt G z p).1) (W p) y x) {p ∈ U | W p ≠ 0} := by
  dsimp only
  let W := parameterWronskian (logStateAt H 0) (logStateAt G 0)
  have hS := kerr_separated_ends_continuous hM hζ hl hIm hζn hkn H G
  have hW : ContinuousOn W U := ((hS 0).1.fst.mul (hS 0).2.snd).sub ((hS 0).1.snd.mul (hS 0).2.fst)
  have hSub : {p ∈ U | W p ≠ 0} ⊆ U := fun _ hp => hp.1
  have hw0 : ∀ p ∈ {p ∈ U | W p ≠ 0}, W p ≠ 0 := fun _ hp => hp.2
  exact (((hS (min y x : ℝ)).1.fst.mul (hS (max y x : ℝ)).2.fst).mono hSub).div
    (hW.mono hSub) hw0

end
end ExtremalKerr.Radial.Entire
