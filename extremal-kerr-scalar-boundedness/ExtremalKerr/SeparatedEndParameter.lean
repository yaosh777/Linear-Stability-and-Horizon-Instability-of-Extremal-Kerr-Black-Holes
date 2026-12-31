import ExtremalKerr.LogEndParameter

/-! Holomorphic outgoing states for a varying separation constant. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Metric Endpoint
open scoped Topology

def separatedQ (s : ℝ) (k b c lam Y : ℂ) : ℂ :=
  let z := endpointPosition s Y
  (k*z+b+c/z)^2-lam-1/4

theorem separatedQ_scaled (s : ℝ) (k b c lam Y : ℂ) :
    endpointPosition s Y ^ 2 * Endpoint.potential k b c lam (endpointPosition s Y) - 1/4 =
      separatedQ s k b c lam Y := by
  unfold separatedQ Endpoint.potential
  dsimp only
  field_simp [endpointPosition, Complex.exp_ne_zero]

theorem separatedQ_hol (s : ℝ) (k b c lam : ℂ) :
    Differentiable ℂ (separatedQ s k b c lam) := by
  have hz : Differentiable ℂ (endpointPosition s) := fun Y => (position_deriv s Y).differentiableAt
  exact ((((hz.const_mul k).add (differentiable_const b)).add
    ((differentiable_const c).div hz (fun Y => exp_ne_zero _))).pow 2).sub
    (differentiable_const lam) |>.sub (differentiable_const (1/4))

theorem separatedQ_joint_hol {U : Set ℂ} (s : ℝ) {k b c lam : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k U) (hb : DifferentiableOn ℂ b U)
    (hc : DifferentiableOn ℂ c U) (hl : DifferentiableOn ℂ lam U) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => separatedQ s (k p.1) (b p.1) (c p.1) (lam p.1) p.2)
      (U ×ˢ univ) := by
  have hMap : MapsTo (Prod.fst : ℂ × ℂ → ℂ) (U ×ˢ (univ : Set ℂ)) U := fun _ hp => hp.1
  have hk' := hk.comp differentiableOn_fst hMap
  have hb' := hb.comp differentiableOn_fst hMap
  have hc' := hc.comp differentiableOn_fst hMap
  have hl' := hl.comp differentiableOn_fst hMap
  have hz : DifferentiableOn ℂ (fun p : ℂ × ℂ => endpointPosition s p.2) (U ×ˢ univ) :=
    (differentiableOn_snd.const_mul (s:ℂ)).cexp
  have hzn : ∀ p : ℂ × ℂ, p ∈ U ×ˢ (univ : Set ℂ) → endpointPosition s p.2 ≠ 0 :=
    fun p _ => exp_ne_zero ((s:ℂ)*p.2)
  let z := fun p : ℂ × ℂ => endpointPosition s p.2
  have hEq : (fun p : ℂ × ℂ => separatedQ s (k p.1) (b p.1) (c p.1) (lam p.1) p.2) =
      (((k ∘ Prod.fst)*z+(b ∘ Prod.fst)+(c ∘ Prod.fst)*z⁻¹)^2-(lam ∘ Prod.fst)-(fun _ => 1/4)) := by
    funext p
    simp only [separatedQ,z,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,Pi.pow_apply,
      Function.comp_apply,div_eq_mul_inv]
  rw [hEq]
  exact (((((hk'.mul hz).add hb').add (hc'.mul (hz.inv hzn))).pow 2).sub hl').sub (differentiableOn_const (1/4))

theorem separated_end_exists {s : ℝ} (hs : s^2 = 1) {k b c lam : ℂ}
    (hk : k ≠ 0) (hb : 0 ≤ b.im) :
    Nonempty (LogEnd s (separatedQ s k b c lam) k b c lam) := by
  obtain ⟨f,hf,hout⟩ := outgoing_data (c := c) (lam := lam) hk (by linarith [hb])
  have hs' : (s:ℂ)^2 = 1 := by exact_mod_cast hs
  have hd (Y : ℂ) (hY : Y ∈ strip s k (cutoff k b c lam)) := by
    have h := hout (endpointPosition s Y) (strip_maps hk (cutoff_pos _ _ _ _) hY)
    have hn := endpointState_deriv hs' h.1 h.2
    exact hn.congr_deriv (congrArg (fun v => ((endpointState s (outgoingField k b f)
      (outgoingMomentum k b f) Y).2,-v*(endpointState s (outgoingField k b f)
      (outgoingMomentum k b f) Y).1)) (separatedQ_scaled s k b c lam Y))
  obtain ⟨F,hF,he⟩ := extend_on_strip hs (separatedQ_hol s k b c lam) hd
  exact ⟨⟨f,F,hf,hF,he⟩⟩

theorem separated_end_hol {U : Set ℂ} (hU : IsOpen U) {s : ℝ} (hs : s^2 = 1)
    {k b c lam : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k U) (hb : DifferentiableOn ℂ b U)
    (hc : DifferentiableOn ℂ c U) (hl : DifferentiableOn ℂ lam U)
    (hIm : ∀ p ∈ U, 0 < (k p).im) (hDamp : ∀ p ∈ U, 0 ≤ (b p).im)
    (G : ∀ p ∈ U, LogEnd s (separatedQ s (k p) (b p) (c p) (lam p)) (k p) (b p) (c p) (lam p))
    (Y : ℂ) : DifferentiableOn ℂ (logStateAt G Y) U := by
  intro p hp
  let C := fun p => integralCost (b p) (c p*(-I*k p)) (lam p)
  let R := max 1 (C p+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hCR : C p < R := (lt_add_one _).trans_le (le_max_right _ _)
  have hn (z : ℂ) (hz : z ∈ U) : k z ≠ 0 := fun hz' => by
    simpa [hz'] using hIm z hz
  let x := Real.log (R/‖k p‖)+1
  let o : ℂ := (s*x:ℝ)
  have hox : s*o.re = x := by
    simp only [o,ofReal_re,← mul_assoc,← sq,hs,one_mul]
  have hoy : o.im = 0 := ofReal_im _
  have hpU := hU.mem_nhds hp
  have hk₀ := (hk.differentiableAt hpU).continuousAt
  have hb₀ := (hb.differentiableAt hpU).continuousAt
  have hc₀ := (hc.differentiableAt hpU).continuousAt
  have hl₀ := (hl.differentiableAt hpU).continuousAt
  have hcost : ContinuousAt C p := by
    have hcont : Continuous (fun r : ℂ × ℂ × ℂ => integralCost r.1 r.2.1 r.2.2) := by
      unfold integralCost ratioBound residualBound
      fun_prop
    exact hcont.continuousAt.comp (hb₀.prodMk ((hc₀.mul (continuousAt_const.mul hk₀)).prodMk hl₀))
  have hrad : ContinuousAt (fun z => Real.log (R/‖k z‖)) p :=
    (continuousAt_const.div hk₀.norm (norm_ne_zero_iff.mpr (hn p hp))).log
      (div_ne_zero (ne_of_gt (zero_lt_one.trans_le hR)) (norm_ne_zero_iff.mpr (hn p hp)))
  have hNear : {z | z ∈ U ∧ C z < R ∧ Real.log (R/‖k z‖) < x} ∈ 𝓝 p :=
    inter_mem hpU (inter_mem (hcost.tendsto.eventually (gt_mem_nhds hCR))
      (hrad.tendsto.eventually (gt_mem_nhds (lt_add_one (Real.log (R/‖k p‖))))))
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let V := ball p (d/2)
  have hV : IsOpen V := isOpen_ball
  have hpV : p ∈ V := mem_ball_self (half_pos hd)
  have hClosed : closedBall p (d/2) ⊆ ball p d := closedBall_subset_ball (half_lt_self hd)
  have hSub : V ⊆ ball p d := ball_subset_closedBall.trans hClosed
  have hVU : V ⊆ U := fun z hz => (hBall (hSub hz)).1
  let F : VolterraFamily V R :=
    ⟨b,fun z => c z*(-I*k z),lam,hR,fun z hz => by linarith [hDamp z (hVU hz)],
      fun z hz => (hBall (hSub hz)).2.1.le⟩
  let q := fun z => separatedQ s (k z) (b z) (c z) (lam z)
  have hJoint := separatedQ_joint_hol s hk hb hc hl
  have hBound (r : ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ V, ∀ Z ∈ closedBall o r, ‖q z Z‖ ≤ B := by
    let K := closedBall p (d/2) ×ˢ closedBall o (max 1 r)
    have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hKU : K ⊆ U ×ˢ univ := fun z hz => ⟨(hBall (hClosed hz.1)).1,mem_univ _⟩
    have hKN : K.Nonempty := ⟨(p,o),mem_closedBall_self (half_pos hd).le,
      mem_closedBall_self (zero_le_one.trans (le_max_left _ _))⟩
    obtain ⟨v,hv,hMax⟩ := hK.exists_isMaxOn hKN (hJoint.continuousOn.norm.mono hKU)
    refine ⟨max 1 ‖q v.1 v.2‖,le_max_left _ _,?_⟩
    intro z hz Z hZ
    exact (hMax (show (z,Z) ∈ K from ⟨ball_subset_closedBall hz,
      closedBall_subset_closedBall (le_max_right _ _) hZ⟩)).trans (le_max_right _ _)
  have ho (z : ℂ) (hz : z ∈ V) : o ∈ strip s (k z) R := by
    have hArg := upper_arg (hIm z (hVU hz))
    refine ⟨?_,?_,?_⟩
    · change Real.log (R/‖k z‖) < s*o.re
      rw [hox]
      exact (hBall (hSub hz)).2.2
    · change -(k z).arg < s*o.im
      rw [hoy,mul_zero]
      exact neg_lt_zero.mpr hArg.1
    · change s*o.im < Real.pi-(k z).arg
      rw [hoy,mul_zero]
      exact sub_pos.mpr hArg.2
  have hSlit (z : ℂ) (hz : z ∈ V) : -I*k z ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by
      simpa only [mul_re,neg_re,I_re,neg_im,I_im,neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg] using
        (hIm z (hVU hz))))
  let GV := fun z hz => G z (hVU hz)
  have hVhol := log_end_state_hol F hV (hb.mono hVU)
    ((hc.mono hVU).mul ((differentiableOn_const _).mul (hk.mono hVU))) (hl.mono hVU) (hk.mono hVU)
    hSlit (fun _ _ => rfl) (fun z => separatedQ_hol s (k z) (b z) (c z) (lam z))
    (hJoint.mono (Set.prod_mono hVU Subset.rfl)) GV ho hBound Y
  have hEq : logStateAt G Y =ᶠ[𝓝 p] logStateAt GV Y := by
    filter_upwards [hV.mem_nhds hpV] with z hz
    simp only [logStateAt,dite_eq_left hz,dite_eq_left (hVU hz),GV]
  exact ((hVhol.differentiableAt (hV.mem_nhds hpV)).congr_of_eventuallyEq hEq).differentiableWithinAt

end
end ExtremalKerr.Radial.Entire
