import ExtremalKerr.VolterraBoundary
import ExtremalKerr.EntireBoundary
import ExtremalKerr.LogEndParameter

/-! Continuity of the radial initial-value continuation from normalized endpoint data. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Metric Endpoint
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

theorem entire_solution_along_continuous {U : Set X}
    {q : X → ℂ → ℂ} {F : X → ℂ → State} {o : ℂ}
    (hq : ∀ p, Differentiable ℂ (q p))
    (hJoint : ContinuousOn (fun p : X × ℂ => q p.1 p.2) (U ×ˢ univ))
    (hBound : ∀ R : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hF : ∀ p ∈ U, ∀ Y, HasDerivAt (F p) (rhs (q p) Y (F p Y)) Y)
    (hAnchor : ContinuousOn (fun p => F p o) U) {Y : X → ℂ} (hY : ContinuousOn Y U) :
    ContinuousOn (fun p => F p (Y p)) U := by
  intro p hp
  let u := fun p => F p o
  let R := ‖Y p-o‖+1
  obtain ⟨C,hC,hQ⟩ := hBound R
  let B := ‖u p‖+1
  have hb : ∀ᶠ z in 𝓝[U] p, ‖u z‖ ≤ B := by
    have hcont := (hAnchor p hp).norm
    exact (hcont.tendsto.eventually (gt_mem_nhds (show ‖u p‖ < B by dsimp [B]; linarith))).mono
      (fun _ h => h.le)
  have hRad : ∀ᶠ z in 𝓝[U] p, Y z ∈ closedBall o R := by
    have ho : ContinuousWithinAt (fun _ : X => o) U p := continuousWithinAt_const
    have hc := ((hY p hp).sub ho).norm
    exact (hc.tendsto.eventually (gt_mem_nhds (lt_add_one ‖Y p-o‖))).mono
      (fun _ hz => mem_closedBall_iff_norm.mpr hz.le)
  let V := {z : X | z ∈ U ∧ ‖u z‖ ≤ B ∧ Y z ∈ closedBall o R}
  have hV : V ∈ 𝓝[U] p := inter_mem self_mem_nhdsWithin (inter_mem hb hRad)
  have hpV : p ∈ V := ⟨hp,lt_add_one _ |>.le,mem_closedBall_iff_norm.mpr (lt_add_one _ |>.le)⟩
  have hVU : V ⊆ U := fun _ hz => hz.1
  have hPath (Z : X → ℂ) (hZ : ContinuousOn Z V) (_ : MapsTo Z V (closedBall o R)) :
      ContinuousOn (fun z => q z (Z z)) V :=
    hJoint.comp (continuousOn_id.prodMk hZ) (fun z hz => ⟨hVU hz,mem_univ _⟩)
  have hS := sumTerms_along_continuous hC hq (fun z hz => hQ z (hVU hz))
    (hAnchor.mono hVU) (fun z hz => hz.2.1) hPath (hY.mono hVU) (fun z hz => hz.2.2)
  have hE : (fun z => F z (Y z)) =ᶠ[𝓝[U] p] fun z => sumTerms (q z) o (u z) (Y z) := by
    filter_upwards [hV] with z hz
    have hs := sumTerms_solves (hq z) o (u z)
    have he := eq_on isOpen_univ isPreconnected_univ (mem_univ o) (hq z).continuous
      (fun w _ => hF z (hVU hz) w) (fun w _ => hs.2 w) hs.1.symm
    exact he (mem_univ (Y z))
  exact ((hS p hpV).mono_of_mem_nhdsWithin hV).congr_of_eventuallyEq_of_mem hE hp

theorem entire_solution_parameter_continuous {U : Set X}
    {q : X → ℂ → ℂ} {F : X → ℂ → State} {o : ℂ}
    (hq : ∀ p, Differentiable ℂ (q p))
    (hJoint : ContinuousOn (fun p : X × ℂ => q p.1 p.2) (U ×ˢ univ))
    (hBound : ∀ R : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hF : ∀ p ∈ U, ∀ Y, HasDerivAt (F p) (rhs (q p) Y (F p Y)) Y)
    (hAnchor : ContinuousOn (fun p => F p o) U) (Y : ℂ) :
    ContinuousOn (fun p => F p Y) U :=
  entire_solution_along_continuous hq hJoint hBound hF hAnchor (Y := fun _ => Y) continuousOn_const

theorem log_end_anchor_continuous {U : Set X} {R σ : ℝ} (F : VolterraFamily U R)
    (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U) (hl : ContinuousOn F.lam U)
    {k c : X → ℂ} (hk : ContinuousOn k U)
    (hks : ∀ p ∈ U, -I*k p ∈ slitPlane)
    (hco : ∀ p ∈ U, F.c p = c p*(-I*k p))
    {q : X → ℂ → ℂ}
    (G : ∀ p ∈ U, LogEnd σ (q p) (k p) (F.b p) (c p) (F.lam p))
    {o : ℂ} (hAnchor : ∀ p ∈ U, o ∈ strip σ (k p) R) :
    ContinuousOn (logStateAt G o) U := by
  let z₀ := endpointPosition σ o
  let h₀ := halfWeight σ o
  have hkn (p : X) (hp : p ∈ U) : k p ≠ 0 := fun h => slitPlane_ne_zero (hks p hp) (by simp [h])
  have hR : 0 < R := zero_lt_one.trans_le F.cutoff
  have hw : MapsTo (fun p => toRay (k p) z₀) U (openRegion R) :=
    fun p hp => strip_maps (hkn p hp) hR (hAnchor p hp)
  have hd := F.endpoint_continuous (Subset.rfl : U ⊆ U) hb hc hl hk continuousOn_const hks hw
  have h1 := (continuousOn_const (c := h₀)).mul hd.fst
  have h2 := (continuousOn_const (c := (σ:ℂ)*h₀)).mul
    (((continuousOn_const (c := z₀)).mul hd.snd).sub
      (hd.fst.div (continuousOn_const (c := (2:ℂ))) (fun _ _ => two_ne_zero)))
  apply (h1.prodMk h2).congr
  intro p hp
  have hcut : cutoff (k p) (F.b p) (c p) (F.lam p) ≤ R := by
    unfold cutoff radius
    rw [← hco p hp]
    exact max_le F.cutoff (F.cost p hp)
  have hm : Real.log (cutoff (k p) (F.b p) (c p) (F.lam p)/‖k p‖) ≤ Real.log (R/‖k p‖) :=
    Real.log_le_log (div_pos (cutoff_pos _ _ _ _) (norm_pos_iff.mpr (hkn p hp)))
      (div_le_div_of_nonneg_right hcut (norm_nonneg _))
  have hStrip : o ∈ strip σ (k p) (cutoff (k p) (F.b p) (c p) (F.lam p)) :=
    ⟨hm.trans_lt (hAnchor p hp).1,(hAnchor p hp).2⟩
  have hEnd := F.endpointAt_eq (z := fun _ => z₀) hp (hco p hp) (hw hp) hcut (G p hp).bound.fixed
  simp only [logStateAt,dite_eq_left hp]
  rw [(G p hp).agreement hStrip]
  change endpointState σ (outgoingField (k p) (F.b p) (G p hp).amplitude)
    (outgoingMomentum (k p) (F.b p) (G p hp).amplitude) o =
      (h₀*(F.endpointAt k (fun _ => z₀) p).1,
        (σ:ℂ)*h₀*(z₀*(F.endpointAt k (fun _ => z₀) p).2-(F.endpointAt k (fun _ => z₀) p).1/2))
  rw [hEnd]
  rfl

theorem log_end_state_along_continuous {U : Set X} {R σ : ℝ} (F : VolterraFamily U R)
    (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U) (hl : ContinuousOn F.lam U)
    {k c : X → ℂ} (hk : ContinuousOn k U)
    (hks : ∀ p ∈ U, -I*k p ∈ slitPlane)
    (hco : ∀ p ∈ U, F.c p = c p*(-I*k p))
    {q : X → ℂ → ℂ} (hq : ∀ p, Differentiable ℂ (q p))
    (hJoint : ContinuousOn (fun p : X × ℂ => q p.1 p.2) (U ×ˢ univ))
    (G : ∀ p ∈ U, LogEnd σ (q p) (k p) (F.b p) (c p) (F.lam p))
    {o : ℂ} (hAnchor : ∀ p ∈ U, o ∈ strip σ (k p) R)
    (hBound : ∀ r : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ U, ∀ Y ∈ closedBall o r, ‖q p Y‖ ≤ C)
    {Y : X → ℂ} (hY : ContinuousOn Y U) :
    ContinuousOn (fun p => logStateAt G (Y p) p) U := by
  exact entire_solution_along_continuous (F := fun p Z => logStateAt G Z p) hq hJoint hBound
    (fun p hp Z => by simp only [logStateAt,dite_eq_left hp]; exact (G p hp).equation Z)
    (log_end_anchor_continuous F hb hc hl hk hks hco G hAnchor) hY

theorem log_end_state_continuous {U : Set X} {R σ : ℝ} (F : VolterraFamily U R)
    (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U) (hl : ContinuousOn F.lam U)
    {k c : X → ℂ} (hk : ContinuousOn k U)
    (hks : ∀ p ∈ U, -I*k p ∈ slitPlane)
    (hco : ∀ p ∈ U, F.c p = c p*(-I*k p))
    {q : X → ℂ → ℂ} (hq : ∀ p, Differentiable ℂ (q p))
    (hJoint : ContinuousOn (fun p : X × ℂ => q p.1 p.2) (U ×ˢ univ))
    (G : ∀ p ∈ U, LogEnd σ (q p) (k p) (F.b p) (c p) (F.lam p))
    {o : ℂ} (hAnchor : ∀ p ∈ U, o ∈ strip σ (k p) R)
    (hBound : ∀ r : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ U, ∀ Y ∈ closedBall o r, ‖q p Y‖ ≤ C)
    (Y : ℂ) :
    ContinuousOn (logStateAt G Y) U :=
  log_end_state_along_continuous F hb hc hl hk hks hco hq hJoint G hAnchor hBound
    (Y := fun _ => Y) continuousOn_const

/-- An entire radial solution with holomorphic anchor data is jointly
continuous on a real radial line and a frequency disk. -/
theorem entire_state_real_joint_continuous {U : Set ℂ} {c : ℂ} {R : ℝ}
    {Q : ℂ → ℂ → ℂ} {F : ℂ → ℂ → State}
    (hQ : ∀ ζ, Differentiable ℂ (Q ζ))
    (hQJ : DifferentiableOn ℂ (fun p : ℂ × ℂ => Q p.1 p.2) (U ×ˢ univ))
    (hF : ∀ z, DifferentiableOn ℂ (fun ζ => F ζ z) U)
    (hODE : ∀ ζ ∈ U, ∀ z, HasDerivAt (F ζ) (rhs (Q ζ) z (F ζ z)) z)
    (hCV : closedBall c R ⊆ U) :
    ContinuousOn (fun p : ℝ × ℂ => F p.2 (p.1:ℂ)) (univ ×ˢ ball c R) := by
  have hVU := ball_subset_closedBall.trans hCV
  apply entire_solution_along_continuous (o := (0:ℂ)) (q := fun p : ℝ × ℂ => Q p.2)
    (F := fun p : ℝ × ℂ => F p.2) (Y := fun p : ℝ × ℂ => (p.1:ℂ)) (fun p => hQ p.2)
  · exact hQJ.continuousOn.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨hVU hp.1.2,mem_univ _⟩)
  · intro r
    have hc : IsCompact (closedBall c R ×ˢ closedBall (0:ℂ) r) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
      (hQJ.continuousOn.mono (fun _ h => ⟨hCV h.1,mem_univ _⟩))
    exact ⟨max 1 C,le_max_left _ _,fun p hp z hz =>
      (hC (p.2,z) ⟨ball_subset_closedBall hp.2,hz⟩).trans (le_max_right _ _)⟩
  · exact fun p hp z => hODE p.2 (hVU hp.2) z
  · exact (hF 0).continuousOn.comp continuous_snd.continuousOn (fun _ hp => hVU hp.2)
  · exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn

end
end ExtremalKerr.Radial.Entire
