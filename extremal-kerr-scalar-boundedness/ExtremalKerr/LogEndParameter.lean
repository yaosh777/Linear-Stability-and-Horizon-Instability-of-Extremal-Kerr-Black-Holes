import ExtremalKerr.ParametricEndpointState
import ExtremalKerr.EntireParameter
import ExtremalKerr.KerrModePair

/-! From holomorphic normalized endpoint data to holomorphic logarithmic radial states. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Metric Endpoint
open scoped Topology Classical

/-- Continuation preserves parameter holomorphy of initial data at a fixed radial point. -/
theorem entire_solution_parameter_hol_along {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ → ℂ → ℂ} {F : ℂ → ℂ → State} {o : ℂ}
    (hq : ∀ p, Differentiable ℂ (q p))
    (hJoint : DifferentiableOn ℂ (fun p : ℂ × ℂ => q p.1 p.2) (U ×ˢ univ))
    (hBound : ∀ R : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hF : ∀ p ∈ U, ∀ Y, HasDerivAt (F p) (rhs (q p) Y (F p Y)) Y)
    (hAnchor : DifferentiableOn ℂ (fun p => F p o) U) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z U) : DifferentiableOn ℂ (fun p => F p (Z p)) U := by
  intro p hp
  let u := fun p => F p o
  let R := ‖Z p-o‖+1
  obtain ⟨C,hC,hQ⟩ := hBound R
  let B := ‖u p‖+1
  have hb : ∀ᶠ z in 𝓝 p, ‖u z‖ ≤ B := by
    have hcont := (hAnchor.differentiableAt (hU.mem_nhds hp)).continuousAt.norm
    exact (hcont.tendsto.eventually (gt_mem_nhds (show ‖u p‖ < B by dsimp [B]; linarith))).mono
      (fun _ h => h.le)
  have hZB : ∀ᶠ v : ℂ in 𝓝 p, Z v ∈ closedBall o R := by
    have hC : ContinuousAt (fun v : ℂ => ‖Z v-o‖) p :=
      ((hZ.differentiableAt (hU.mem_nhds hp)).continuousAt.sub_const o).norm
    filter_upwards [(hC.tendsto.eventually (gt_mem_nhds (lt_add_one ‖Z p-o‖)))] with v hv
    exact mem_closedBall_iff_norm.mpr hv.le
  have hB : {z : ℂ | z ∈ U ∧ ‖u z‖ ≤ B ∧ Z z ∈ closedBall o R} ∈ 𝓝 p :=
    inter_mem (hU.mem_nhds hp) (hb.and hZB)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hB
  let V := ball p δ
  have hV : IsOpen V := isOpen_ball
  have hpV : p ∈ V := mem_ball_self hδ
  have hVU : V ⊆ U := fun z hz => (hball hz).1
  have hPath (Z : ℂ → ℂ) (hZ : DifferentiableOn ℂ Z V) (_ : MapsTo Z V (closedBall o R)) :
      DifferentiableOn ℂ (fun z => q z (Z z)) V :=
    hJoint.comp (differentiableOn_id.prodMk hZ) (fun z hz => ⟨hVU hz,mem_univ _⟩)
  have hS := sumTerms_parameter_hol_along hV hC hq (fun z hz => hQ z (hVU hz))
    (hAnchor.mono hVU) (fun z hz => (hball hz).2.1) hPath (hZ.mono hVU)
    (fun _ hz => (hball hz).2.2)
  have hE : (fun z => F z (Z z)) =ᶠ[𝓝 p] fun z => sumTerms (q z) o (u z) (Z z) := by
    filter_upwards [ball_mem_nhds p hδ] with z hz
    have hs := sumTerms_solves (hq z) o (u z)
    have he := eq_on isOpen_univ isPreconnected_univ (mem_univ o) (hq z).continuous
      (fun w _ => hF z (hVU hz) w) (fun w _ => hs.2 w) hs.1.symm
    exact he (mem_univ (Z z))
  exact ((hS.differentiableAt (hV.mem_nhds hpV)).congr_of_eventuallyEq hE).differentiableWithinAt

theorem entire_solution_parameter_hol {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ → ℂ → ℂ} {F : ℂ → ℂ → State} {o : ℂ}
    (hq : ∀ p, Differentiable ℂ (q p))
    (hJoint : DifferentiableOn ℂ (fun p : ℂ × ℂ => q p.1 p.2) (U ×ˢ univ))
    (hBound : ∀ R : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hF : ∀ p ∈ U, ∀ Y, HasDerivAt (F p) (rhs (q p) Y (F p Y)) Y)
    (hAnchor : DifferentiableOn ℂ (fun p => F p o) U) (Y : ℂ) :
    DifferentiableOn ℂ (fun p => F p Y) U :=
  entire_solution_parameter_hol_along hU hq hJoint hBound hF hAnchor (differentiableOn_const _)

def logStateAt {X : Type*} {U : Set X} {σ : ℝ} {q : X → ℂ → ℂ} {k b c lam : X → ℂ}
    (G : ∀ p ∈ U, LogEnd σ (q p) (k p) (b p) (c p) (lam p)) (Y : ℂ) (p : X) : State :=
  if hp : p ∈ U then (G p hp).state Y else 0

theorem log_end_anchor_hol {U : Set ℂ} {R σ : ℝ} (F : VolterraFamily U R) (hU : IsOpen U)
    (hb : DifferentiableOn ℂ F.b U) (hc : DifferentiableOn ℂ F.c U)
    (hl : DifferentiableOn ℂ F.lam U) {k c : ℂ → ℂ} (hk : DifferentiableOn ℂ k U)
    (hks : ∀ p ∈ U, -I*k p ∈ slitPlane)
    (hco : ∀ p ∈ U, F.c p = c p*(-I*k p))
    {q : ℂ → ℂ → ℂ}
    (G : ∀ p ∈ U, LogEnd σ (q p) (k p) (F.b p) (c p) (F.lam p))
    {o : ℂ} (hAnchor : ∀ p ∈ U, o ∈ strip σ (k p) R) :
    DifferentiableOn ℂ (logStateAt G o) U := by
  let z₀ := endpointPosition σ o
  let h₀ := halfWeight σ o
  have hkn (p : ℂ) (hp : p ∈ U) : k p ≠ 0 := fun h => slitPlane_ne_zero (hks p hp) (by simp [h])
  have hR : 0 < R := zero_lt_one.trans_le F.cutoff
  have hw : MapsTo (fun p => toRay (k p) z₀) U (openRegion R) :=
    fun p hp => strip_maps (hkn p hp) hR (hAnchor p hp)
  have hd := F.endpoint_hol (Subset.rfl : U ⊆ U) hU hb hc hl hk
    (differentiableOn_const (c := z₀)) hks hw
  have h1 := hd.fst.const_mul h₀
  have h2 := (((hd.snd.const_mul z₀).sub (hd.fst.div_const 2)).const_mul ((σ:ℂ)*h₀))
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

theorem log_end_state_hol {U : Set ℂ} {R σ : ℝ} (F : VolterraFamily U R) (hU : IsOpen U)
    (hb : DifferentiableOn ℂ F.b U) (hc : DifferentiableOn ℂ F.c U)
    (hl : DifferentiableOn ℂ F.lam U) {k c : ℂ → ℂ} (hk : DifferentiableOn ℂ k U)
    (hks : ∀ p ∈ U, -I*k p ∈ slitPlane)
    (hco : ∀ p ∈ U, F.c p = c p*(-I*k p))
    {q : ℂ → ℂ → ℂ} (hq : ∀ p, Differentiable ℂ (q p))
    (hJoint : DifferentiableOn ℂ (fun p : ℂ × ℂ => q p.1 p.2) (U ×ˢ univ))
    (G : ∀ p ∈ U, LogEnd σ (q p) (k p) (F.b p) (c p) (F.lam p))
    {o : ℂ} (hAnchor : ∀ p ∈ U, o ∈ strip σ (k p) R)
    (hBound : ∀ r : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ U, ∀ Y ∈ closedBall o r, ‖q p Y‖ ≤ C)
    (Y : ℂ) :
    DifferentiableOn ℂ (logStateAt G Y) U := by
  exact entire_solution_parameter_hol (F := fun p Z => logStateAt G Z p) hU hq hJoint hBound
    (fun p hp Z => by simp only [logStateAt,dite_eq_left hp]; exact (G p hp).equation Z)
    (log_end_anchor_hol F hU hb hc hl hk hks hco G hAnchor) Y

end
end ExtremalKerr.Radial.Entire
