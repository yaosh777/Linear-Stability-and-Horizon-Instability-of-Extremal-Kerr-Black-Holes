import ExtremalKerr.EndpointStrip

/-! The outgoing solution and its momentum on the full logarithmic plane. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Endpoint
open scoped BoundedContinuousFunction

def cost (b c lam : ℂ) := ratioBound b * residualBound I b c lam
def cutoff (k b c lam : ℂ) := Endpoint.radius b (c*(-I*k)) lam

def outgoingField (k b : ℂ) {R : ℝ} (f : Amplitude R) (z : ℂ) :=
  phaseConstant k b * normalizedField b f (toRay k z)

def outgoingMomentum (k b : ℂ) {R : ℝ} (f : Amplitude R) (z : ℂ) :=
  let w := toRay k z
  phaseConstant k b * (-I*k) *
    (Endpoint.phase I b w * (slope I b w*extended f w+deriv (extended f) w))

structure AmplitudeBound (k b c lam : ℂ) (f : Amplitude (cutoff k b c lam)) : Prop where
  fixed : ∀ z, f z = 1 - solutionIntegral b (c*(-I*k)) lam f z
  bounded : ‖f‖ ≤ 2
  leading : ∀ w : region (cutoff k b c lam), ‖f w-1‖ ≤ 4*cost b (c*(-I*k)) lam/‖w.val‖
  derivative : ∀ w : region (cutoff k b c lam), w.val ∈ openRegion (cutoff k b c lam) →
    ‖deriv (extended f) w.val‖ ≤ cost b (c*(-I*k)) lam/‖w.val‖^2

theorem outgoing_data {k b c lam : ℂ} (hk : k ≠ 0) (hb : -1 ≤ b.im) :
    ∃ f : Amplitude (cutoff k b c lam), AmplitudeBound k b c lam f ∧
      ∀ z, toRay k z ∈ openRegion (cutoff k b c lam) →
        HasDerivAt (outgoingField k b f) (outgoingMomentum k b f z) z ∧
        HasDerivAt (outgoingMomentum k b f)
          (-Endpoint.potential k b c lam z * outgoingField k b f z) z := by
  obtain ⟨f,hfix,_⟩ := volterra_exists (c := c*(-I*k)) (lam := lam) hb
  obtain ⟨hn,he,_,hd,hsol⟩ := normalized_fixed_properties (le_max_left _ _) hb (le_max_right _ _) hfix
  refine ⟨f,⟨hfix,hn,he,hd⟩,?_⟩
  intro z hz
  have hz' : z ≠ 0 := by
    intro heq
    simp [heq,toRay,openRegion] at hz
  obtain ⟨hA,hP⟩ := hsol ⟨toRay k z,openRegion_subset _ hz⟩ hz
  exact scaled_equation hk hz' hA hP (phaseConstant k b)

theorem cutoff_pos (k b c lam : ℂ) : 0 < cutoff k b c lam :=
  one_pos.trans_le (le_max_left _ _)

theorem infinity_exists {M m E S : ℝ} {ζ : ℂ} (hk : ζ ≠ 0) (hb : 0 ≤ (2*(M:ℂ)*ζ).im) :
    let b := 2*(M:ℂ)*ζ
    let c := kappa M m ζ
    let lam := angularValue M m E S ζ
    ∃ (f : Amplitude (cutoff ζ b c lam)) (F : ℂ → State),
      AmplitudeBound ζ b c lam f ∧ (∀ Y, HasDerivAt F (rhs (logQ M m E S ζ) Y (F Y)) Y) ∧
      EqOn F (endpointState 1 (outgoingField ζ b f) (outgoingMomentum ζ b f))
        (strip 1 ζ (cutoff ζ b c lam)) := by
  dsimp only
  obtain ⟨f,hf,hout⟩ := outgoing_data (c := kappa M m ζ) (lam := angularValue M m E S ζ) hk (by linarith [hb])
  have hY (Y : ℂ) (hY : Y ∈ strip 1 ζ (cutoff ζ (2*(M:ℂ)*ζ) (kappa M m ζ)
      (angularValue M m E S ζ))) :=
    hout (endpointPosition 1 Y) (strip_maps hk (cutoff_pos _ _ _ _) hY)
  have hd := fun Y h => infinity_state M m E S ζ Y (hY Y h).1 (hY Y h).2
  obtain ⟨F,hF,he⟩ := extend_on_strip (s := 1) (by norm_num) (logQ_hol M m E S ζ) hd
  exact ⟨f,F,hf,hF,he⟩

theorem horizon_exists {M m E S : ℝ} {ζ : ℂ} (hk : kappa M m ζ ≠ 0) (hb : 0 ≤ (2*(M:ℂ)*ζ).im) :
    let b := 2*(M:ℂ)*ζ
    let k := kappa M m ζ
    let lam := angularValue M m E S ζ
    ∃ (f : Amplitude (cutoff k b ζ lam)) (F : ℂ → State),
      AmplitudeBound k b ζ lam f ∧ (∀ Y, HasDerivAt F (rhs (logQ M m E S ζ) Y (F Y)) Y) ∧
      EqOn F (endpointState (-1) (outgoingField k b f) (outgoingMomentum k b f))
        (strip (-1) k (cutoff k b ζ lam)) := by
  dsimp only
  obtain ⟨f,hf,hout⟩ := outgoing_data (c := ζ) (lam := angularValue M m E S ζ) hk (by linarith [hb])
  have hY (Y : ℂ) (hY : Y ∈ strip (-1) (kappa M m ζ) (cutoff (kappa M m ζ) (2*(M:ℂ)*ζ) ζ
      (angularValue M m E S ζ))) :=
    hout (endpointPosition (-1) Y) (by
      simpa only [ofReal_neg,ofReal_one] using strip_maps hk (cutoff_pos _ _ _ _) hY)
  have hd := fun Y h => horizon_state M m E S ζ Y (hY Y h).1 (hY Y h).2
  obtain ⟨F,hF,he⟩ := extend_on_strip (s := -1) (by norm_num) (logQ_hol M m E S ζ) hd
  exact ⟨f,F,hf,hF,he⟩

end
end ExtremalKerr.Radial.Entire
