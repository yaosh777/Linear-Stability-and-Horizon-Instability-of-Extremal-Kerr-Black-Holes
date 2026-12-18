import ExtremalKerr.ProfileTransform
import ExtremalKerr.EndControl

/-!
# Angular gradients of the direct transform

A vanishing field beyond the propagation front has vanishing angular
derivatives there. We first work on the open polar strip and then use
continuity for the two traces of the regularized azimuthal derivative.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Set Real Filter MeasureTheory Topology

variable {M R₀ v γ s r θ : ℝ} {f : Family} {U : ℝ → Profile}

def Front (M R₀ v : ℝ) (f : Family) : Prop :=
  ∀ t, 0 ≤ t → ∀ r, M < r → R₀ + v*t < r →
    ∀ θ ∈ Ioo 0 π, ∀ a, f t (r,θ,a) = 0

theorem Front.axes (h : Front M R₀ v f) {t : ℝ} (ht : 0 ≤ t)
    (hr : M < r) (hf : R₀ + v*t < r) (hθ : θ ∈ Icc 0 π) (a : ℝ) : f t (r,θ,a) = 0 := by
  have he : EqOn (fun y => f t (r,y,a)) (fun _ => 0) (Ioo 0 π) :=
    fun y hy => h t ht r hr hf y hy a
  exact he.closure (by fun_prop) continuous_const (by rwa [closure_Ioo pi_pos.ne] : θ ∈ _)

theorem Envelope.decays (h : Envelope γ f) (hf : Front M R₀ v f)
    (hs : γ < s) (hd : γ+v+1 ≤ s) : Profile.Decays M (h.transform hs) := by
  obtain ⟨B,hB,hb⟩ := h.growth
  refine ⟨B*exp R₀,by positivity,?_⟩
  intro r hr θ hθ a
  rw [← Real.norm_eq_abs]
  change ‖∫ t, integrand s f (r,θ,a) t‖ ≤ _
  refine (norm_integral_le_of_norm_le (radialWeight_int (B*exp R₀) r) ?_).trans_eq
    (radialWeight_total _ _)
  refine ae_of_all _ (fun t => ?_)
  unfold radialWeight integrand
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht)]
    by_cases hx : R₀+v*t < r
    · rw [hf.axes ht.le hr hx hθ a, mul_zero, norm_zero]
      positivity
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (hb t ht _) (exp_pos _).le).trans
    rw [mul_left_comm]
    simp only [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hB
  · rw [indicator_of_notMem (by exact ht : t ∉ Ioi 0), h.past t (not_lt.mp ht), mul_zero,
      norm_zero, mul_zero]

theorem Evolution.front (h : Evolution M γ U) (hf : Front M R₀ v (fun t => (U t).u)) :
    Front M R₀ v (fun t => (U t).q) ∧ Front M R₀ v (fun t => (U t).b) := by
  constructor
  · intro t ht r hr hx θ hθ a
    have he : (fun y => (U t).u (r,y,a)) =ᶠ[𝓝 θ] (fun _ => (0:ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy using hf t ht r hr hx y hy a
    exact (h.jet t r hr θ hθ a).uθ.unique ((hasDerivAt_const θ (0:ℝ)).congr_of_eventuallyEq he)
  · intro t ht r hr hx θ hθ a
    have hj := h.jet t r hr θ hθ a
    have he : (fun y => (U t).u (r,θ,y)) =ᶠ[𝓝 a] (fun _ => (0:ℝ)) :=
      Eventually.of_forall (hf t ht r hr hx θ hθ)
    have hz := hj.ua.unique ((hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq he)
    exact hj.bval.trans (by rw [hz, zero_div])

def PeriodicValues (M : ℝ) (f : Family) : Prop :=
  ∀ t r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, f t (r,θ,a+2*π) = f t (r,θ,a)

theorem Evolution.periodic (h : Evolution M γ U) (hp : PeriodicValues M (fun t => (U t).u)) :
    PeriodicValues M (fun t => (U t).v) ∧ PeriodicValues M (fun t => (U t).b) := by
  constructor
  · intro t r hr θ hθ a
    have he : (fun x => (U t).u (x,θ,a+2*π)) =ᶠ[𝓝 r] (fun x => (U t).u (x,θ,a)) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx using hp t x hx θ hθ a
    exact (h.jet t r hr θ hθ (a+2*π)).ur.unique
      ((h.jet t r hr θ hθ a).ur.congr_of_eventuallyEq he)
  · intro t r hr θ hθ a
    have hj := h.jet t r hr θ hθ (a+2*π)
    have hk := h.jet t r hr θ hθ a
    have he : (fun x => (U t).u (r,θ,x+2*π)) =ᶠ[𝓝 a] (fun x => (U t).u (r,θ,x)) :=
      Eventually.of_forall (hp t r hr θ hθ)
    have hd : HasDerivAt (fun x => (U t).u (r,θ,x+2*π)) ((U t).p (r,θ,a+2*π)) a := by
      have hd' := hj.ua.comp a ((hasDerivAt_id' a).add_const (2*π))
      rw [mul_one] at hd'
      exact hd'
    exact hj.bval.trans (by rw [hd.unique (hk.ua.congr_of_eventuallyEq he), ← hk.bval])

theorem Evolution.regular (h : Evolution M γ U) (hf : Front M R₀ v (fun t => (U t).u))
    (hp : PeriodicValues M (fun t => (U t).u)) (hs : γ < s) (hd : γ+v+1 ≤ s) :
    (h.transform hs).Regular M := by
  obtain ⟨hq,hb⟩ := h.front hf
  obtain ⟨hv,ha⟩ := h.periodic hp
  refine ⟨fun _ hr _ ht a => h.transformed_jet hs hr ht a, ?_,
    h.q.decays hq hs hd, h.b.decays hb hs hd⟩
  intro r hr θ ht a
  exact ⟨h.u.equal hs _ _ (fun t => hp t r hr θ ht a),
    h.v.equal hs _ _ (fun t => hv t r hr θ ht a),
    h.b.equal hs _ _ (fun t => ha t r hr θ ht a)⟩

end
end ExtremalKerr.Chart.Energy

