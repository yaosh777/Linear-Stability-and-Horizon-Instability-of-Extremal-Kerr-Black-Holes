import ExtremalKerr.StaticClass
import ExtremalKerr.StaticUniqueness

/-!
# Uniqueness for the complex stationary source problem

An extension is of the values and their coordinate jets on the closed
exterior strip. No differential equation beyond the exterior is imposed.
The real linear projections are applied to the actual stationary
operator, and agreement on the polar chart extends to the two axes.
-/

namespace ExtremalKerr.Chart
noncomputable section
open Set Real Topology Filter Energy

attribute [local instance] positivePeriod

variable {M s r θ a : ℝ} {u v : Function4} {Z Y : ℝ → ℝ → RingField}
  {J : Fin 7 → Field} {U V : Profile} {p : ℂ →L[ℝ] ℝ}

structure Component (M : ℝ) (u : Function4) (p : ℂ →L[ℝ] ℝ) (U : Profile) : Prop where
  regular : U.Regular M
  values : ∀ r, M < r → ∀ θ ∈ Icc 0 π, ∀ a, U.u (r,θ,a) = p (u 0 r θ a)

def Extendible (M : ℝ) (u : Function4) : Prop :=
  (∃ U, Component M u Complex.reCLM U) ∧ (∃ V, Component M u Complex.imCLM V)

theorem Component.decays (h : Component M u p U) (hu : StationaryState M s J u Z) :
    Profile.Decays M U.u := by
  obtain ⟨B,hB,hb⟩ := hu.decay
  refine ⟨‖p‖*B, by positivity, ?_⟩
  intro r hr θ ht a
  rw [h.values r hr θ ht a, ← hu.represents r hr θ ht a, ← Real.norm_eq_abs, mul_assoc]
  exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((Z r θ).norm_coe_le_norm _).trans (hb r hr θ ht)) (norm_nonneg _))

private theorem project_deriv {f : ℝ → ℂ} {g : ℝ → ℝ} {d x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g d x)
    (he : g =ᶠ[𝓝 x] (fun y => p (f y))) : d = p (deriv f x) :=
  hg.unique ((p.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).congr_of_eventuallyEq he)

theorem Component.radial (h : Component M u p U) (hu : StationaryState M s J u Z)
    (hr : M < r) (ht : θ ∈ Ioo 0 π) (a : ℝ) :
    U.v (r,θ,a) = p (R u 0 r θ a) := by
  apply project_deriv (hu.jets r hr θ ht a).radial (h.regular.jet r hr θ ht a).ur
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact h.values y hy θ (Ioo_subset_Icc_self ht) a

theorem Component.polar (h : Component M u p U) (hu : StationaryState M s J u Z)
    (hr : M < r) (ht : θ ∈ Ioo 0 π) (a : ℝ) :
    U.q (r,θ,a) = p (D u 0 r θ a) := by
  apply project_deriv (hu.jets r hr θ ht a).polar (h.regular.jet r hr θ ht a).uθ
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  exact h.values r hr y (Ioo_subset_Icc_self hy) a

theorem Component.azimuth (h : Component M u p U) (hu : StationaryState M s J u Z)
    (hr : M < r) (ht : θ ∈ Ioo 0 π) (a : ℝ) :
    U.p (r,θ,a) = p (P u 0 r θ a) := by
  apply project_deriv (hu.jets r hr θ ht a).azimuth (h.regular.jet r hr θ ht a).ua
  exact Eventually.of_forall (h.values r hr θ (Ioo_subset_Icc_self ht))

theorem project_operator (M s r θ a : ℝ) (u : Function4) (p : ℂ →L[ℝ] ℝ) :
    p (stationary M s u r θ a) =
      op M s r θ (p (u 0 r θ a)) (p (R u 0 r θ a)) (p (D u 0 r θ a))
        (p (R (R u) 0 r θ a)) (p (R (P u) 0 r θ a)) (p (D (D u) 0 r θ a))
        (p (P (P u) 0 r θ a)) := by
  have e : stationary M s u r θ a =
      delta M r • R (R u) 0 r θ a + (2*(r-M)+4*M*r*s) • R u 0 r θ a +
      (2*M) • R (P u) 0 r θ a + D (D u) 0 r θ a +
      (cos θ / sin θ) • D u 0 r θ a + (sin θ ^ 2)⁻¹ • P (P u) 0 r θ a -
      potential M s r θ • u 0 r θ a := by
    simp only [stationary, potential, Complex.real_smul]
    push_cast
    ring
  rw [e]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, op]
  ring

theorem Component.equation (h : Component M u p U) (hu : StationaryState M s J u Z)
    (hr : M < r) (ht : θ ∈ Ioo 0 π) (a : ℝ) :
    U.L M s (r,θ,a) = p (rhs s J r θ a) := by
  have hj := h.regular.jet r hr θ ht a
  have hd := hu.jets r hr θ ht a
  have rr : U.rr (r,θ,a) = p (R (R u) 0 r θ a) := by
    apply project_deriv hd.rr hj.vr
    filter_upwards [Ioi_mem_nhds hr] with y hy using h.radial hu hy ht a
  have rp : U.rp (r,θ,a) = p (R (P u) 0 r θ a) := by
    apply project_deriv hd.rp hj.pr
    filter_upwards [Ioi_mem_nhds hr] with y hy using h.azimuth hu hy ht a
  have dd : U.dd (r,θ,a) = p (D (D u) 0 r θ a) := by
    apply project_deriv hd.dd hj.qθ
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using h.polar hu hr hy a
  have pp : U.pp (r,θ,a) = p (P (P u) 0 r θ a) := by
    apply project_deriv hd.pp hj.pa
    exact Eventually.of_forall (h.azimuth hu hr ht)
  rw [← hu.equation r hr θ ht a, project_operator, Profile.L, rr, rp, dd, pp,
    h.values r hr θ (Ioo_subset_Icc_self ht), h.radial hu hr ht, h.polar hu hr ht]

theorem Component.unique (h : Component M u p U) (k : Component M v p V)
    (hu : StationaryState M s J u Z) (hv : StationaryState M s J v Y)
    (hM : 0 < M) (hs : 1 ≤ M*s) (hr : M < r) (ht : θ ∈ Ioo 0 π) (a : ℝ) :
    p (u 0 r θ a) = p (v 0 r θ a) := by
  rw [← h.values r hr θ (Ioo_subset_Icc_self ht) a, ← k.values r hr θ (Ioo_subset_Icc_self ht) a]
  exact h.regular.unique k.regular (h.decays hu) (k.decays hv) hM hs
    (fun _ hy _ hz t => (h.equation hu hy hz t).trans (k.equation hv hy hz t).symm) r hr θ ht a

theorem StationaryState.unique (hu : StationaryState M s J u Z)
    (hv : StationaryState M s J v Y) (eu : Extendible M u) (ev : Extendible M v)
    (hM : 0 < M) (hs : 1 ≤ M*s) (hr : M < r) (ht : θ ∈ Icc 0 π) :
    Z r θ = Y r θ := by
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := eu
  obtain ⟨⟨_,k₁⟩,⟨_,k₂⟩⟩ := ev
  have he : EqOn (Z r) (Y r) (Ioo 0 π) := by
    intro t ht'
    ext1 x
    induction x using QuotientAddGroup.induction_on with
    | _ a =>
      change Z r t (a : Azimuth) = Y r t (a : Azimuth)
      rw [hu.represents r hr t (Ioo_subset_Icc_self ht') a,
        hv.represents r hr t (Ioo_subset_Icc_self ht') a]
      exact Complex.ext (h₁.unique k₁ hu hv hM hs hr ht' a)
        (h₂.unique k₂ hu hv hM hs hr ht' a)
  exact he.of_subset_closure (hu.axes r hr) (hv.axes r hr) Ioo_subset_Icc_self
    (by rw [closure_Ioo pi_pos.ne]) ht

end
end ExtremalKerr.Chart

