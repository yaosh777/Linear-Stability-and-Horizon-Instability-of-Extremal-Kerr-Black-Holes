import ExtremalKerr.FluxDerivatives
import ExtremalKerr.FluxIntegral
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Uniqueness at high positive Laplace parameter

We retain the horizon trace and impose no boundary value there.
At infinity the radial derivative term is absorbed by completing a
square. Only uniform upper bounds for the field and angular gradient
enter the resulting bound for the outer flux.
-/

namespace ExtremalKerr.Chart.Energy.Profile
noncomputable section
open Set Real Filter Topology

variable (U : Profile) (M s : ℝ)

def Decays (M : ℝ) (f : C(Point, ℝ)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ r, M < r → ∀ θ ∈ Icc 0 π, ∀ a,
    |f (r,θ,a)| ≤ B * exp (-r)

structure Regular : Prop where
  jet : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.Jet r θ a
  periodic : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
    U.u (r,θ,a+2*π) = U.u (r,θ,a) ∧ U.v (r,θ,a+2*π) = U.v (r,θ,a) ∧
      U.b (r,θ,a+2*π) = U.b (r,θ,a)
  polar_decay : Decays M U.q
  axial_decay : Decays M U.b

def divF := U.dF M s + U.dG s + U.dH M s

@[fun_prop] theorem divF_cont : Continuous (U.divF M s) :=
  ((U.continuous_dF M s).add (U.continuous_dG s)).add (U.continuous_dH M s)

variable {U M s} {V : Profile} {r θ a : ℝ}

theorem Regular.flux_derivative (h : U.Regular M) (hr : M < r) (s l : ℝ) :
    HasDerivAt (sphere l (U.F M s)) (sphere l (U.divF M s) r) r := by
  have hG := polar_zero (U.continuous_G s) (U.continuous_dG s)
    (fun θ ht a => (h.jet r hr θ ht a).polar s) (fun a => by simp [G, polar]) l
  have hH := axial_zero (U.continuous_H M s) (U.continuous_dH M s)
    (fun θ ht a => (h.jet r hr θ ht a).axial M s) l (by
      intro θ ht
      obtain ⟨hu,hv,hb⟩ := h.periodic r hr θ ht l
      simp only [H, hu, hv, hb])
  rw [divF, sphere_add ((U.continuous_dF M s).add (U.continuous_dG s))
    (U.continuous_dH M s), sphere_add (U.continuous_dF M s) (U.continuous_dG s),
    hG, hH, add_zero, add_zero]
  exact sphere_deriv (U.continuous_F M s) (U.continuous_dF M s) hr
    (fun y hy θ ht a => (h.jet y hy θ ht a).radial M s) l

theorem Jet.sign (h : U.Jet r θ a) (hM : 0 < M) (hs : 0 < s) (hr : M < r)
    (hθ : θ ∈ Ioo 0 π) (hop : U.L M s (r,θ,a) = 0) :
    0 ≤ U.divF M s (r,θ,a) ∧ (U.divF M s (r,θ,a) = 0 → U.u (r,θ,a) = 0) := by
  have ht := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hb : U.p (r,θ,a) = sin θ * U.b (r,θ,a) := by
    rw [h.bval, mul_div_cancel₀ _ ht.ne']
  have hh := divergence (M := M) (s := s) (r := r) (z := U.u (r,θ,a))
    (v := U.v (r,θ,a)) (q := U.q (r,θ,a)) (rr := U.rr (r,θ,a))
    (rq := U.rq (r,θ,a)) (dd := U.dd (r,θ,a)) ht.ne' h.bval h.brval h.bpval
  simp only [divF, Pi.add_apply, dF, dG, dH]
  unfold L at hop
  rw [hh, hop, mul_zero, zero_add]
  constructor
  · apply mul_nonneg ht.le
    refine le_trans ?_ (coercive hM hs hr.le hb)
    have hr' := hM.trans hr
    have : 0 < timeCoeff M r θ := add_pos (rho2_pos hr' M θ) (by positivity)
    positivity
  · intro hz
    exact density_rigid hM hs hr.le hb ((mul_eq_zero.mp hz).resolve_left ht.ne').le

def bound (s B C E r : ℝ) :=
  5*s^2*(B*(r*exp (-r)))^2 + (C*exp (-r))^2/2 + (E*exp (-r))^2/2

theorem bound_limit (s B C E : ℝ) : Tendsto (bound s B C E) atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => exp (-r)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hr : Tendsto (fun r : ℝ => r*exp (-r)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have ht := ((((hr.const_mul B).pow 2).const_mul (5*s^2)).add
    (((he.const_mul C).pow 2).div_const 2)).add (((he.const_mul E).pow 2).div_const 2)
  unfold bound
  simpa using ht

theorem Regular.outer (h : U.Regular M) (hu : Decays M U.u)
    (hM : 0 < M) (hs : 0 < s) (l : ℝ) :
    ∃ B : ℝ → ℝ, (∀ r, M < r → sphere l (U.F M s) r ≤ B r) ∧ Tendsto B atTop (𝓝 0) := by
  obtain ⟨B,_,hz⟩ := hu
  obtain ⟨C,_,hc⟩ := h.polar_decay
  obtain ⟨E,_,he⟩ := h.axial_decay
  refine ⟨fun r => π * (2*π*bound s B C E r), ?_, ?_⟩
  · intro r hr
    apply sphere_upper (U.continuous_F M s)
    intro θ ht a
    apply (radial_upper hM hs hr.le ht).trans
    have h₁ := sq_le_sq' (abs_le.mp (hz r hr θ ht a)).1 (abs_le.mp (hz r hr θ ht a)).2
    have h₂ := sq_le_sq' (abs_le.mp (hc r hr θ ht a)).1 (abs_le.mp (hc r hr θ ht a)).2
    have h₃ := sq_le_sq' (abs_le.mp (he r hr θ ht a)).1 (abs_le.mp (he r hr θ ht a)).2
    unfold bound
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 5*s^2*r^2),h₂,h₃]
  · simpa using ((bound_limit s B C E).const_mul (2*π)).const_mul π

theorem Regular.zero (h : U.Regular M) (hu : Decays M U.u)
    (hM : 0 < M) (hs : 1 ≤ M*s)
    (hop : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.L M s (r,θ,a) = 0) :
    ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.u (r,θ,a) = 0 := by
  have hs' : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hM.le
  have hd := U.divF_cont M s
  have hn (r) (hr : M < r) (θ) (ht : θ ∈ Ioo 0 π) (a) :
      0 ≤ U.divF M s (r,θ,a) :=
    ((h.jet r hr θ ht a).sign hM hs' hr ht (hop r hr θ ht a)).1
  intro r hr θ ht a
  apply ((h.jet r hr θ ht a).sign hM hs' hr ht (hop r hr θ ht a)).2
  refine sphere_rigid hd (hn r hr) ?_ θ ht a
  intro l
  obtain ⟨B,hB,htB⟩ := h.outer hu hM hs' l
  have hp := sphere_nonneg (U.continuous_F M s) (r := M)
    (fun _ hθ _ => horizon hM hs (Ioo_subset_Icc_self hθ)) l
  exact (zero_flux (sphere_cont (U.continuous_F M s) l)
    (fun _ hy => h.flux_derivative hy s l)
    (fun _ hy => sphere_nonneg hd (hn _ hy) l) hp hB htB r hr).le

def difference (U V : Profile) : Profile where
  u := U.u - V.u
  v := U.v - V.v
  q := U.q - V.q
  p := U.p - V.p
  rr := U.rr - V.rr
  rq := U.rq - V.rq
  rp := U.rp - V.rp
  dd := U.dd - V.dd
  pp := U.pp - V.pp
  b := U.b - V.b
  br := U.br - V.br
  bp := U.bp - V.bp

theorem Jet.difference (h : U.Jet r θ a) (k : V.Jet r θ a) :
    (U.difference V).Jet r θ a := by
  refine ⟨h.ur.sub k.ur,
    h.uθ.sub k.uθ,
    h.ua.sub k.ua,
    h.vr.sub k.vr,
    h.vθ.sub k.vθ,
    h.va.sub k.va,
    h.qr.sub k.qr,
    h.qθ.sub k.qθ,
    h.pr.sub k.pr,
    h.pa.sub k.pa,
    h.br.sub k.br,
    h.ba.sub k.ba, ?_, ?_, ?_⟩
  all_goals simp only [Profile.difference, ContinuousMap.sub_apply, h.bval, k.bval,
    h.brval, k.brval, h.bpval, k.bpval, sub_div]

theorem Decays.sub {f g : C(Point, ℝ)} (hf : Decays M f) (hg : Decays M g) :
    Decays M (f-g) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro r hr θ ht a
  rw [add_mul, ContinuousMap.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (ha r hr θ ht a) (hb r hr θ ht a))

theorem Regular.difference (h : U.Regular M) (k : V.Regular M) : (U.difference V).Regular M := by
  refine ⟨fun r hr θ ht a => (h.jet r hr θ ht a).difference (k.jet r hr θ ht a),
    ?_, h.polar_decay.sub k.polar_decay, h.axial_decay.sub k.axial_decay⟩
  intro r hr θ ht a
  obtain ⟨h₁,h₂,h₃⟩ := h.periodic r hr θ ht a
  obtain ⟨k₁,k₂,k₃⟩ := k.periodic r hr θ ht a
  simp [Profile.difference, h₁, h₂, h₃, k₁, k₂, k₃]

theorem Regular.unique (h : U.Regular M) (k : V.Regular M)
    (hu : Decays M U.u) (hv : Decays M V.u) (hM : 0 < M) (hs : 1 ≤ M*s)
    (hop : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.L M s (r,θ,a) = V.L M s (r,θ,a)) :
    ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.u (r,θ,a) = V.u (r,θ,a) := by
  have he : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, (U.difference V).L M s (r,θ,a) = 0 := by
    intro r hr θ ht a
    have hh := hop r hr θ ht a
    simp only [L, op, Profile.difference, ContinuousMap.sub_apply, div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  intro r hr θ ht a
  exact sub_eq_zero.mp ((h.difference k).zero (hu.sub hv) hM hs he r hr θ ht a)

end
end ExtremalKerr.Chart.Energy.Profile

