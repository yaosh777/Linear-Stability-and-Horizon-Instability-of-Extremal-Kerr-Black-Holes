import ExtremalKerr.FiniteSpeed

/-! # Uniqueness on the full future exterior for real classical solutions -/

namespace ExtremalKerr.Chart.Energy.Scalar
noncomputable section
open Real Set Topology Filter

def diff (U V : Scalar) : Scalar where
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
  w := U.w - V.w
  tt := U.tt - V.tt
  tr := U.tr - V.tr
  tq := U.tq - V.tq
  tp := U.tp - V.tp
  tb := U.tb - V.tb

variable {U V : Scalar} {M t r θ a : ℝ}

theorem Jet.diff (h : U.Jet t r θ a) (k : V.Jet t r θ a) :
    (U.diff V).Jet t r θ a := by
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
    h.ba.sub k.ba,
    h.ut.sub k.ut,
    h.wt.sub k.wt,
    h.vt.sub k.vt,
    h.qt.sub k.qt,
    h.pt.sub k.pt,
    h.bt.sub k.bt,
    h.wr.sub k.wr,
    h.wθ.sub k.wθ,
    h.wa.sub k.wa, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Scalar.diff, ContinuousMap.sub_apply, h.bval, k.bval, h.brval, k.brval,
    h.bpval, k.bpval, h.tbval, k.tbval, sub_div]

def Periodic (M : ℝ) (U : Scalar) : Prop :=
  ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.u (t,r,θ,a+2*π) = U.u (t,r,θ,a)

theorem solution_of_periodic
    (h : ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.Jet t r θ a)
    (hL : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.L M (t,r,θ,a) = 0)
    (hp : Periodic M U) : Solution M U := by
  refine ⟨h, hL, ?_⟩
  intro t ht r hr θ hθ a
  have hj := h t ht.le r hr θ hθ (a+2*π)
  have hk := h t ht.le r hr θ hθ a
  have hw : (fun x => U.u (x,r,θ,a+2*π)) =ᶠ[𝓝 t] (fun x => U.u (x,r,θ,a)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx using hp x hx r hr θ hθ a
  have hv : (fun x => U.u (t,x,θ,a+2*π)) =ᶠ[𝓝 r] (fun x => U.u (t,x,θ,a)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using hp t ht x hx θ hθ a
  have ha : (fun x => U.u (t,r,θ,x+2*π)) =ᶠ[𝓝 a] (fun x => U.u (t,r,θ,x)) :=
    Eventually.of_forall (hp t ht r hr θ hθ)
  have hd : HasDerivAt (fun x => U.u (t,r,θ,x+2*π)) (U.p (t,r,θ,a+2*π)) a := by
    have he := hj.ua.comp a ((hasDerivAt_id' a).add_const (2*π))
    rw [mul_one] at he
    exact he
  simp only [H, hj.ut.unique (hk.ut.congr_of_eventuallyEq hw),
    hj.ur.unique (hk.ur.congr_of_eventuallyEq hv), hj.bval, hk.bval,
    hd.unique (hk.ua.congr_of_eventuallyEq ha)]

theorem Solution.diff (h : Solution M U) (k : Solution M V) (hp : Periodic M U)
    (hq : Periodic M V) : Solution M (U.diff V) := by
  apply solution_of_periodic (fun t ht r hr θ hθ a =>
    (h.smooth t ht r hr θ hθ a).diff (k.smooth t ht r hr θ hθ a))
  · intro t ht r hr θ hθ a
    have hu := h.equation t ht r hr θ hθ a
    have hv := k.equation t ht r hr θ hθ a
    simp only [L, Scalar.diff, ContinuousMap.sub_apply, div_eq_mul_inv] at hu hv ⊢
    linarith only [hu,hv]
  · intro t ht r hr θ hθ a
    simp only [Scalar.diff, ContinuousMap.sub_apply, hp t ht r hr θ hθ a, hq t ht r hr θ hθ a]

theorem Solution.unique (h : Solution M U) (k : Solution M V) (hp : Periodic M U)
    (hq : Periodic M V) (hM : 0 < M)
    (h₀ : ∀ y, M < y → ∀ z ∈ Ioo 0 π, ∀ x,
      U.u (0,y,z,x) = V.u (0,y,z,x) ∧ U.w (0,y,z,x) = V.w (0,y,z,x))
    (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Icc 0 π) (a : ℝ) :
    U.u (t,r,θ,a) = V.u (t,r,θ,a) := by
  have hz : ZeroData M M (U.diff V) := by
    intro y hy _ z hz x
    exact ⟨sub_eq_zero.mpr (h₀ y hy z hz x).1,sub_eq_zero.mpr (h₀ y hy z hz x).2⟩
  exact sub_eq_zero.mp ((h.diff k hp hq).zero hM hz ht hr hθ a)

end
end ExtremalKerr.Chart.Energy.Scalar

