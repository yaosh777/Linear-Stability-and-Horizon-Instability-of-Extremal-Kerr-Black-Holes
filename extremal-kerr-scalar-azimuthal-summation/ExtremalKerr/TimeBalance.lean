import ExtremalKerr.TimeCurrent

/-!
# The differential energy identity for a real scalar field

The coordinate jets include the mixed derivatives used by the current.
All identities are proved on the open chart. The integrated quantities
extend continuously through the poles and down to the future horizon.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Real Set

abbrev Event := ℝ × Point

structure Scalar where
  u : C(Event, ℝ)
  v : C(Event, ℝ)
  q : C(Event, ℝ)
  p : C(Event, ℝ)
  rr : C(Event, ℝ)
  rq : C(Event, ℝ)
  rp : C(Event, ℝ)
  dd : C(Event, ℝ)
  pp : C(Event, ℝ)
  b : C(Event, ℝ)
  br : C(Event, ℝ)
  bp : C(Event, ℝ)
  w : C(Event, ℝ)
  tt : C(Event, ℝ)
  tr : C(Event, ℝ)
  tq : C(Event, ℝ)
  tp : C(Event, ℝ)
  tb : C(Event, ℝ)

namespace Scalar

variable (U : Scalar) (M : ℝ)

structure Jet (t r θ a : ℝ) : Prop where
  ur : HasDerivAt (fun y => U.u (t,y,θ,a)) (U.v (t,r,θ,a)) r
  uθ : HasDerivAt (fun y => U.u (t,r,y,a)) (U.q (t,r,θ,a)) θ
  ua : HasDerivAt (fun y => U.u (t,r,θ,y)) (U.p (t,r,θ,a)) a
  vr : HasDerivAt (fun y => U.v (t,y,θ,a)) (U.rr (t,r,θ,a)) r
  vθ : HasDerivAt (fun y => U.v (t,r,y,a)) (U.rq (t,r,θ,a)) θ
  va : HasDerivAt (fun y => U.v (t,r,θ,y)) (U.rp (t,r,θ,a)) a
  qr : HasDerivAt (fun y => U.q (t,y,θ,a)) (U.rq (t,r,θ,a)) r
  qθ : HasDerivAt (fun y => U.q (t,r,y,a)) (U.dd (t,r,θ,a)) θ
  pr : HasDerivAt (fun y => U.p (t,y,θ,a)) (U.rp (t,r,θ,a)) r
  pa : HasDerivAt (fun y => U.p (t,r,θ,y)) (U.pp (t,r,θ,a)) a
  br : HasDerivAt (fun y => U.b (t,y,θ,a)) (U.br (t,r,θ,a)) r
  ba : HasDerivAt (fun y => U.b (t,r,θ,y)) (U.bp (t,r,θ,a)) a
  ut : HasDerivAt (fun y => U.u (y,r,θ,a)) (U.w (t,r,θ,a)) t
  wt : HasDerivAt (fun y => U.w (y,r,θ,a)) (U.tt (t,r,θ,a)) t
  vt : HasDerivAt (fun y => U.v (y,r,θ,a)) (U.tr (t,r,θ,a)) t
  qt : HasDerivAt (fun y => U.q (y,r,θ,a)) (U.tq (t,r,θ,a)) t
  pt : HasDerivAt (fun y => U.p (y,r,θ,a)) (U.tp (t,r,θ,a)) t
  bt : HasDerivAt (fun y => U.b (y,r,θ,a)) (U.tb (t,r,θ,a)) t
  wr : HasDerivAt (fun y => U.w (t,y,θ,a)) (U.tr (t,r,θ,a)) r
  wθ : HasDerivAt (fun y => U.w (t,r,y,a)) (U.tq (t,r,θ,a)) θ
  wa : HasDerivAt (fun y => U.w (t,r,θ,y)) (U.tp (t,r,θ,a)) a
  bval : U.b (t,r,θ,a) = U.p (t,r,θ,a) / sin θ
  brval : U.br (t,r,θ,a) = U.rp (t,r,θ,a) / sin θ
  bpval : U.bp (t,r,θ,a) = U.pp (t,r,θ,a) / sin θ
  tbval : U.tb (t,r,θ,a) = U.tp (t,r,θ,a) / sin θ

def L (x : Event) :=
  -timeCoeff M x.2.1 x.2.2.1 * U.tt x + 4*M*x.2.1*U.tr x + 2*M*U.w x +
    delta M x.2.1*U.rr x + 2*(x.2.1-M)*U.v x + 2*M*U.rp x + U.dd x +
    (cos x.2.2.1 / sin x.2.2.1)*U.q x + U.pp x / (sin x.2.2.1)^2

def E (x : Event) :=
  sin x.2.2.1 * energy M x.2.1 x.2.2.1 (U.w x) (U.v x) (U.q x) (U.p x) (U.b x)

def F (x : Event) :=
  sin x.2.2.1 * flow M x.2.1 x.2.2.1 (U.w x) (U.v x) (U.q x) (U.p x) (U.b x)

def G (x : Event) := 2*sin x.2.2.1*(2*U.w x-U.v x)*U.q x
def H (x : Event) :=
  2*M*sin x.2.2.1*U.v x*(2*U.w x-U.v x) + 2*(2*U.w x-U.v x)*U.b x

def dE (x : Event) :=
  sin x.2.2.1 * (2*timeCoeff M x.2.1 x.2.2.1 *
    (2*U.w x*U.tt x-U.tr x*U.w x-U.v x*U.tt x) +
    4*(x.2.1^2+M^2)*U.v x*U.tr x + 4*M*(U.tp x*U.v x+U.p x*U.tr x) +
    4*(U.q x*U.tq x+U.b x*U.tb x))

def dF (x : Event) :=
  sin x.2.2.1 * ((6*M-2*x.2.1)*U.w x^2 +
    (8*M*x.2.1-timeCoeff M x.2.1 x.2.2.1)*2*U.w x*U.tr x +
    2*(x.2.1-M)*(4*U.w x*U.v x-U.v x^2) +
    delta M x.2.1*(4*(U.tr x*U.v x+U.w x*U.rr x)-2*U.v x*U.rr x) +
    4*M*(U.rp x*U.w x+U.p x*U.tr x)+2*U.q x*U.rq x+2*U.b x*U.br x)

def dG (x : Event) :=
  2*cos x.2.2.1*(2*U.w x-U.v x)*U.q x +
    2*sin x.2.2.1*((2*U.tq x-U.rq x)*U.q x+(2*U.w x-U.v x)*U.dd x)

def dH (x : Event) :=
  2*M*sin x.2.2.1 * (U.rp x*(2*U.w x-U.v x)+U.v x*(2*U.tp x-U.rp x)) +
    2*(2*U.tp x-U.rp x)*U.b x+2*(2*U.w x-U.v x)*U.bp x

@[fun_prop] theorem continuous_E : Continuous (U.E M) := by
  unfold E energy timeCoeff rho2
  fun_prop

@[fun_prop] theorem continuous_F : Continuous (U.F M) := by
  unfold F flow timeCoeff rho2 delta
  fun_prop

@[fun_prop] theorem continuous_G : Continuous (U.G) := by
  unfold G
  fun_prop

@[fun_prop] theorem continuous_H : Continuous (U.H M) := by
  unfold H
  fun_prop

@[fun_prop] theorem continuous_dE : Continuous (U.dE M) := by
  unfold dE timeCoeff rho2
  fun_prop

@[fun_prop] theorem continuous_dF : Continuous (U.dF M) := by
  unfold dF timeCoeff rho2 delta
  fun_prop

@[fun_prop] theorem continuous_dG : Continuous (U.dG) := by
  unfold dG
  fun_prop

@[fun_prop] theorem continuous_dH : Continuous (U.dH M) := by
  unfold dH
  fun_prop

variable {U} {t r θ a : ℝ}

theorem Jet.time (h : U.Jet t r θ a) :
    HasDerivAt (fun y => U.E M (y,r,θ,a)) (U.dE M (t,r,θ,a)) t := by
  have h₁ := ((h.wt.pow 2).sub (h.vt.mul h.wt)).const_mul (2*timeCoeff M r θ)
  have h₂ := (h.vt.pow 2).const_mul (2*(r^2+M^2))
  have h₃ := (h.pt.const_mul (4*M)).mul h.vt
  have h₄ := ((h.qt.pow 2).add (h.bt.pow 2)).const_mul 2
  convert (((h₁.add h₂).add h₃).add h₄).const_mul (sin θ) using 1
  · rfl
  simp only [dE, Nat.cast_ofNat]
  ring

theorem Jet.radial (h : U.Jet t r θ a) :
    HasDerivAt (fun y => U.F M (t,y,θ,a)) (U.dF M (t,r,θ,a)) r := by
  have hi := hasDerivAt_id' r
  have hA := ((hi.pow 2).add_const (M^2*cos θ^2)).add (hi.const_mul (2*M))
  have hδ := (hi.sub_const M).pow 2
  have h₁ := ((hi.const_mul (8*M)).sub hA).mul (h.wr.pow 2)
  have h₂ := hδ.mul (((h.wr.const_mul 4).mul h.vr).sub (h.vr.pow 2))
  have h₃ := (h.pr.const_mul (4*M)).mul h.wr
  convert ((((h₁.add h₂).add h₃).add (h.qr.pow 2)).add (h.br.pow 2)).const_mul (sin θ) using 1
  · rfl
  simp only [dF, timeCoeff, rho2, delta, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply,
    Pi.add_apply, Nat.cast_ofNat]
  ring

theorem Jet.polar (h : U.Jet t r θ a) :
    HasDerivAt (fun y => U.G (t,r,y,a)) (U.dG (t,r,θ,a)) θ := by
  have h₁ := (h.wθ.const_mul 2).sub h.vθ
  convert (((Real.hasDerivAt_sin θ).const_mul 2).mul h₁).mul h.qθ using 1
  · rfl
  simp only [dG, Pi.mul_apply, Pi.sub_apply]
  ring

theorem Jet.axial (h : U.Jet t r θ a) :
    HasDerivAt (fun y => U.H M (t,r,θ,y)) (U.dH M (t,r,θ,a)) a := by
  have h₁ := (h.wa.const_mul 2).sub h.va
  convert ((h.va.const_mul (2*M*sin θ)).mul h₁).add ((h₁.const_mul 2).mul h.ba) using 1
  · rfl
  simp only [dH, Pi.sub_apply]
  ring

set_option maxHeartbeats 1400000 in
theorem Jet.identity (h : U.Jet t r θ a) (ht : θ ∈ Ioo 0 π) :
    U.dF M (t,r,θ,a) + U.dG (t,r,θ,a) + U.dH M (t,r,θ,a) +
      sin θ * bulk M r (U.w (t,r,θ,a)) (U.v (t,r,θ,a)) - U.dE M (t,r,θ,a) =
    2*sin θ*(2*U.w (t,r,θ,a)-U.v (t,r,θ,a))*U.L M (t,r,θ,a) := by
  have hn := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  simp only [dF, dG, dH, dE, L, h.bval, h.brval, h.bpval, h.tbval, bulk, delta]
  field_simp
  ring

end Scalar
end
end ExtremalKerr.Chart.Energy

