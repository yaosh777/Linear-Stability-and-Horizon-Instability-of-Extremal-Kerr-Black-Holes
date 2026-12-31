import ExtremalKerr.StationaryCurrent

/-!
# Differentiating the spatial current

The functions are defined on a closed polar strip by continuous
extension. Differentiability is needed only in the interior.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Set Real Topology Filter

abbrev Point := ℝ × ℝ × ℝ

structure Profile where
  u : C(Point, ℝ)
  v : C(Point, ℝ)
  q : C(Point, ℝ)
  p : C(Point, ℝ)
  rr : C(Point, ℝ)
  rq : C(Point, ℝ)
  rp : C(Point, ℝ)
  dd : C(Point, ℝ)
  pp : C(Point, ℝ)
  b : C(Point, ℝ)
  br : C(Point, ℝ)
  bp : C(Point, ℝ)

namespace Profile

variable (U : Profile) (M s : ℝ)

def F (x : Point) :=
  radial M s x.1 x.2.1 (U.u x) (U.v x) (U.q x) (U.b x)
def G (x : Point) := polar s x.2.1 (U.u x) (U.v x) (U.q x)
def H (x : Point) := axial M s x.2.1 (U.u x) (U.v x) (U.b x)

def dF (x : Point) :=
  radialD M s x.1 x.2.1 (U.u x) (U.v x) (U.q x) (U.b x) (U.rr x) (U.rq x) (U.br x)
def dG (x : Point) :=
  polarD s x.2.1 (U.u x) (U.v x) (U.q x) (U.rq x) (U.dd x)
def dH (x : Point) :=
  axialD M s x.2.1 (U.u x) (U.v x) (U.p x) (U.b x) (U.rp x) (U.bp x)
def L (x : Point) :=
  op M s x.1 x.2.1 (U.u x) (U.v x) (U.q x) (U.rr x) (U.rp x) (U.dd x) (U.pp x)

@[fun_prop] theorem continuous_F : Continuous (U.F M s) := by
  unfold F radial weight potential timeCoeff rho2 delta
  fun_prop

@[fun_prop] theorem continuous_G : Continuous (U.G s) := by
  unfold G polar
  fun_prop

@[fun_prop] theorem continuous_H : Continuous (U.H M s) := by
  unfold H axial
  fun_prop

@[fun_prop] theorem continuous_dF : Continuous (U.dF M s) := by
  unfold dF radialD weight potential timeCoeff rho2 delta
  fun_prop

@[fun_prop] theorem continuous_dG : Continuous (U.dG s) := by
  unfold dG polarD
  fun_prop

@[fun_prop] theorem continuous_dH : Continuous (U.dH M s) := by
  unfold dH axialD
  fun_prop

structure Jet (r θ a : ℝ) : Prop where
  ur : HasDerivAt (fun y => U.u (y,θ,a)) (U.v (r,θ,a)) r
  uθ : HasDerivAt (fun y => U.u (r,y,a)) (U.q (r,θ,a)) θ
  ua : HasDerivAt (fun y => U.u (r,θ,y)) (U.p (r,θ,a)) a
  vr : HasDerivAt (fun y => U.v (y,θ,a)) (U.rr (r,θ,a)) r
  vθ : HasDerivAt (fun y => U.v (r,y,a)) (U.rq (r,θ,a)) θ
  va : HasDerivAt (fun y => U.v (r,θ,y)) (U.rp (r,θ,a)) a
  qr : HasDerivAt (fun y => U.q (y,θ,a)) (U.rq (r,θ,a)) r
  qθ : HasDerivAt (fun y => U.q (r,y,a)) (U.dd (r,θ,a)) θ
  pr : HasDerivAt (fun y => U.p (y,θ,a)) (U.rp (r,θ,a)) r
  pa : HasDerivAt (fun y => U.p (r,θ,y)) (U.pp (r,θ,a)) a
  br : HasDerivAt (fun y => U.b (y,θ,a)) (U.br (r,θ,a)) r
  ba : HasDerivAt (fun y => U.b (r,θ,y)) (U.bp (r,θ,a)) a
  bval : U.b (r,θ,a) = U.p (r,θ,a) / sin θ
  brval : U.br (r,θ,a) = U.rp (r,θ,a) / sin θ
  bpval : U.bp (r,θ,a) = U.pp (r,θ,a) / sin θ

variable {U} {r θ a : ℝ}

theorem Jet.polar (h : U.Jet r θ a) :
    HasDerivAt (fun y => U.G s (r,y,a)) (U.dG s (r,θ,a)) θ := by
  have hw := (h.uθ.const_mul s).sub h.vθ
  convert ((Real.hasDerivAt_sin θ).mul hw).mul h.qθ using 1
  · rfl
  simp only [Pi.mul_apply, Pi.sub_apply]
  unfold dG polarD
  ring

theorem Jet.axial (h : U.Jet r θ a) :
    HasDerivAt (fun y => U.H M s (r,θ,y)) (U.dH M s (r,θ,a)) a := by
  have h₁ := (((h.ua.const_mul (2*M*s)).mul h.va).sub
    ((h.va.pow 2).const_mul M)).const_mul (sin θ)
  have h₂ := ((h.ua.const_mul s).sub h.va).mul h.ba
  convert h₁.add h₂ using 1
  · rfl
  simp only [Pi.sub_apply, Nat.cast_ofNat]
  unfold dH axialD
  ring

theorem Jet.radial (h : U.Jet r θ a) :
    HasDerivAt (fun y => U.F M s (y,θ,a)) (U.dF M s (r,θ,a)) r := by
  have hi := hasDerivAt_id' r
  have hδ := (hi.sub_const M).pow 2
  have hA := ((hi.pow 2).add_const (M^2 * cos θ ^ 2)).add (hi.const_mul (2*M))
  have hV := (hA.mul_const (s^2)).sub_const (2*M*s)
  have hw := ((hi.const_mul (2*M)).mul_const (s^2)).add (hV.div_const 2)
  have h₁ := ((hδ.const_mul s).mul h.ur).mul h.vr
  have h₂ := (hδ.div_const 2).mul (h.vr.pow 2)
  have h₃ := hw.mul (h.ur.pow 2)
  have h₄ := (((h₁.sub h₂).add h₃).add ((h.qr.pow 2).div_const 2)).add ((h.br.pow 2).div_const 2)
  convert h₄.const_mul (sin θ) using 1
  · rfl
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Nat.cast_ofNat]
  unfold dF radialD weight potential timeCoeff rho2 delta
  ring

end Profile
end
end ExtremalKerr.Chart.Energy

