import ExtremalKerr.FrameDerivative

/-! # Iterated rotations and their coordinate derivatives -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

abbrev Word := List Dir
abbrev Fields := Word → Scalar
def val (U : Fields) (l : Word) : Fn := (U l).u
def applied (i : Dir) (u : Scalar) (x : Event) :=
  action i x.2.2.1 x.2.2.2 (u.w x) (u.v x) (u.q x) (u.p x)

/-- The tower records regularity of iterated derivatives. The mixed
angular partial is the one missing entry of the ordinary energy jet. -/
structure Tower (M : ℝ) (U : Fields) : Prop where
  jet : ∀ l t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, (U l).Jet t r θ a
  angular : ∀ l x, x ∈ exterior M → ∃ m,
    HasDerivAt (fun y => (U l).q (x.1,x.2.1,x.2.2.1,y)) m x.2.2.2 ∧
    HasDerivAt (fun y => (U l).p (x.1,x.2.1,y,x.2.2.2)) m x.2.2.1
  derivative : ∀ i l, EqOn (val U (i::l)) (applied i (U l)) (exterior M)

variable {M : ℝ} {U : Fields} {x : Event}

theorem Tower.local_jet (h : Tower M U) (l : Word) (hx : x ∈ exterior M) :
    (U l).Jet x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  h.jet l _ (show 0 < x.1 from hx.1).le _ hx.2.1 _ hx.2.2.1 _

theorem Tower.along (h : Tower M U) (i : Dir) (l : Word) :
    Along M i (val U l) (val U (i::l)) := by
  intro x hx
  have hj := h.local_jet l hx
  exact ⟨(U l).w x,(U l).v x,(U l).q x,(U l).p x,
    ⟨hj.ut,hj.ur,hj.uθ,hj.ua⟩,h.derivative i l hx⟩

theorem sinA (x : Event) : Partial (fun y => sin y.2.2.2) x 0 0 0 (cos x.2.2.2) :=
  ⟨hasDerivAt_const _ (sin x.2.2.2),hasDerivAt_const _ (sin x.2.2.2),hasDerivAt_const _ (sin x.2.2.2),hasDerivAt_sin _⟩

theorem cosA (x : Event) : Partial (fun y => cos y.2.2.2) x 0 0 0 (-sin x.2.2.2) :=
  ⟨hasDerivAt_const _ (cos x.2.2.2),hasDerivAt_const _ (cos x.2.2.2),hasDerivAt_const _ (cos x.2.2.2),hasDerivAt_cos _⟩

theorem sinD (x : Event) : Partial (fun y => sin y.2.2.1) x 0 0 (cos x.2.2.1) 0 :=
  ⟨hasDerivAt_const _ (sin x.2.2.1),hasDerivAt_const _ (sin x.2.2.1),hasDerivAt_sin _,hasDerivAt_const _ (sin x.2.2.1)⟩

theorem cosD (x : Event) : Partial (fun y => cos y.2.2.1) x 0 0 (-sin x.2.2.1) 0 :=
  ⟨hasDerivAt_const _ (cos x.2.2.1),hasDerivAt_const _ (cos x.2.2.1),hasDerivAt_cos _,hasDerivAt_const _ (cos x.2.2.1)⟩

theorem cotD (hx : x ∈ exterior M) : Partial (fun y => cos y.2.2.1/sin y.2.2.1) x
    0 0 (-1/(sin x.2.2.1)^2) 0 := by
  have hs := sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2
  refine ⟨hasDerivAt_const _ (cos x.2.2.1/sin x.2.2.1),hasDerivAt_const _ (cos x.2.2.1/sin x.2.2.1),?_,hasDerivAt_const _ (cos x.2.2.1/sin x.2.2.1)⟩
  convert (hasDerivAt_cos _).div (hasDerivAt_sin _) hs.ne' using 1
  congr 1
  linarith only [sin_sq_add_cos_sq x.2.2.1]

def polarTerm (j : Dir) (θ a p : ℝ) :=
  match j with
  | .X => -sin a*(-1/(sin θ)^2)*p
  | .Y => cos a*(-1/(sin θ)^2)*p
  | _ => 0

def axialTerm (j : Dir) (θ a q p : ℝ) :=
  match j with
  | .X => -sin a*q - cos a*(cos θ/sin θ)*p
  | .Y => cos a*q - sin a*(cos θ/sin θ)*p
  | _ => 0

def second (i j : Dir) (u : Scalar) (x : Event) (m : ℝ) :=
  let θ := x.2.2.1
  let a := x.2.2.2
  action i θ a
    (action j θ a (u.tt x) (u.tr x) (u.tq x) (u.tp x))
    (action j θ a (u.tr x) (u.rr x) (u.rq x) (u.rp x))
    (action j θ a (u.tq x) (u.rq x) (u.dd x) m + polarTerm j θ a (u.p x))
    (action j θ a (u.tp x) (u.rp x) m (u.pp x) + axialTerm j θ a (u.q x) (u.p x))

theorem Tower.second_derivatives (h : Tower M U) (l : Word) (hx : x ∈ exterior M) :
    ∃ m, ∀ i j : Dir, val U (i::j::l) x = second i j (U l) x m := by
  have hj := h.local_jet l hx
  obtain ⟨m,hm,hm'⟩ := h.angular l x hx
  let u := U l
  have hw : Partial u.w x (u.tt x) (u.tr x) (u.tq x) (u.tp x) :=
    ⟨hj.wt,hj.wr,hj.wθ,hj.wa⟩
  have hv : Partial u.v x (u.tr x) (u.rr x) (u.rq x) (u.rp x) :=
    ⟨hj.vt,hj.vr,hj.vθ,hj.va⟩
  have hq : Partial u.q x (u.tq x) (u.rq x) (u.dd x) m :=
    ⟨hj.qt,hj.qr,hj.qθ,hm⟩
  have hp : Partial u.p x (u.tp x) (u.rp x) m (u.pp x) :=
    ⟨hj.pt,hj.pr,hm',hj.pa⟩
  refine ⟨m,fun i j => ?_⟩
  let θ := x.2.2.1
  let a := x.2.2.2
  have hd : Partial (applied j u) x
      (action j θ a (u.tt x) (u.tr x) (u.tq x) (u.tp x))
      (action j θ a (u.tr x) (u.rr x) (u.rq x) (u.rp x))
      (action j θ a (u.tq x) (u.rq x) (u.dd x) m + polarTerm j θ a (u.p x))
      (action j θ a (u.tp x) (u.rp x) m (u.pp x) + axialTerm j θ a (u.q x) (u.p x)) := by
    cases j
    · simp only [action,polarTerm,axialTerm,add_zero]
      exact hw
    · simp only [action,polarTerm,axialTerm,add_zero]
      exact hv
    · convert ((cosA x).mul hq).sub (((sinA x).mul (cotD hx)).mul hp) using 1 <;>
        (first | rfl | (simp only [action,polarTerm,axialTerm,θ,a]; ring))
    · convert ((sinA x).mul hq).add (((cosA x).mul (cotD hx)).mul hp) using 1 <;>
        (first | rfl | (simp only [action,polarTerm,axialTerm,θ,a]; ring))
    · simp only [action,polarTerm,axialTerm,add_zero]
      exact hp
  obtain ⟨w,v,q,p,hv',he⟩ := h.along i (j::l) x hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (hd.congr hx (h.derivative j l)).unique hv'
  exact he

end
end ExtremalKerr.Chart.Energy.Frame
