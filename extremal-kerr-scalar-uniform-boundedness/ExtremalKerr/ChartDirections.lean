import ExtremalKerr.RotationJet

/-! # Coordinate derivatives for the local Sobolev estimate -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

inductive AxisDir | radial | polar | axial
inductive Trig | sinA | cosA | sinD | cosD

def Trig.eval (b : Trig) (x : Event) : ℝ :=
  match b with
  | .sinA => sin x.2.2.2
  | .cosA => cos x.2.2.2
  | .sinD => sin x.2.2.1
  | .cosD => cos x.2.2.1

theorem Trig.bound (b : Trig) (x : Event) : |b.eval x| ≤ 1 := by
  cases b <;> first | exact abs_sin_le_one _ | exact abs_cos_le_one _

theorem Trig.cont (b : Trig) : Continuous b.eval := by
  cases b <;> unfold eval <;> simp only <;> fun_prop

def AxisDir.atPoint (d : AxisDir) (x : Event) :=
  match d with
  | .radial => x.2.1
  | .polar => x.2.2.1
  | .axial => x.2.2.2

def AxisDir.line (d : AxisDir) (x : Event) (s : ℝ) : Event :=
  match d with
  | .radial => (x.1,s,x.2.2)
  | .polar => (x.1,x.2.1,s,x.2.2.2)
  | .axial => (x.1,x.2.1,x.2.2.1,s)

@[simp] theorem AxisDir.line_self (d : AxisDir) (x : Event) :
    d.line x (d.atPoint x) = x := by cases d <;> rfl

def Diff (M : ℝ) (d : AxisDir) (f g : Fn) : Prop :=
  ∀ x ∈ exterior M, HasDerivAt (fun s => f (d.line x s)) (g x) (d.atPoint x)

variable {M : ℝ} {d : AxisDir} {f g u v : Fn}

theorem Diff.unique (h : Diff M d f g) (k : Diff M d f v) :
    EqOn g v (exterior M) := fun x hx => (h x hx).unique (k x hx)

theorem Diff.congr (h : Diff M d f g) (e : EqOn u f (exterior M)) : Diff M d u g := by
  intro x hx
  apply (h x hx).congr_of_eventuallyEq
  have hc : Continuous (d.line x) := by cases d <;> unfold AxisDir.line <;> simp only <;> fun_prop
  have he := e.eventuallyEq_of_mem ((open_exterior M).mem_nhds hx)
  have ht := hc.tendsto (d.atPoint x)
  rw [AxisDir.line_self] at ht
  exact he.comp_tendsto ht

theorem Diff.add (h : Diff M d f g) (k : Diff M d u v) :
    Diff M d (fun x => f x+u x) (fun x => g x+v x) :=
  fun x hx => (h x hx).add (k x hx)

theorem Diff.scale (h : Diff M d f g) (k : ℝ) :
    Diff M d (fun x => k*f x) (fun x => k*g x) :=
  fun x hx => (h x hx).const_mul k

theorem Diff.mul (h : Diff M d f g) (k : Diff M d u v) :
    Diff M d (fun x => f x*u x) (fun x => g x*u x+f x*v x) := by
  intro x hx
  have ht := (h x hx).mul (k x hx)
  simp only [AxisDir.line_self] at ht
  exact ht

def Trig.rate (b : Trig) (d : AxisDir) (x : Event) :=
  match b,d with
  | .sinA,.axial => cos x.2.2.2
  | .cosA,.axial => -sin x.2.2.2
  | .sinD,.polar => cos x.2.2.1
  | .cosD,.polar => -sin x.2.2.1
  | _,_ => 0

theorem Trig.diff (b : Trig) (M : ℝ) (d : AxisDir) : Diff M d b.eval (b.rate d) := by
  intro x _
  cases b <;> cases d <;> simp only [eval,AxisDir.line,AxisDir.atPoint,rate] <;>
    first | exact hasDerivAt_sin _ | exact hasDerivAt_cos _ | exact hasDerivAt_const _ _

def polarValue (U : Fields) (l : Word) (x : Event) :=
  cos x.2.2.2 * val U (.X::l) x + sin x.2.2.2 * val U (.Y::l) x

def azimuthValue (U : Fields) (l : Word) (x : Event) :=
  cos x.2.2.1 * (cos x.2.2.2 * val U (.Y::l) x - sin x.2.2.2 * val U (.X::l) x) +
    sin x.2.2.1 * val U (.Z::l) x

variable {U : Fields} {x : Event}

theorem Tower.polar (h : Tower M U) (l : Word) (hx : x ∈ exterior M) :
    (U l).q x = polarValue U l x := by
  rw [polarValue,h.derivative .X l hx,h.derivative .Y l hx]
  simp only [applied,action]
  have hc := congrArg (fun z : ℝ => (U l).q x*z) (sin_sq_add_cos_sq x.2.2.2)
  linarith only [hc]

theorem Tower.azimuth (h : Tower M U) (l : Word) (hx : x ∈ exterior M) :
    (U l).b x = azimuthValue U l x := by
  have hn := (sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2).ne'
  have hb : (U l).b x = (U l).p x/sin x.2.2.1 := (h.local_jet l hx).bval
  rw [hb,azimuthValue,h.derivative .X l hx,h.derivative .Y l hx,h.derivative .Z l hx]
  simp only [applied,action]
  field_simp
  have hc (a : ℝ) : cos a^2 = 1 - sin a^2 := by linarith only [sin_sq_add_cos_sq a]
  ring_nf
  simp only [hc]
  ring

end
end ExtremalKerr.Chart.Energy.Frame
