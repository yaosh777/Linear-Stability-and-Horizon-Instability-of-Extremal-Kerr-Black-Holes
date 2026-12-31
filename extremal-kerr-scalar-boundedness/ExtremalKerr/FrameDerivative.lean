import ExtremalKerr.TimeBalance

/-!
# Derivatives along the stationary, radial and rotational fields

All differential equalities here are local on the open chart. In
particular neither the values at the horizon nor those on the axis
are used when differentiating an identity.
-/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Filter Topology

inductive Dir | T | R | X | Y | Z
  deriving DecidableEq

instance : Fintype Dir where
  elems := {.T,.R,.X,.Y,.Z}
  complete i := by cases i <;> simp

open Dir

abbrev Fn := Event → ℝ

def exterior (M : ℝ) : Set Event := Ioi 0 ×ˢ Ioi M ×ˢ Ioo 0 π ×ˢ univ

theorem open_exterior (M : ℝ) : IsOpen (exterior M) :=
  isOpen_Ioi.prod (isOpen_Ioi.prod (isOpen_Ioo.prod isOpen_univ))

def action (i : Dir) (θ a w v q p : ℝ) : ℝ :=
  match i with
  | .T => w
  | .R => v
  | .X => cos a*q - sin a*(cos θ/sin θ)*p
  | .Y => sin a*q + cos a*(cos θ/sin θ)*p
  | .Z => p

structure Partial (f : Fn) (x : Event) (w v q p : ℝ) : Prop where
  t : HasDerivAt (fun y => f (y,x.2)) w x.1
  r : HasDerivAt (fun y => f (x.1,y,x.2.2)) v x.2.1
  d : HasDerivAt (fun y => f (x.1,x.2.1,y,x.2.2.2)) q x.2.2.1
  a : HasDerivAt (fun y => f (x.1,x.2.1,x.2.2.1,y)) p x.2.2.2

variable {M w v q p W V Q P : ℝ} {x : Event} {f g u z : Fn} {i : Dir}

theorem Partial.unique (hf : Partial f x w v q p) (hg : Partial f x W V Q P) :
    w = W ∧ v = V ∧ q = Q ∧ p = P :=
  ⟨hf.t.unique hg.t,hf.r.unique hg.r,hf.d.unique hg.d,hf.a.unique hg.a⟩

theorem Partial.congr (hf : Partial f x w v q p) (hx : x ∈ exterior M)
    (e : EqOn g f (exterior M)) : Partial g x w v q p := by
  have he := e.eventuallyEq_of_mem ((open_exterior M).mem_nhds hx)
  refine ⟨hf.t.congr_of_eventuallyEq ?_,hf.r.congr_of_eventuallyEq ?_,
    hf.d.congr_of_eventuallyEq ?_,hf.a.congr_of_eventuallyEq ?_⟩
  · exact he.comp_tendsto (show Tendsto (fun y => (y,x.2)) (𝓝 x.1) (𝓝 x) from
      (continuous_id.prodMk continuous_const).continuousAt)
  · exact he.comp_tendsto (show Tendsto (fun y => (x.1,y,x.2.2)) (𝓝 x.2.1) (𝓝 x) from
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt)
  · exact he.comp_tendsto (show Tendsto (fun y => (x.1,x.2.1,y,x.2.2.2))
      (𝓝 x.2.2.1) (𝓝 x) from
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))).continuousAt)
  · exact he.comp_tendsto (show Tendsto (fun y => (x.1,x.2.1,x.2.2.1,y))
      (𝓝 x.2.2.2) (𝓝 x) from
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).continuousAt)

theorem Partial.add (hf : Partial f x w v q p) (hg : Partial g x W V Q P) :
    Partial (fun y => f y+g y) x (w+W) (v+V) (q+Q) (p+P) :=
  ⟨hf.t.add hg.t,hf.r.add hg.r,hf.d.add hg.d,hf.a.add hg.a⟩

theorem Partial.sub (hf : Partial f x w v q p) (hg : Partial g x W V Q P) :
    Partial (fun y => f y-g y) x (w-W) (v-V) (q-Q) (p-P) :=
  ⟨hf.t.sub hg.t,hf.r.sub hg.r,hf.d.sub hg.d,hf.a.sub hg.a⟩

theorem Partial.mul (hf : Partial f x w v q p) (hg : Partial g x W V Q P) :
    Partial (fun y => f y*g y) x (w*g x+f x*W) (v*g x+f x*V)
      (q*g x+f x*Q) (p*g x+f x*P) :=
  ⟨hf.t.mul hg.t,hf.r.mul hg.r,hf.d.mul hg.d,hf.a.mul hg.a⟩

theorem const_partial (x : Event) (k : ℝ) : Partial (fun _ => k) x 0 0 0 0 :=
  ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩

def Along (M : ℝ) (i : Dir) (f g : Fn) : Prop :=
  ∀ x ∈ exterior M, ∃ w v q p, Partial f x w v q p ∧
    g x = action i x.2.2.1 x.2.2.2 w v q p

theorem Along.unique (h : Along M i f g) (h' : Along M i f z) :
    EqOn g z (exterior M) := by
  intro x hx
  obtain ⟨w,v,q,p,d,e⟩ := h x hx
  obtain ⟨W,V,Q,P,D,E⟩ := h' x hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := d.unique D
  exact e.trans E.symm

theorem Along.congr (h : Along M i f g) (hf : EqOn u f (exterior M))
    (hg : EqOn z g (exterior M)) : Along M i u z := by
  intro x hx
  obtain ⟨w,v,q,p,d,e⟩ := h x hx
  exact ⟨w,v,q,p,d.congr hx hf,(hg hx).trans e⟩

theorem Along.change (h : Along M i f g) (e : EqOn z g (exterior M)) :
    Along M i f z := h.congr (fun _ _ => rfl) e

theorem Along.add (h : Along M i f g) (k : Along M i u z) :
    Along M i (fun x => f x+u x) (fun x => g x+z x) := by
  intro x hx
  obtain ⟨w,v,q,p,d,e⟩ := h x hx
  obtain ⟨W,V,Q,P,D,E⟩ := k x hx
  refine ⟨_,_,_,_,d.add D,?_⟩
  simp only [e,E]
  cases i <;> simp only [action]
  all_goals ring

theorem Along.sub (h : Along M i f g) (k : Along M i u z) :
    Along M i (fun x => f x-u x) (fun x => g x-z x) := by
  intro x hx
  obtain ⟨w,v,q,p,d,e⟩ := h x hx
  obtain ⟨W,V,Q,P,D,E⟩ := k x hx
  refine ⟨_,_,_,_,d.sub D,?_⟩
  simp only [e,E]
  cases i <;> simp only [action]
  all_goals ring

theorem Along.mul (h : Along M i f g) (k : Along M i u z) :
    Along M i (fun x => f x*u x) (fun x => g x*u x+f x*z x) := by
  intro x hx
  obtain ⟨w,v,q,p,d,e⟩ := h x hx
  obtain ⟨W,V,Q,P,D,E⟩ := k x hx
  refine ⟨_,_,_,_,d.mul D,?_⟩
  simp only [e,E]
  cases i <;> simp only [action]
  all_goals ring

theorem along_const (M : ℝ) (i : Dir) (k : ℝ) : Along M i (fun _ => k) (fun _ => 0) := by
  intro x _
  refine ⟨_,_,_,_,const_partial x k,?_⟩
  cases i <;> simp [action]

theorem Along.scale (h : Along M i f g) (k : ℝ) :
    Along M i (fun x => k*f x) (fun x => k*g x) :=
  ((along_const M i k).mul h).change (by intro x _; simp)

end
end ExtremalKerr.Chart.Energy.Frame
