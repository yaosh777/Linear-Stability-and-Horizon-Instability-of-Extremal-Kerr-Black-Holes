import ExtremalKerr.RotationJet
import ExtremalKerr.CoupledEnergy

/-! # Periodicity and support of all differentiated fields -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

open Filter Topology

def shift (x : Event) : Event := (x.1,x.2.1,x.2.2.1,x.2.2.2+2*π)

def Circular (M : ℝ) (f : Fn) := ∀ x ∈ exterior M, f (shift x) = f x

def Supported (M R₀ : ℝ) (f : Fn) :=
  ∀ x ∈ exterior M, R₀ + 128*x.1 < x.2.1 → f x = 0

variable {M R₀ w v q p : ℝ} {x : Event} {i : Dir} {f g : Fn} {U : Fields}

theorem Partial.translate (hf : Partial f (shift x) w v q p) :
    Partial (fun y => f (shift y)) x w v q p := by
  refine ⟨hf.t,hf.r,hf.d,?_⟩
  have ha : HasDerivAt (fun y => f (x.1,x.2.1,x.2.2.1,y)) p (x.2.2.2+2*π) := hf.a
  have hd := ha.comp x.2.2.2 ((hasDerivAt_id' x.2.2.2).add_const (2*π))
  rw [mul_one] at hd
  exact hd

theorem Along.circular (hd : Along M i f g) (hc : Circular M f) : Circular M g := by
  intro x hx
  have hs : shift x ∈ exterior M := ⟨hx.1,hx.2.1,hx.2.2.1,mem_univ _⟩
  obtain ⟨w,v,q,p,df,he⟩ := hd x hx
  obtain ⟨W,V,Q,P,dg,he'⟩ := hd (shift x) hs
  have eq : EqOn (fun y => f (shift y)) f (exterior M) := fun y hy => hc y hy
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (df.congr hx eq).unique dg.translate
  rw [he',he]
  cases i <;> simp [action,shift,sin_add_two_pi,cos_add_two_pi]

theorem Tower.circular (h : Tower M U) (hc : Circular M (val U [])) (l : Word) :
    Circular M (val U l) := by
  induction l with
  | nil => exact hc
  | cons i l ih => exact (h.along i l).circular ih

theorem Partial.local_congr (hf : Partial f x w v q p) (he : g =ᶠ[𝓝 x] f) :
    Partial g x w v q p := by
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

theorem Along.support (hd : Along M i f g) (hs : Supported M R₀ f) :
    Supported M R₀ g := by
  intro x hx hr
  have he : f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    have ho : IsOpen {y : Event | R₀+128*y.1 < y.2.1} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [(open_exterior M).mem_nhds hx, ho.mem_nhds hr] with y hy hr' using hs y hy hr'
  obtain ⟨w,v,q,p,df,eg⟩ := hd x hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ((const_partial x 0).local_congr he).unique df
  rw [eg]
  cases i <;> simp [action]

theorem Tower.support (h : Tower M U) (hs : Supported M R₀ (val U [])) (l : Word) :
    Supported M R₀ (val U l) := by
  induction l with
  | nil => exact hs
  | cons i l ih => exact (h.along i l).support ih

theorem Tower.gradient_zero (h : Tower M U) (hs : Supported M R₀ (val U []))
    (l : Word) (hx : x ∈ exterior M) (hr : R₀+128*x.1 < x.2.1) :
    (U l).w x = 0 ∧ (U l).v x = 0 ∧ (U l).q x = 0 ∧ (U l).p x = 0 := by
  have he : val U l =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    have ho : IsOpen {y : Event | R₀+128*y.1 < y.2.1} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [(open_exterior M).mem_nhds hx,ho.mem_nhds hr] with y hy hr' using
      h.support hs l y hy hr'
  have hj := h.local_jet l hx
  have hd : Partial (val U l) x ((U l).w x) ((U l).v x) ((U l).q x) ((U l).p x) :=
    ⟨hj.ut,hj.ur,hj.uθ,hj.ua⟩
  exact hd.unique ((const_partial x 0).local_congr he)

theorem Tower.initial (h : Tower M U) (hs : Supported M R₀ (val U []))
    (l : Word) {r θ : ℝ} (hr : M < r) (hr' : R₀ < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    (U l).E M (0,r,θ,a) = 0 := by
  have he : EqOn (fun t => (U l).E M (t,r,θ,a)) (fun _ => 0)
      (Ioo 0 ((r-R₀)/128)) := by
    intro t ht
    have hx : (t,r,θ,a) ∈ exterior M := ⟨ht.1,hr,hθ,mem_univ _⟩
    obtain ⟨hw,hv,hq,hp⟩ := h.gradient_zero hs l hx
      (show R₀+128*t < r by linarith [ht.2])
    simp [Scalar.E,energy,(h.local_jet l hx).bval,hw,hv,hq,hp]
  have hh : (0:ℝ) < (r-R₀)/128 := by linarith
  exact he.closure (by fun_prop) continuous_const
    (by rw [closure_Ioo hh.ne]; exact left_mem_Icc.mpr hh.le : (0:ℝ) ∈ _)

end
end ExtremalKerr.Chart.Energy.Frame
