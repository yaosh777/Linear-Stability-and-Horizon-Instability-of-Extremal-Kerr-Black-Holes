import ExtremalKerr.RegularSource
import ExtremalKerr.ComplexEvolution

/-! # Complex expressions for derivatives of the cutoff source -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

open Topology Filter
open scoped ContDiff

def packed (F : Function4) (x : Event) := F x.1 x.2.1 x.2.2.1 x.2.2.2

def Pair (M : ℝ) (U V : Fields) (F : Function4) : Prop :=
  ∃ a b, Regular U V a ∧ Regular U V b ∧
    ∀ x ∈ exterior M, packed F x = combine (a x) (b x)

variable {M : ℝ} {U V : Fields} {F G : Function4} {a b : Fn}

theorem Pair.real (ha : Regular U V a) :
    Pair M U V (fun t r θ α => (a (t,r,θ,α) : ℂ)) :=
  ⟨_,_,ha,.const 0,fun x _ => by simp [packed,combine]⟩

theorem pair_const (M : ℝ) (U V : Fields) (k : ℂ) :
    Pair M U V (fun _ _ _ _ => k) := by
  refine ⟨_,_,.const k.re,.const k.im,fun x _ => ?_⟩
  change k = combine k.re k.im
  apply Complex.ext <;> simp

theorem Pair.add (hf : Pair M U V F) (hg : Pair M U V G) :
    Pair M U V (fun t r θ α => F t r θ α + G t r θ α) := by
  obtain ⟨a,b,ha,hb,ef⟩ := hf
  obtain ⟨c,d,hc,hd,eg⟩ := hg
  refine ⟨_,_,ha.add hc,hb.add hd,fun x hx => ?_⟩
  change packed F x + packed G x = _
  rw [ef _ hx,eg _ hx]
  apply Complex.ext <;> simp

theorem Pair.mul (hf : Pair M U V F) (hg : Pair M U V G) :
    Pair M U V (fun t r θ α => F t r θ α * G t r θ α) := by
  obtain ⟨a,b,ha,hb,ef⟩ := hf
  obtain ⟨c,d,hc,hd,eg⟩ := hg
  refine ⟨_,_,(ha.mul hc).sub (hb.mul hd),(ha.mul hd).add (hb.mul hc),fun x hx => ?_⟩
  change packed F x * packed G x = _
  rw [ef _ hx,eg _ hx]
  apply Complex.ext <;> simp

theorem Along.time (e : Along M .T a b) (x : Event) (hx : x ∈ exterior M) :
    HasDerivAt (fun t => a (t,x.2)) (b x) x.1 := by
  obtain ⟨_,_,_,_,hd,he⟩ := e x hx
  rw [he]
  exact hd.t

theorem Along.radial (e : Along M .R a b) (x : Event) (hx : x ∈ exterior M) :
    HasDerivAt (fun r => a (x.1,r,x.2.2)) (b x) x.2.1 := by
  obtain ⟨_,_,_,_,hd,he⟩ := e x hx
  rw [he]
  exact hd.r

theorem Pair.time (hf : Pair M U V F) (h : SmoothPair M U V) :
    Pair M U V (Chart.T F) := by
  obtain ⟨a,b,ha,hb,ef⟩ := hf
  obtain ⟨c,hc,dc⟩ := ha.diff h .T
  obtain ⟨d,hd,dd⟩ := hb.diff h .T
  refine ⟨c,d,hc,hd,fun x hx => ?_⟩
  apply HasDerivAt.deriv
  apply (combine_deriv (dc.time x hx) (dd.time x hx)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show 0 < x.1 from hx.1)] with t ht
  exact ef (t,x.2) ⟨ht,hx.2⟩

theorem Pair.radial (hf : Pair M U V F) (h : SmoothPair M U V) :
    Pair M U V (Chart.R F) := by
  obtain ⟨a,b,ha,hb,ef⟩ := hf
  obtain ⟨c,hc,dc⟩ := ha.diff h .R
  obtain ⟨d,hd,dd⟩ := hb.diff h .R
  refine ⟨c,d,hc,hd,fun x hx => ?_⟩
  apply HasDerivAt.deriv
  apply (combine_deriv (dc.radial x hx) (dd.radial x hx)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show M < x.2.1 from hx.2.1)] with r hr
  exact ef (x.1,r,x.2.2) ⟨hx.1,hr,hx.2.2⟩

end
end ExtremalKerr.Chart.Energy.Frame
