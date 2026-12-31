import ExtremalKerr.SphericalSource
import ExtremalKerr.SourceAlgebra

/-! # The complex angular component of the source -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

variable {M : ℝ} {U V : Fields} {F : Function4} {a b c d : Fn}

theorem polar_pair (e : ∀ x ∈ exterior M, packed F x = combine (a x) (b x))
    (ha : Diff M .polar a c) (hb : Diff M .polar b d) :
    ∀ x ∈ exterior M, packed (D F) x = combine (c x) (d x) := by
  intro x hx
  unfold packed D
  apply HasDerivAt.deriv
  apply (combine_deriv (ha x hx) (hb x hx)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x.2.2.1 ∈ Ioo 0 π from hx.2.2.1)] with θ hθ
  exact e (x.1,x.2.1,θ,x.2.2.2) ⟨hx.1,hx.2.1,hθ,mem_univ _⟩

theorem axial_pair (e : ∀ x ∈ exterior M, packed F x = combine (a x) (b x))
    (ha : Diff M .axial a c) (hb : Diff M .axial b d) :
    ∀ x ∈ exterior M, packed (P F) x = combine (c x) (d x) := by
  intro x hx
  unfold packed P
  apply HasDerivAt.deriv
  apply (combine_deriv (ha x hx) (hb x hx)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => e (x.1,x.2.1,x.2.2.1,t)
    ⟨hx.1,hx.2.1,hx.2.2.1,mem_univ _⟩

theorem Pair.sphere (hf : Pair M U V F) (h : SmoothPair M U V) :
    Pair M U V (spherical F) := by
  obtain ⟨a,b,ha,hb,e⟩ := hf
  obtain ⟨l,hl,q,p,w,v,hq,hp,hw,hv,el⟩ := ha.angular_jet h
  obtain ⟨k,hk,Q,P',W,V',hQ,hP,hW,hV,ek⟩ := hb.angular_jet h
  have h₁ := polar_pair e hq hQ
  have h₂ := polar_pair h₁ hw hW
  have h₃ := axial_pair (axial_pair e hp hP) hv hV
  refine ⟨l,k,hl,hk,fun x hx => ?_⟩
  change packed (D (D F)) x + ((cos x.2.2.1/sin x.2.2.1 : ℝ) : ℂ)*packed (D F) x +
    packed (P (P F)) x/(sin x.2.2.1 : ℂ)^2 = _
  rw [h₁ x hx,h₂ x hx,h₃ x hx,el x hx,ek x hx]
  unfold combine
  push_cast
  ring

end
end ExtremalKerr.Chart.Energy.Frame
