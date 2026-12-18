import ExtremalKerr.SourceAlgebra
import ExtremalKerr.AxialTraces
import ExtremalKerr.CanonicalSwitch

/-! # Continuous extensions of cutoff source expressions -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

open Filter Topology
open scoped ContDiff
attribute [local instance] positivePeriod

variable {M : ℝ} {U V : Fields} {F : Function4}

theorem Pair.source (hf : Pair M U V F) (h : SmoothPair M U V) :
    Pair M U V (Chart.source M timeCutoff F) := by
  have hr := Pair.real (M := M) (Regular.r (U := U) (V := V))
  have hc : Regular U V (fun x => timeCoeff M x.2.1 x.2.2.1) := by
    simp only [timeCoeff,rho2,sq]
    exact .add (.add (.mul .r .r) (.mul (.const _) (.mul (.sphere .z) (.sphere .z))))
      (.mul (.const _) .r)
  have hn := Pair.real (M := M) hc.neg
  have hs : ContDiff ℝ ∞ ramp := by unfold ramp; fun_prop
  have ht : Pair M U V (fun t _ _ _ => timeCutoff t) :=
    Pair.real (Regular.time hs)
  have h₁ := ht.time h
  have h₂ := h₁.time h
  have ha := hn.mul ((h₂.mul hf).add (((pair_const M U V 2).mul h₁).mul (hf.time h)))
  have hb := (((pair_const M U V (4*M)).mul hr).mul h₁).mul (hf.radial h)
  have hd := ((pair_const M U V (2*M)).mul h₁).mul hf
  have he := (ha.add hb).add hd
  simp only [Complex.ofReal_neg] at he
  exact he

theorem Regular.closed_circle {a : Fn} (ha : Regular U V a) (h : SmoothPair M U V)
    {t r θ : ℝ} (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Icc 0 π) (b : ℝ) :
    a (t,r,θ,b+2*π) = a (t,r,θ,b) := by
  have he : EqOn (fun y : Event => a (shift y)) a (exterior M) :=
    fun x hx => ha.circular h x hx
  have hc : Continuous shift := by unfold shift; fun_prop
  have hx : (t,r,θ,b) ∈ closure (exterior M) := by
    simp only [exterior,closure_prod_eq,closure_Ioi,closure_Ioo Real.pi_pos.ne,closure_univ]
    exact ⟨ht,hr,hθ,mem_univ _⟩
  exact he.closure (ha.cont.comp hc) ha.cont hx

theorem Pair.extension (hf : Pair M U V F) (h : SmoothPair M U V) :
    ∃ G : ExtremalKerr.Field, Joint G ∧
      ∀ t r θ b, 0 < t → M < r → θ ∈ Ioo 0 π → lift G t r θ b = F t r θ b := by
  obtain ⟨a,b,ha,hb,e⟩ := hf
  let A := fun x => combine (a x) (b x)
  have ha' := ha.cont
  have hb' := hb.cont
  have hc : Continuous A := by
    unfold A combine
    exact (Complex.continuous_ofReal.comp ha').add
      (continuous_const.mul (Complex.continuous_ofReal.comp hb'))
  have hp (t) (ht : 0 ≤ t) (r) (hr : M ≤ r) (θ) (hθ : θ ∈ Icc 0 π) :
      Function.Periodic (onOrbit A t r θ) (2*π) := by
    intro y
    exact congrArg₂ combine (ha.closed_circle h ht hr hθ y) (hb.closed_circle h ht hr hθ y)
  obtain ⟨G,hG,hg⟩ := descend_orbits (M := M) hc hp
  refine ⟨G,hG,fun t r θ y ht hr hθ => ?_⟩
  exact (congrFun (hg t ht.le r hr.le θ (Ioo_subset_Icc_self hθ)) y).trans
    (e (t,r,θ,y) ⟨ht,hr,hθ,mem_univ _⟩).symm

end
end ExtremalKerr.Chart.Energy.Frame
