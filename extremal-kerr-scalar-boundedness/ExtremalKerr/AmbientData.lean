import ExtremalKerr.AmbientTower
import ExtremalKerr.FrameReduction

/-! # A smooth spacetime field on the sphere supplies the Cauchy and derivative data -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

attribute [local instance] positivePeriod

namespace Smooth

variable (u v : Smooth Ambient)

def circles : C(ℝ × (ℝ × ℝ × ℝ),ℂ) :=
  ⟨fun x => combine (u.pull.val (x.2.1,x.2.2.1,x.2.2.2,x.1))
      (v.pull.val (x.2.1,x.2.2.1,x.2.2.2,x.1)), by
    have hu := u.pull.property.continuous
    have hv := v.pull.property.continuous
    have he : Continuous (fun x : ℝ × (ℝ × ℝ × ℝ) => (x.2.1,x.2.2.1,x.2.2.2,x.1)) :=
      by fun_prop
    exact (Complex.continuous_ofReal.comp (hu.comp he)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hv.comp he)))⟩

theorem periodic : Function.Periodic (circles u v).curry (2*π) := by
  intro a
  ext1 x
  have he : embed (x.1,x.2.1,x.2.2,a+2*π) = embed (x.1,x.2.1,x.2.2,a) := by
    simp [embed]
  exact congrArg (fun y => combine (u.val y) (v.val y)) he

def angularMap : C(Azimuth,C(ℝ × ℝ × ℝ,ℂ)) :=
  ⟨(periodic u v).lift,by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).continuous_iff.mpr
    exact (circles u v).curry.continuous⟩

def evaluation : C((ℝ × ℝ × ℝ) × Azimuth,ℂ) :=
  ⟨fun x => angularMap u v x.2 x.1,by fun_prop⟩

def field : ExtremalKerr.Field := fun t r θ => (evaluation u v).curry (t,r,θ)

theorem joint : Joint (field u v) := (evaluation u v).curry.continuous

theorem values (t r θ a : ℝ) :
    lift (field u v) t r θ a =
      combine (u.val (embed (t,r,θ,a))) (v.val (embed (t,r,θ,a))) := rfl

theorem classical_field (M : ℝ) : Classical M (field u v) (u.fields []) (v.fields []) :=
  ⟨(tower M u).jet [],(tower M v).jet [],fun _ _ _ _ _ _ _ => rfl⟩

theorem regular (M : ℝ) : FrameSmooth M (field u v) :=
  ⟨u.fields,v.fields,classical_field u v M,tower M u,tower M v⟩

theorem dt (t r θ a : ℝ) :
    HasDerivAt (fun s => lift (field u v) s r θ a)
      (combine ((u.pull.atVec eT).val (t,r,θ,a)) ((v.pull.atVec eT).val (t,r,θ,a))) t :=
  combine_deriv (u.pull.jet (t,r,θ,a)).t (v.pull.jet (t,r,θ,a)).t

theorem drad (t r θ a : ℝ) :
    HasDerivAt (fun s => lift (field u v) t s θ a)
      (combine ((u.pull.atVec eR).val (t,r,θ,a)) ((v.pull.atVec eR).val (t,r,θ,a))) r :=
  combine_deriv (u.pull.jet (t,r,θ,a)).r (v.pull.jet (t,r,θ,a)).r

theorem homogeneous {M : ℝ}
    (hw : ∀ t r θ a, 0 < t → M < r → θ ∈ Ioo 0 π →
      wave M (lift (field u v)) t r θ a = 0) : Homogeneous M (field u v) := by
  refine ⟨fun t r θ a => (dt u v t r θ a).differentiableAt,?_,?_,hw⟩
  · intro t r θ a
    have hd := combine_deriv ((u.pull.atVec eT).jet (t,r,θ,a)).t
      ((v.pull.atVec eT).jet (t,r,θ,a)).t
    exact (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (dt u v s r θ a).deriv)).differentiableAt
  · intro t r θ a
    have hd := combine_deriv ((u.pull.atVec eR).jet (t,r,θ,a)).t
      ((v.pull.atVec eR).jet (t,r,θ,a)).t
    exact (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (drad u v s r θ a).deriv)).differentiableAt

end Smooth

end
end ExtremalKerr.Chart.Energy.Frame
