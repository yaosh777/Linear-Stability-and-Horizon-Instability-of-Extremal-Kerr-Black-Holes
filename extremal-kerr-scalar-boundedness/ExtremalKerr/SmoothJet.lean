import ExtremalKerr.SmoothPartial

/-! # Energy jets from two smooth functions in polar coordinates -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

namespace Smooth

def pack (u b : Smooth Event) : Scalar where
  u := u.cm
  v := (u.atVec eR).cm
  q := (u.atVec eD).cm
  p := (u.atVec eA).cm
  rr := ((u.atVec eR).atVec eR).cm
  rq := ((u.atVec eR).atVec eD).cm
  rp := ((u.atVec eR).atVec eA).cm
  dd := ((u.atVec eD).atVec eD).cm
  pp := ((u.atVec eA).atVec eA).cm
  b := b.cm
  br := (b.atVec eR).cm
  bp := (b.atVec eA).cm
  w := (u.atVec eT).cm
  tt := ((u.atVec eT).atVec eT).cm
  tr := ((u.atVec eT).atVec eR).cm
  tq := ((u.atVec eT).atVec eD).cm
  tp := ((u.atVec eT).atVec eA).cm
  tb := (b.atVec eT).cm

theorem packed_angular (u b : Smooth Event) (x : Event) :
    ∃ m, HasDerivAt (fun y => (u.pack b).q (x.1,x.2.1,x.2.2.1,y)) m x.2.2.2 ∧
      HasDerivAt (fun y => (u.pack b).p (x.1,x.2.1,y,x.2.2.2)) m x.2.2.1 := by
  refine ⟨_,((u.atVec eD).jet x).a,?_⟩
  rw [u.exchange eA eD]
  exact ((u.atVec eA).jet x).d

theorem packed_jet (u b : Smooth Event)
    (he : ∀ x : Event, (u.atVec eA).val x = sin x.2.2.1 * b.val x)
    (t r θ a : ℝ) (hθ : θ ∈ Ioo 0 π) : (u.pack b).Jet t r θ a := by
  let x : Event := (t,r,θ,a)
  have hu := u.jet x
  have hv := (u.atVec eR).jet x
  have hq := (u.atVec eD).jet x
  have hp := (u.atVec eA).jet x
  have hw := (u.atVec eT).jet x
  have hb := b.jet x
  have hr := hq.r
  have hpr := hp.r
  have hvt := hv.t
  have hqt := hq.t
  have hpt := hp.t
  rw [u.exchange eR eD] at hr
  rw [u.exchange eR eA] at hpr
  rw [u.exchange eT eR] at hvt
  rw [u.exchange eT eD] at hqt
  rw [u.exchange eT eA] at hpt
  refine ⟨hu.r,hu.d,hu.a,hv.r,hv.d,hv.a,hr,hq.d,hpr,hp.a,hb.r,hb.a,
    hu.t,hw.t,hvt,hqt,hpt,hb.t,hw.r,hw.d,hw.a,?_,?_,?_,?_⟩
  all_goals
    apply (eq_div_iff (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne').mpr
    rw [mul_comm]
  · exact (he x).symm
  · exact ((hb.r.const_mul (sin θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => he (t,y,θ,a))).unique hpr
  · exact ((hb.a.const_mul (sin θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => he (t,r,θ,y))).unique hp.a
  · exact ((hb.t.const_mul (sin θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => he (y,r,θ,a))).unique hpt

end Smooth

end
end ExtremalKerr.Chart.Energy.Frame
