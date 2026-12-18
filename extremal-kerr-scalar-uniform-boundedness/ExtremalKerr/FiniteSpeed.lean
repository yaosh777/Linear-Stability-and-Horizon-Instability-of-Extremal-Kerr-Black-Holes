import ExtremalKerr.SphereBalance

/-!
# Finite propagation from the scalar equation

The data are the values of u and ∂τu at time zero. A second result
allows an unrestricted lower vertex of the cone, giving uniqueness
from zero initial data up to the horizon.
-/

namespace ExtremalKerr.Chart.Energy.Scalar
noncomputable section
open Set Real Filter Topology

def ZeroData (M A : ℝ) (U : Scalar) : Prop :=
  ∀ r, M < r → A < r → ∀ θ ∈ Ioo 0 π, ∀ a,
    U.u (0,r,θ,a) = 0 ∧ U.w (0,r,θ,a) = 0

variable {M A t r θ : ℝ} {U : Scalar}

theorem Solution.energy_initial (h : Solution M U) (hz : ZeroData M A U) (hr : M < r)
    (ha : A < r) (l : ℝ) : avg l (U.E M) 0 r = 0 := by
  have he (a : ℝ) : EqOn (fun θ => U.E M (0,r,θ,a)) (fun _ => 0) (Ioo 0 π) := by
    intro θ hθ
    have hj := h.smooth 0 le_rfl r hr θ hθ a
    have hr' : (fun y => U.u (0,y,θ,a)) =ᶠ[𝓝 r] (fun _ => (0:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr,Ioi_mem_nhds ha] with y hy hy' using (hz y hy hy' θ hθ a).1
    have ht' : (fun y => U.u (0,r,y,a)) =ᶠ[𝓝 θ] (fun _ => (0:ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy using (hz r hr ha y hy a).1
    have hp' : (fun y => U.u (0,r,θ,y)) =ᶠ[𝓝 a] (fun _ => (0:ℝ)) :=
      Eventually.of_forall fun y => (hz r hr ha θ hθ y).1
    have hv := hj.ur.unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq hr')
    have hq := hj.uθ.unique ((hasDerivAt_const θ (0:ℝ)).congr_of_eventuallyEq ht')
    have hp := hj.ua.unique ((hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq hp')
    simp [E, energy, (hz r hr ha θ hθ a).2, hj.bval, hv, hq, hp]
  have hall (θ) (ht : θ ∈ uIcc 0 π) (a) : U.E M (0,r,θ,a) = 0 := by
    rw [uIcc_of_le pi_pos.le, ← closure_Ioo pi_pos.ne] at ht
    exact (he a).closure (by fun_prop) continuous_const ht
  have hh : EqOn (fun θ => ∫ a in l..l+2*π, U.E M (0,r,θ,a)) (fun _ => (0:ℝ)) (uIcc 0 π) := by
    intro y hy
    simp [hall y hy]
  exact (intervalIntegral.integral_congr hh).trans (by simp)

theorem Solution.zero_time (h : Solution M U) (hM : 0 < M) (hz : ZeroData M A U)
    (ht : 0 ≤ t) (hr : M < r) (ha : A+128*t < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    U.w (t,r,θ,a) = 0 := by
  have hi (l : ℝ) := (h.balance hM l).propagation
    (fun _ hy hy' => h.energy_initial hz hy hy' l) ht hr ha
  have he := sphere_rigid (onSlice (U.continuous_E M) t) (h.positive hM ht hr)
    (fun l => (hi l).le) θ hθ a
  unfold E at he
  have hv := (mul_eq_zero.mp he).resolve_left (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hc := energy_control (T := U.w (t,r,θ,a)) (v := U.v (t,r,θ,a)) (q := U.q (t,r,θ,a))
    hM hr.le (h.axis_relation ht hr.le hθ a)
  rw [hv, mul_zero] at hc
  by_contra hn
  have := hM.trans hr
  exact (by unfold size; positivity : 0 < size r (U.w (t,r,θ,a)) (U.v (t,r,θ,a))
    (U.q (t,r,θ,a)) (U.b (t,r,θ,a))).not_ge hc

theorem Solution.propagation (h : Solution M U) (hM : 0 < M) (hz : ZeroData M A U)
    (ht : 0 ≤ t) (hr : M < r) (ha : A+128*t < r) (hθ : θ ∈ Icc 0 π) (a : ℝ) :
    U.u (t,r,θ,a) = 0 := by
  have he : EqOn (fun y => U.u (t,r,y,a)) (fun _ => 0) (Ioo 0 π) := by
    intro y hy
    have hc : Continuous (fun x => U.u (x,r,y,a)) := by fun_prop
    have hd (x) (hx : x ∈ Ioo 0 t) :
        HasDerivAt (fun z => U.u (z,r,y,a)) 0 x := by
      have hj := (h.smooth x hx.1.le r hr y hy a).ut
      rwa [h.zero_time hM hz hx.1.le hr (by linarith [hx.2]) hy a] at hj
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun _ => (0:ℝ)) ht hc.continuousOn hd intervalIntegrable_const
    simpa [(hz r hr (by linarith) y hy a).1] using hi.symm
  exact he.closure (by fun_prop) continuous_const (by rwa [closure_Ioo pi_pos.ne] : θ ∈ _)

theorem Solution.zero (h : Solution M U) (hM : 0 < M) (hz : ZeroData M M U)
    (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Icc 0 π) (a : ℝ) :
    U.u (t,r,θ,a) = 0 := by
  have hx : ZeroData M (M-128*t) U := fun x hy _ => hz x hy hy
  have he : EqOn (fun y => U.u (t,y,θ,a)) (fun _ => 0) (Ioi M) := by
    intro y hy
    exact h.propagation hM hx ht hy (by rw [sub_add_cancel]; exact hy) hθ a
  exact he.closure (by fun_prop) continuous_const (by rwa [closure_Ioi] : r ∈ _)

end
end ExtremalKerr.Chart.Energy.Scalar

