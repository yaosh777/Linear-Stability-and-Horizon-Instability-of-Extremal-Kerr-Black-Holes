import ExtremalKerr.CoupledCurrent

/-! # Integrated estimates for the coupled equations -/

namespace ExtremalKerr.Chart.Energy.System
noncomputable section
open Real Set MeasureTheory

variable {ι : Type} [Fintype ι] {U : ι → Scalar} {M C R₀ L t r : ℝ}

theorem Coupled.growth (h : Coupled U M C) (hM : 0 < M)
    (ht : 0 < t) (hr : M < r) :
    avg 0 (Et U M) t r ≤ avg 0 (Fr U M) t r + rate M C * avg 0 (E U M) t r := by
  have he := onSlice (contE U M) t
  have hf := onSlice (contFr U M) t
  have hg := onSlice (contGθ U) t
  have hh := onSlice (contHa U M) t
  have hG := polar_zero (onSlice (contG U) t) hg (r := r)
    (fun θ hθ a => HasDerivAt.fun_sum (A := fun i y => (U i).G (t,r,y,a))
      (fun i _ => (h.smooth i t ht.le r hr θ hθ a).polar))
    (fun a => by simp [G,Scalar.G]) 0
  have hH := axial_zero (onSlice (contH U M) t) hh (r := r)
    (fun θ hθ a => HasDerivAt.fun_sum (A := fun i y => (U i).H M (t,r,θ,y))
      (fun i _ => (h.smooth i t ht.le r hr θ hθ a).axial M))
    0 (fun θ hθ => h.periodic t ht r hr θ hθ 0)
  have hc := (hf.add hg).add hh
  have ha := he.const_mul (rate M C)
  have hb := sphere_mono (onSlice (contEt U M) t) (hc.add ha) (r := r)
    (fun θ hθ a => h.differential hM ht hr hθ a) 0
  rw [sphere_add hc ha,sphere_add (hf.add hg) hh,sphere_add hf hg,hG,hH,add_zero,
    add_zero,sphere_scale] at hb
  exact hb

theorem Coupled.balance (h : Coupled U M C) (hM : 0 < M) :
    Balance M (rate M C) (avg 0 (E U M)) (avg 0 (F U M))
      (avg 0 (Et U M)) (avg 0 (Fr U M)) := by
  refine ⟨avg_cont (contE U M) 0,avg_cont (contF U M) 0,
    avg_cont (contEt U M) 0,avg_cont (contFr U M) 0,?_,?_,?_,?_,?_,
    fun _ ht _ hr => h.growth hM ht hr⟩
  · intro t ht r hr
    exact avg_time (contE U M) (contEt U M) ht
      (fun y hy θ hθ a => HasDerivAt.fun_sum (A := fun i z => (U i).E M (z,r,θ,a))
        (fun i _ => (h.smooth i y hy.le r hr θ hθ a).time M)) 0
  · intro t ht r hr
    exact sphere_deriv (onSlice (contF U M) t) (onSlice (contFr U M) t) hr
      (fun y hy θ hθ a => HasDerivAt.fun_sum (A := fun i z => (U i).F M (t,z,θ,a))
        (fun i _ => (h.smooth i t ht.le y hy θ hθ a).radial M)) 0
  · intro t ht
    apply sphere_nonneg (onSlice (contF U M) t) (r := M)
    intro θ hθ a
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
        (flow_horizon (h.axis i ht.le le_rfl hθ a))
  · intro t ht r hr
    exact sphere_nonneg (onSlice (contE U M) t)
      (fun _ hθ a => h.positive hM ht hr.le hθ a) 0
  · intro t ht r hr
    have he := onSlice (contE U M) t
    have hf := onSlice (contF U M) t
    apply abs_le.mpr
    constructor
    · have hl := sphere_mono (he.const_mul (-128)) hf (r := r)
        (fun θ hθ a => by simpa only [neg_mul] using (abs_le.mp (h.speed hM ht hr hθ a)).1) 0
      rw [sphere_scale,neg_mul] at hl
      exact hl
    · have hu := sphere_mono hf (he.const_mul 128) (r := r)
        (fun θ hθ a => (abs_le.mp (h.speed hM ht hr hθ a)).2) 0
      rw [sphere_scale] at hu
      exact hu

def Initial (U : ι → Scalar) (M R₀ : ℝ) :=
  ∀ r, M < r → R₀ < r → ∀ θ ∈ Ioo 0 π, ∀ a, E U M (0,r,θ,a) = 0

theorem Initial.zero (hz : Initial U M R₀) (hr : M < r) (ha : R₀ < r) :
    avg 0 (E U M) 0 r = 0 := by
  have he (a : ℝ) : EqOn (fun θ => E U M (0,r,θ,a)) (fun _ => 0) (Ioo 0 π) :=
    fun θ hθ => hz r hr ha θ hθ a
  have hall (θ) (ht : θ ∈ uIcc 0 π) (a) : E U M (0,r,θ,a) = 0 := by
    rw [uIcc_of_le pi_pos.le,← closure_Ioo pi_pos.ne] at ht
    exact (he a).closure (by fun_prop) continuous_const ht
  have hh : EqOn (fun θ => ∫ a in (0:ℝ)..0+2*π, E U M (0,r,θ,a))
      (fun _ => (0:ℝ)) (uIcc 0 π) := by
    intro y hy
    simp [hall y hy]
  exact (intervalIntegral.integral_congr hh).trans (by simp)

def slice (U : ι → Scalar) (M L t : ℝ) := ∫ r in M..L, avg 0 (E U M) t r

theorem Coupled.estimate (h : Coupled U M C) (hM : 0 < M)
    (hz : Initial U M R₀) (hR : M ≤ R₀) (ht : 0 ≤ t) (hL : R₀+128*t < L) :
    slice U M L t ≤ exp (rate M C*t) * slice U M R₀ 0 := by
  have hb := h.balance hM
  have he := (le_add_of_nonneg_right (hb.horizon_nonneg ht)).trans
    (hb.estimate (fun _ hr ha => hz.zero hr ha) hR ht hL)
  rwa [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he

end
end ExtremalKerr.Chart.Energy.System
