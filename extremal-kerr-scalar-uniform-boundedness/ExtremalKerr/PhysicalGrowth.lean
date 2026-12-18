import ExtremalKerr.CauchyData

/-!
# Growth estimates on the physical exterior

We isolate bounds on first and second spatial derivatives of the
unswitched field. The field bound itself follows from radial integration
and finite propagation. Bounds for unscaled azimuthal derivatives follow
from those for the regular angular frame.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Real Set

def InteriorGrowth (M k : ℝ) (f : C(Event, ℝ)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
    |f (t,r,θ,a)| ≤ B * exp (k*t)

structure DerivativeGrowth (M k : ℝ) (U : Scalar) : Prop where
  v : InteriorGrowth M k U.v
  q : InteriorGrowth M k U.q
  b : InteriorGrowth M k U.b
  rr : InteriorGrowth M k U.rr
  rq : InteriorGrowth M k U.rq
  br : InteriorGrowth M k U.br
  dd : InteriorGrowth M k U.dd
  bp : InteriorGrowth M k U.bp

variable {M k t r θ : ℝ} {f g : C(Event, ℝ)} {U : Scalar}

theorem InteriorGrowth.increase (h : InteriorGrowth M k f) : InteriorGrowth M (k+1) f := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,fun t ht r hr θ hθ a => (hb t ht r hr θ hθ a).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hB

theorem InteriorGrowth.closed (h : InteriorGrowth M k f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 < t → ∀ r, M ≤ r → ∀ θ ∈ Icc 0 π, ∀ a,
      |f (t,r,θ,a)| ≤ B * exp (k*t) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,?_⟩
  intro t ht r hr θ hθ a
  have he : (r,θ) ∈ closure (Ioi M ×ˢ Ioo 0 π) := by
    rw [closure_prod_eq,closure_Ioi,closure_Ioo pi_pos.ne]
    exact ⟨hr,hθ⟩
  have hc : Continuous (fun x : ℝ × ℝ => |f (t,x.1,x.2,a)|) := by fun_prop
  exact le_on_closure (s := Ioi M ×ˢ Ioo 0 π)
    (fun x hx => hb t ht x.1 hx.1 x.2 hx.2 a) hc.continuousOn continuousOn_const he

theorem InteriorGrowth.unscale (h : InteriorGrowth M k f)
    (he : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, f (t,r,θ,a) = g (t,r,θ,a)/sin θ) :
    InteriorGrowth M k g := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,?_⟩
  intro t ht r hr θ hθ a
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hx := (eq_div_iff hs.ne').mp (he t ht r hr θ hθ a)
  rw [← hx,abs_mul,abs_of_pos hs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sin_le_one _)).trans (hb t ht r hr θ hθ a)

def SpatialSupport (M R₀ : ℝ) (U : Scalar) : Prop :=
  ∀ t, 0 < t → ∀ r, M < r → R₀+128*t < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.u (t,r,θ,a) = 0

theorem field_growth {R₀ : ℝ} (hM : 0 < M) (hv : InteriorGrowth M k U.v)
    (hs : SpatialSupport M R₀ U)
    (hj : ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.Jet t r θ a) :
    InteriorGrowth M (k+1) U.u := by
  obtain ⟨B,hB,hb⟩ := hv
  refine ⟨B*(|R₀|+129),by positivity,?_⟩
  intro t ht r hr θ hθ a
  rcases lt_or_ge (R₀+128*t) r with hout|hin
  · rw [hs t ht r hr hout θ hθ a,abs_zero]
    positivity
  let R := R₀+128*t+1
  have hR : R₀+128*t < R := by unfold R; linarith
  have hrR := hin.trans hR.le
  have hz := hs t ht R (hr.trans_le hrR) hR θ hθ a
  have hc : Continuous (fun y => U.v (t,y,θ,a)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => U.u (t,y,θ,a)) (f' := fun y => U.v (t,y,θ,a)) (a := r) (b := R)
    (fun y hy => (hj t ht.le y (hr.trans_le (by rw [uIcc_of_le hrR] at hy; exact hy.1))
      θ hθ a).ur) (hc.intervalIntegrable _ _)
  rw [hz,zero_sub] at hi
  have hf := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y => U.v (t,y,θ,a)) (a := r) (b := R) (C := B * exp (k*t)) (by
      intro y hy
      rw [uIoc_of_le hrR] at hy
      rw [Real.norm_eq_abs]
      exact hb t ht y (hr.trans hy.1) θ hθ a)
  rw [hi,norm_neg,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hrR)] at hf
  have hx : R-r ≤ (|R₀|+129)*exp t := by
    unfold R
    nlinarith [le_abs_self R₀,add_one_le_exp t,mul_nonneg (abs_nonneg R₀)
      (sub_nonneg.mpr (one_le_exp_iff.mpr ht.le))]
  apply hf.trans
  rw [add_mul k 1,one_mul,exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ B*exp (k*t)))
  exact le_of_eq (by ring)

end
end ExtremalKerr.Chart.Energy

