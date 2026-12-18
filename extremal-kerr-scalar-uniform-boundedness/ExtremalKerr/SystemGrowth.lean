import ExtremalKerr.SphereTrace
import ExtremalKerr.PhysicalGrowth

/-! # Growth from local differential inequalities and compact data -/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Real Set MeasureTheory Filter Topology

def Vanishing (M R₀ : ℝ) (f : C(Event,ℝ)) :=
  ∀ t, 0 < t → ∀ r, M < r → R₀+128*t < r → ∀ θ ∈ Ioo 0 π, ∀ a, f (t,r,θ,a) = 0

namespace System

variable {ι : Type} [Fintype ι] {U : ι → Scalar} {M C R₀ K L t r θ : ℝ}

def Controls (U : ι → Scalar) (M : ℝ) (f : C(Event,ℝ)) :=
  ∃ (K : ℝ) (d : C(Event,ℝ)), 0 ≤ K ∧ ∀ t, 0 < t → ∀ r, M < r →
    (∀ θ ∈ Ioo 0 π, ∀ a, HasDerivAt (fun y => f (t,y,θ,a)) (d (t,r,θ,a)) r) ∧
    Trace.Angular (fun θ a => d (t,r,θ,a)) (envelope U K t r)

variable {f : C(Event,ℝ)}

theorem Coupled.trace (h : Coupled U M C) (hM : 0 < M)
    (ht : 0 < t) (hr : M < r) (hrL : r ≤ L) (hθ : θ ∈ Ioo 0 π) (a : ℝ)
    (hz : f (t,L,θ,a) = 0) {d : C(Event,ℝ)} (hk : 0 ≤ K)
    (hd : ∀ y, M < y → HasDerivAt (fun z => f (t,z,θ,a)) (d (t,y,θ,a)) y)
    (hb : ∀ y, M < y → Trace.Angular (fun x b => d (t,y,x,b)) (envelope U K t y)) :
    |f (t,r,θ,a)| ≤ traceFactor K * ((L-M)*(2*π^2)+8*slice U M L t) := by
  have he := h.balance hM
  have ha := frozen he.ce t
  have hc : Continuous (fun y => 2*π^2+8*avg 0 (E U M) t y) :=
    continuous_const.add (ha.const_mul 8)
  have hg := close_nonneg hc (hr.trans_le hrL) (fun y hy =>
    add_nonneg (by positivity) (mul_nonneg (by norm_num) (he.nonneg t ht.le y hy.1)))
  have hi := Trace.segment (f := fun y => f (t,y,θ,a)) (d := fun y => d (t,y,θ,a))
    (by fun_prop) (by fun_prop) hc hr.le hrL (le_refl L) (factor_nonneg hk) hg
    (fun y hy => hd y (hr.trans hy.1))
    (fun y hy => h.sphere_bound hM ht (hr.trans hy.1) hk (hb y (hr.trans hy.1)) hθ a)
  rw [hz,zero_sub,abs_neg,
    intervalIntegral.integral_add intervalIntegrable_const
      ((ha.const_mul 8).intervalIntegrable M L),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hi
  exact hi

theorem length_bound (hM : 0 < M) (ht : 0 < t) (c : ℝ) :
    R₀+128*t+1-M ≤ (|R₀|+129)*exp (max 1 c*t) := by
  have ht' : t ≤ max 1 c*t := by
    simpa using (mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) c) ht.le)
  have he := (add_one_le_exp t).trans (exp_le_exp.mpr ht')
  have h1 := (one_le_exp_iff.mpr ht.le).trans (exp_le_exp.mpr ht')
  linarith [le_abs_self R₀,mul_le_mul_of_nonneg_left h1 (abs_nonneg R₀)]

theorem Coupled.pointwise (h : Coupled U M C) (hM : 0 < M)
    (hR : M ≤ R₀) (hz : Initial U M R₀) (hf : Vanishing M R₀ f)
    (hc : Controls U M f) : InteriorGrowth M (max 1 (rate M C)) f := by
  obtain ⟨k,d,hk,hd⟩ := hc
  have hp := factor_nonneg hk
  refine ⟨traceFactor k * ((|R₀|+129)*(2*π^2)+8*|slice U M R₀ 0|),by positivity,?_⟩
  intro t ht r hr θ hθ a
  let L := R₀+128*t+1
  have hL : R₀+128*t < L := by unfold L; linarith
  have hML : M < L := by linarith
  rcases le_or_gt r L with hrL|hrL
  · have he := h.trace hM ht hr hrL hθ a (hf t ht L hML hL θ hθ a) (d := d) hk
      (fun y hy => (hd t ht y hy).1 θ hθ a) (fun y hy => (hd t ht y hy).2)
    apply he.trans
    rw [mul_assoc (traceFactor k)]
    apply mul_le_mul_of_nonneg_left _ hp
    have hb := h.estimate hM hz hR ht.le hL
    have hs := (hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right 1 (rate M C)) ht.le)) (abs_nonneg _))
    have hl : L-M ≤ (|R₀|+129)*exp (max 1 (rate M C)*t) := length_bound hM ht _
    linarith only [hs,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2*π^2)]
  · rw [hf t ht r hr (hL.trans hrL) θ hθ a,abs_zero]
    positivity

end System
end
end ExtremalKerr.Chart.Energy
