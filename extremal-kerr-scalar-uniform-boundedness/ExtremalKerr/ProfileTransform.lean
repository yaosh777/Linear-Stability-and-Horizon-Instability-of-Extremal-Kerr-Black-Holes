import ExtremalKerr.StaticUniqueness
import ExtremalKerr.SpatialTransform

/-!
# Laplace transformation of continuous spatial jets

We use a common exponential rate in time, but no time-uniform bound.
An arbitrary continuous extension of each coordinate derivative off
the physical strip is allowed. All derivative identities are local.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Set Real MeasureTheory Filter Topology

abbrev Family := ℝ → C(Point, ℝ)

structure Envelope (γ : ℝ) (f : Family) : Prop where
  cont : ∀ x, Continuous (fun t => f t x)
  past : ∀ t, t ≤ 0 → ∀ x, f t x = 0
  growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 < t → ∀ x, |f t x| ≤ B * exp (γ*t)

def integrand (s : ℝ) (f : Family) (x : Point) (t : ℝ) := exp (-s*t) * f t x

variable {f g : Family} {s γ : ℝ}

theorem Envelope.dominates (h : Envelope γ f) (hs : γ < s) :
    ∃ m : ℝ → ℝ, Integrable m ∧ ∀ x t, ‖integrand s f x t‖ ≤ m t := by
  obtain ⟨B,_,hb⟩ := h.growth
  refine ⟨majorTime B γ s, majorTime_int hs, ?_⟩
  intro x t
  unfold integrand majorTime
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht), norm_mul, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (hb t ht x) (exp_pos _).le).trans
    rw [mul_left_comm, ← Real.exp_add,show -s*t+γ*t = (γ-s)*t by ring]
  · rw [indicator_of_notMem (by exact ht : t ∉ Ioi 0), h.past t (not_lt.mp ht),mul_zero,norm_zero]

theorem Envelope.integrable (h : Envelope γ f) (hs : γ < s) (x : Point) :
    Integrable (integrand s f x) := by
  obtain ⟨m,hi,hb⟩ := h.dominates hs
  have hc := h.cont x
  have ht : Continuous (integrand s f x) := by unfold integrand; fun_prop
  exact hi.mono' ht.aestronglyMeasurable (ae_of_all _ (hb x))

def Envelope.transform (h : Envelope γ f) (hs : γ < s) : C(Point, ℝ) where
  toFun x := ∫ t, integrand s f x t
  continuous_toFun := by
    obtain ⟨m,hi,hb⟩ := h.dominates hs
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_integral_filter_of_dominated_convergence m
    · exact Eventually.of_forall (fun y => (h.integrable hs y).aestronglyMeasurable)
    · exact Eventually.of_forall (fun y => ae_of_all _ (hb y))
    · exact hi
    · exact ae_of_all _ fun t => (show Continuous (fun y => integrand s f y t)
        by unfold integrand; fun_prop).continuousAt

theorem Envelope.derivative (h : Envelope γ f) (k : Envelope γ g) (hs : γ < s)
    (c : ℝ → Point) {x : ℝ} {S : Set ℝ} (hx : S ∈ 𝓝 x)
    (hd : ∀ y ∈ S, ∀ t, HasDerivAt (fun w => f t (c w)) (g t (c y)) y) :
    HasDerivAt (fun w => h.transform hs (c w)) (k.transform hs (c x)) x := by
  obtain ⟨m,hi,hb⟩ := k.dominates hs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y => integrand s f (c y)) (F' := fun y => integrand s g (c y)) (bound := m)
    hx (Eventually.of_forall (fun y => (h.integrable hs (c y)).aestronglyMeasurable))
    (h.integrable hs (c x)) (k.integrable hs (c x)).aestronglyMeasurable
    (ae_of_all _ fun t y _ => hb (c y) t) hi
    (ae_of_all _ fun t y hy => (hd y hy t).const_mul (exp (-s*t)))).2

theorem Envelope.quotient (h : Envelope γ f) (k : Envelope γ g) (hs : γ < s)
    (x : Point) (d : ℝ) (he : ∀ t, f t x = g t x / d) :
    h.transform hs x = k.transform hs x / d := by
  change (∫ t, integrand s f x t) = (∫ t, integrand s g x t) / d
  simp only [integrand, he, ← mul_div_assoc, integral_div]

theorem Envelope.equal (h : Envelope γ f) (hs : γ < s)
    (x y : Point) (he : ∀ t, f t x = f t y) :
    h.transform hs x = h.transform hs y := by
  change (∫ t, integrand s f x t) = (∫ t, integrand s f y t)
  simp only [integrand, he]

structure Evolution (M γ : ℝ) (U : ℝ → Profile) : Prop where
  jet : ∀ t r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, (U t).Jet r θ a
  u : Envelope γ (fun t => (U t).u)
  v : Envelope γ (fun t => (U t).v)
  q : Envelope γ (fun t => (U t).q)
  p : Envelope γ (fun t => (U t).p)
  rr : Envelope γ (fun t => (U t).rr)
  rq : Envelope γ (fun t => (U t).rq)
  rp : Envelope γ (fun t => (U t).rp)
  dd : Envelope γ (fun t => (U t).dd)
  pp : Envelope γ (fun t => (U t).pp)
  b : Envelope γ (fun t => (U t).b)
  br : Envelope γ (fun t => (U t).br)
  bp : Envelope γ (fun t => (U t).bp)

variable {M r θ : ℝ} {U : ℝ → Profile}

def Evolution.transform (h : Evolution M γ U) (hs : γ < s) : Profile where
  u := h.u.transform hs
  v := h.v.transform hs
  q := h.q.transform hs
  p := h.p.transform hs
  rr := h.rr.transform hs
  rq := h.rq.transform hs
  rp := h.rp.transform hs
  dd := h.dd.transform hs
  pp := h.pp.transform hs
  b := h.b.transform hs
  br := h.br.transform hs
  bp := h.bp.transform hs

theorem Evolution.transformed_jet (h : Evolution M γ U) (hs : γ < s)
    (hr : M < r) (ht : θ ∈ Ioo 0 π) (a : ℝ) : (h.transform hs).Jet r θ a := by
  exact ⟨
    h.u.derivative h.v hs (fun y => (y,θ,a)) (Ioi_mem_nhds hr)
      (fun y hy t => (h.jet t y hy θ ht a).ur),
    h.u.derivative h.q hs (fun y => (r,y,a)) (isOpen_Ioo.mem_nhds ht)
      (fun y hy t => (h.jet t r hr y hy a).uθ),
    h.u.derivative h.p hs (fun y => (r,θ,y)) (univ_mem (f := 𝓝 a))
      (fun y _ t => (h.jet t r hr θ ht y).ua),
    h.v.derivative h.rr hs (fun y => (y,θ,a)) (Ioi_mem_nhds hr)
      (fun y hy t => (h.jet t y hy θ ht a).vr),
    h.v.derivative h.rq hs (fun y => (r,y,a)) (isOpen_Ioo.mem_nhds ht)
      (fun y hy t => (h.jet t r hr y hy a).vθ),
    h.v.derivative h.rp hs (fun y => (r,θ,y)) (univ_mem (f := 𝓝 a))
      (fun y _ t => (h.jet t r hr θ ht y).va),
    h.q.derivative h.rq hs (fun y => (y,θ,a)) (Ioi_mem_nhds hr)
      (fun y hy t => (h.jet t y hy θ ht a).qr),
    h.q.derivative h.dd hs (fun y => (r,y,a)) (isOpen_Ioo.mem_nhds ht)
      (fun y hy t => (h.jet t r hr y hy a).qθ),
    h.p.derivative h.rp hs (fun y => (y,θ,a)) (Ioi_mem_nhds hr)
      (fun y hy t => (h.jet t y hy θ ht a).pr),
    h.p.derivative h.pp hs (fun y => (r,θ,y)) (univ_mem (f := 𝓝 a))
      (fun y _ t => (h.jet t r hr θ ht y).pa),
    h.b.derivative h.br hs (fun y => (y,θ,a)) (Ioi_mem_nhds hr)
      (fun y hy t => (h.jet t y hy θ ht a).br),
    h.b.derivative h.bp hs (fun y => (r,θ,y)) (univ_mem (f := 𝓝 a))
      (fun y _ t => (h.jet t r hr θ ht y).ba),
    h.b.quotient h.p hs (r,θ,a) (sin θ) (fun t => (h.jet t r hr θ ht a).bval),
    h.br.quotient h.rp hs (r,θ,a) (sin θ) (fun t => (h.jet t r hr θ ht a).brval),
    h.bp.quotient h.pp hs (r,θ,a) (sin θ) (fun t => (h.jet t r hr θ ht a).bpval)⟩

end
end ExtremalKerr.Chart.Energy

