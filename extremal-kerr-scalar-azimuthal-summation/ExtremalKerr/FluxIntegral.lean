import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Integrating a spatial current over a polar strip

The azimuthal interval starts at an arbitrary real angle. In particular,
vanishing of the integrals gives pointwise information for every lift
of every point of the circle.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Set Real Topology Filter MeasureTheory

variable {l u x : ℝ}

theorem mean_cont {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ}
    (h : Continuous f.uncurry) (l u : ℝ) :
    Continuous (fun x => ∫ a in l..u, f x a) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h l u

theorem mean_deriv {f g : ℝ → ℝ → ℝ} {S : Set ℝ} (hlu : l ≤ u)
    (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) (hx : S ∈ 𝓝 x)
    (h : ∀ y ∈ S, ∀ a ∈ Ioo l u, HasDerivAt (fun t => f t a) (g y a) y) :
    HasDerivAt (fun t => ∫ a in l..u, f t a) (∫ a in l..u, g x a) x := by
  let K := Icc (x-1) (x+1)
  have hk : K ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hc : IsCompact (K ×ˢ Icc l u) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hF (t : ℝ) : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  have hG : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C) (μ := volume) (a := l) (b := u)
    (inter_mem hk hx)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF x).intervalIntegrable _ _) hG.aestronglyMeasurable
  refine (hd ?_ intervalIntegrable_const ?_).2
  · rw [uIoc_of_le hlu]
    exact ae_of_all _ fun a ha y hy => hC (y,a) ⟨hy.1,Ioc_subset_Icc_self ha⟩
  · rw [uIoc_of_le hlu]
    filter_upwards [volume.ae_ne u] with a ha ha' y hy
    exact h y hy.2 a ⟨ha'.1,lt_of_le_of_ne ha'.2 ha⟩

theorem close_nonneg {f : ℝ → ℝ} (hc : Continuous f) (hl : l < u)
    (h : ∀ y ∈ Ioo l u, 0 ≤ f y) : ∀ y ∈ Icc l u, 0 ≤ f y := by
  rw [← closure_Ioo hl.ne]
  exact closure_minimal h (isClosed_le continuous_const hc)

theorem mean_rigid {f : ℝ → ℝ} (hc : Continuous f) (hl : l < u)
    (h : ∀ y ∈ Ioo l u, 0 ≤ f y) (hz : (∫ y in l..u, f y) ≤ 0) :
    ∀ y ∈ Icc l u, f y = 0 := by
  have hn := close_nonneg hc hl h
  intro y hy
  apply le_antisymm _ (hn y hy)
  by_contra! he
  exact (intervalIntegral.integral_pos hl hc.continuousOn
    (fun t ht => hn t (Ioc_subset_Icc_self ht)) ⟨y,hy,he⟩).not_ge hz

def sphere (l : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (r : ℝ) :=
  ∫ θ in (0:ℝ)..π, ∫ a in l..l+2*π, f (r,θ,a)

variable {f g : ℝ × ℝ × ℝ → ℝ}

theorem inner_cont (hf : Continuous f) (l : ℝ) :
    Continuous (fun x : ℝ × ℝ => ∫ a in l..l+2*π, f (x.1,x.2,a)) := by
  apply mean_cont
  unfold Function.uncurry
  fun_prop

theorem sphere_cont (hf : Continuous f) (l : ℝ) : Continuous (sphere l f) :=
  mean_cont (inner_cont hf l) _ _

theorem sphere_deriv (hf : Continuous f) (hg : Continuous g) {M r : ℝ} (hr : M < r)
    (h : ∀ y, M < y → ∀ θ ∈ Ioo 0 π, ∀ a, HasDerivAt (fun t => f (t,θ,a)) (g (y,θ,a)) y)
    (l : ℝ) : HasDerivAt (sphere l f) (sphere l g r) r := by
  refine mean_deriv (f := fun t θ => ∫ a in l..l+2*π, f (t,θ,a))
    (g := fun t θ => ∫ a in l..l+2*π, g (t,θ,a))
    pi_pos.le (inner_cont hf l) (inner_cont hg l) (Ioi_mem_nhds hr) ?_
  intro y hy θ hθ
  refine mean_deriv (f := fun t a => f (t,θ,a)) (g := fun t a => g (t,θ,a))
    (by linarith [pi_pos]) ?_ ?_ (Ioi_mem_nhds (show M < y from hy)) (fun z hz a _ => h z hz θ hθ a)
  all_goals unfold Function.uncurry; fun_prop

theorem slice_cont (hf : Continuous f) (l r : ℝ) :
    Continuous (fun θ => ∫ a in l..l+2*π, f (r,θ,a)) :=
  (inner_cont hf l).comp (continuous_const.prodMk continuous_id)

theorem sphere_add (hf : Continuous f) (hg : Continuous g) (l r : ℝ) :
    sphere l (f+g) r = sphere l f r + sphere l g r := by
  unfold sphere
  rw [← intervalIntegral.integral_add ((slice_cont hf l r).intervalIntegrable _ _)
    ((slice_cont hg l r).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro θ _
  exact intervalIntegral.integral_add
    ((show Continuous (fun a : ℝ => f (r,θ,a)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun a : ℝ => g (r,θ,a)) by fun_prop).intervalIntegrable _ _)

theorem polar_zero (hf : Continuous f) (hg : Continuous g) {r : ℝ}
    (h : ∀ θ ∈ Ioo 0 π, ∀ a, HasDerivAt (fun y => f (r,y,a)) (g (r,θ,a)) θ)
    (ht : ∀ a, f (r,π,a) = f (r,0,a)) (l : ℝ) : sphere l g r = 0 := by
  have hc := slice_cont hf l r
  have hd (θ) (hθ : θ ∈ Ioo 0 π) :
      HasDerivAt (fun t => ∫ a in l..l+2*π, f (r,t,a)) (∫ a in l..l+2*π, g (r,θ,a)) θ := by
    refine mean_deriv (f := fun t a => f (r,t,a)) (g := fun t a => g (r,t,a))
      (by linarith [pi_pos]) ?_ ?_ (isOpen_Ioo.mem_nhds hθ) (fun t ht a _ => h t ht a)
    all_goals unfold Function.uncurry; fun_prop
  unfold sphere
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hc.continuousOn hd
      ((slice_cont hg l r).intervalIntegrable _ _)]
  simp only [ht, sub_self]

theorem axial_zero (hf : Continuous f) (hg : Continuous g) {r : ℝ}
    (h : ∀ θ ∈ Ioo 0 π, ∀ a, HasDerivAt (fun y => f (r,θ,y)) (g (r,θ,a)) a)
    (l : ℝ) (ht : ∀ θ ∈ Ioo 0 π, f (r,θ,l+2*π) = f (r,θ,l)) : sphere l g r = 0 := by
  have hz (θ) (hθ : θ ∈ Ioo 0 π) : (∫ a in l..l+2*π, g (r,θ,a)) = 0 := by
    have hc : Continuous (fun a : ℝ => f (r,θ,a)) := by fun_prop
    have hi : Continuous (fun a : ℝ => g (r,θ,a)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [pi_pos])
      hc.continuousOn (fun a _ => h θ hθ a) (hi.intervalIntegrable _ _), ht θ hθ, sub_self]
  have he : EqOn (fun θ => ∫ a in l..l+2*π, g (r,θ,a)) (fun _ => (0:ℝ)) (uIcc 0 π) := by
    rw [uIcc_of_le pi_pos.le, ← closure_Ioo pi_pos.ne]
    exact EqOn.closure (fun θ hθ => hz θ hθ) (slice_cont hg l r) continuous_const
  exact (intervalIntegral.integral_congr he).trans (by simp)

theorem slice_nonneg {r : ℝ}
    (h : ∀ θ ∈ Ioo 0 π, ∀ a, 0 ≤ f (r,θ,a)) (l : ℝ) :
    ∀ θ ∈ Ioo 0 π, 0 ≤ ∫ a in l..l+2*π, f (r,θ,a) :=
  fun θ hθ => intervalIntegral.integral_nonneg_of_forall (by linarith [pi_pos]) (h θ hθ)

theorem sphere_nonneg (hf : Continuous f) {r : ℝ}
    (h : ∀ θ ∈ Ioo 0 π, ∀ a, 0 ≤ f (r,θ,a)) (l : ℝ) : 0 ≤ sphere l f r :=
  intervalIntegral.integral_nonneg pi_pos.le
    (close_nonneg (slice_cont hf l r) pi_pos (slice_nonneg h l))

theorem sphere_rigid (hf : Continuous f) {r : ℝ}
    (h : ∀ θ ∈ Ioo 0 π, ∀ a, 0 ≤ f (r,θ,a)) (hz : ∀ l, sphere l f r ≤ 0) :
    ∀ θ ∈ Ioo 0 π, ∀ a, f (r,θ,a) = 0 := by
  intro θ hθ a
  have he := mean_rigid (slice_cont hf a r) pi_pos (slice_nonneg h a) (hz a)
    θ (Ioo_subset_Icc_self hθ)
  have hc : Continuous (fun x : ℝ => f (r,θ,x)) := by fun_prop
  exact mean_rigid hc (by linarith [pi_pos] : a < a+2*π) (fun t _ => h θ hθ t)
    he.le a ⟨le_rfl,by linarith [pi_pos]⟩

theorem sphere_upper (hf : Continuous f) {r C : ℝ}
    (h : ∀ θ ∈ Icc 0 π, ∀ a, f (r,θ,a) ≤ C) (l : ℝ) :
    sphere l f r ≤ π * (2*π*C) := by
  have hi (θ) (hθ : θ ∈ Icc 0 π) : (∫ a in l..l+2*π, f (r,θ,a)) ≤ 2*π*C := by
    have hc : Continuous (fun a : ℝ => f (r,θ,a)) := by fun_prop
    have he := intervalIntegral.integral_mono_on (μ := volume) (by linarith [pi_pos] : l ≤ l+2*π)
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := C)) (fun a _ => h θ hθ a)
    simpa [intervalIntegral.integral_const] using he
  have he := intervalIntegral.integral_mono_on (μ := volume) pi_pos.le
    ((slice_cont hf l r).intervalIntegrable _ _) (intervalIntegrable_const (c := 2*π*C)) hi
  simpa only [intervalIntegral.integral_const, sphere, sub_zero, smul_eq_mul] using he

/-- A nondecreasing flux, nonnegative at the inner endpoint and
bounded above by a function tending to zero at infinity, vanishes. -/
theorem zero_flux {M : ℝ} {F D B : ℝ → ℝ}
    (hc : Continuous F) (hd : ∀ r, M < r → HasDerivAt F (D r) r)
    (hp : ∀ r, M < r → 0 ≤ D r) (hM : 0 ≤ F M)
    (hb : ∀ r, M < r → F r ≤ B r) (ht : Tendsto B atTop (𝓝 0)) :
    ∀ r, M < r → D r = 0 := by
  have hm : MonotoneOn F (Ici M) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici M) hc.continuousOn
    · rw [interior_Ici]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      exact fun r hr => (hd r hr).deriv.symm ▸ hp r hr
  have h (x) (hx : M < x) : F x = 0 := by
    refine le_antisymm (ge_of_tendsto ht ?_) (hM.trans (hm (le_refl M) hx.le hx.le))
    filter_upwards [eventually_ge_atTop x] with y hy
    exact (hm hx.le (hx.le.trans hy) hy).trans (hb _ (hx.trans_le hy))
  intro r hr
  have he : F =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using h x hx
  exact (hd r hr).unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he)

end
end ExtremalKerr.Chart.Energy

