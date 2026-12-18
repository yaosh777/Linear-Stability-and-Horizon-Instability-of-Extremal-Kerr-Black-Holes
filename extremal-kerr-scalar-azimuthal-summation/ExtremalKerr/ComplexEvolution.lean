import ExtremalKerr.CauchyUniqueness
import ExtremalKerr.SourceNorm
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The real component currents for a complex classical field

Only values of the field are matched to the two real profiles. All
derivatives of the complex field below are then computed, including
the initial time derivative using its right-hand trace.
-/

namespace ExtremalKerr.Chart
noncomputable section
open Real Set Filter Topology Energy

def combine (x y : ℝ) : ℂ := x + Complex.I*y

@[simp] theorem combine_re (x y : ℝ) : (combine x y).re = x := by simp [combine]
@[simp] theorem combine_im (x y : ℝ) : (combine x y).im = y := by simp [combine]

theorem combine_injective {x y z w : ℝ} (he : combine x y = combine z w) :
    x = z ∧ y = w := by
  exact ⟨by simpa using congrArg Complex.re he,by simpa using congrArg Complex.im he⟩

theorem combine_zero {x y : ℝ} (he : combine x y = 0) : x = 0 ∧ y = 0 :=
  combine_injective (z := 0) (w := 0) (by simpa [combine] using he)

theorem combine_deriv {f g : ℝ → ℝ} {x u v : ℝ} (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
    HasDerivAt (fun z => combine (f z) (g z)) (combine u v) x :=
  hf.ofReal_comp.add (hg.ofReal_comp.const_mul Complex.I)

structure Classical (M : ℝ) (F : ExtremalKerr.Field) (U V : Scalar) : Prop where
  left : ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.Jet t r θ a
  right : ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, V.Jet t r θ a
  values : ∀ t, 0 ≤ t → ∀ r, M ≤ r → ∀ θ ∈ Icc 0 π, ∀ a, lift F t r θ a =
    combine (U.u (t,r,θ,a)) (V.u (t,r,θ,a))

variable {M t r θ a : ℝ} {F : ExtremalKerr.Field} {U V : Scalar}

theorem Classical.velocity_of_timeDiff (h : Classical M F U V) (hf : timeDiff (lift F))
    (ht : 0 ≤ t) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    T (lift F) t r θ a = combine (U.w (t,r,θ,a)) (V.w (t,r,θ,a)) := by
  have hj := combine_deriv (h.left t ht r hr θ hθ a).ut (h.right t ht r hr θ hθ a).ut
  have he : HasDerivWithinAt (fun x => lift F x r θ a)
      (combine (U.w (t,r,θ,a)) (V.w (t,r,θ,a))) (Ici t) t :=
    hj.hasDerivWithinAt.congr_of_mem
      (fun x hx => h.values x (ht.trans hx) r hr.le θ (Ioo_subset_Icc_self hθ) a) (mem_Ici.mpr le_rfl)
  have hd := (hf t r θ a).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
  exact hd.symm.trans (he.derivWithin (uniqueDiffWithinAt_Ici t))

theorem Classical.velocity (h : Classical M F U V) (hf : Homogeneous M F)
    (ht : 0 ≤ t) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    T (lift F) t r θ a = combine (U.w (t,r,θ,a)) (V.w (t,r,θ,a)) :=
  h.velocity_of_timeDiff hf.first ht hr hθ a

theorem Classical.radial (h : Classical M F U V) (ht : 0 < t) (hr : M < r)
    (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    R (lift F) t r θ a = combine (U.v (t,r,θ,a)) (V.v (t,r,θ,a)) := by
  apply HasDerivAt.deriv
  apply (combine_deriv (h.left t ht.le r hr θ hθ a).ur (h.right t ht.le r hr θ hθ a).ur).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact h.values t ht.le y (le_of_lt hy) θ (Ioo_subset_Icc_self hθ) a

theorem Classical.polar (h : Classical M F U V) (ht : 0 < t) (hr : M < r)
    (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    D (lift F) t r θ a = combine (U.q (t,r,θ,a)) (V.q (t,r,θ,a)) := by
  apply HasDerivAt.deriv
  apply (combine_deriv (h.left t ht.le r hr θ hθ a).uθ (h.right t ht.le r hr θ hθ a).uθ).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy
  exact h.values t ht.le r hr.le y (Ioo_subset_Icc_self hy) a

theorem Classical.azimuth (h : Classical M F U V) (ht : 0 < t) (hr : M < r)
    (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    P (lift F) t r θ a = combine (U.p (t,r,θ,a)) (V.p (t,r,θ,a)) := by
  apply HasDerivAt.deriv
  apply (combine_deriv (h.left t ht.le r hr θ hθ a).ua (h.right t ht.le r hr θ hθ a).ua).congr_of_eventuallyEq
  exact Eventually.of_forall (h.values t ht.le r hr.le θ (Ioo_subset_Icc_self hθ))

set_option maxHeartbeats 900000 in
theorem Classical.wave_eq (h : Classical M F U V) (hf : timeDiff (lift F))
    (ht : 0 < t) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    wave M (lift F) t r θ a = combine (U.L M (t,r,θ,a)) (V.L M (t,r,θ,a)) := by
  have hu := h.left t ht.le r hr θ hθ a
  have hv := h.right t ht.le r hr θ hθ a
  have htt : T (T (lift F)) t r θ a = combine (U.tt (t,r,θ,a)) (V.tt (t,r,θ,a)) := by
    apply HasDerivAt.deriv
    apply (combine_deriv hu.wt hv.wt).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy using h.velocity_of_timeDiff hf (le_of_lt hy) hr hθ a
  have htr : T (R (lift F)) t r θ a = combine (U.tr (t,r,θ,a)) (V.tr (t,r,θ,a)) := by
    apply HasDerivAt.deriv
    apply (combine_deriv hu.vt hv.vt).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy using h.radial hy hr hθ a
  have hrr : R (R (lift F)) t r θ a = combine (U.rr (t,r,θ,a)) (V.rr (t,r,θ,a)) := by
    apply HasDerivAt.deriv
    apply (combine_deriv hu.vr hv.vr).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy using h.radial ht hy hθ a
  have hrp : R (P (lift F)) t r θ a = combine (U.rp (t,r,θ,a)) (V.rp (t,r,θ,a)) := by
    apply HasDerivAt.deriv
    apply (combine_deriv hu.pr hv.pr).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy using h.azimuth ht hy hθ a
  have hdd : D (D (lift F)) t r θ a = combine (U.dd (t,r,θ,a)) (V.dd (t,r,θ,a)) := by
    apply HasDerivAt.deriv
    apply (combine_deriv hu.qθ hv.qθ).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy using h.polar ht hr hy a
  have hpp : P (P (lift F)) t r θ a = combine (U.pp (t,r,θ,a)) (V.pp (t,r,θ,a)) := by
    apply HasDerivAt.deriv
    apply (combine_deriv hu.pa hv.pa).congr_of_eventuallyEq
    exact Eventually.of_forall (h.azimuth ht hr hθ)
  rw [wave, htt, htr, hrr, hrp, hdd, hpp,
    h.velocity_of_timeDiff hf ht.le hr hθ, h.radial ht hr hθ, h.polar ht hr hθ]
  simp only [Scalar.L, combine]
  push_cast
  ring

theorem Classical.equation (h : Classical M F U V) (hf : Homogeneous M F)
    (ht : 0 < t) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    U.L M (t,r,θ,a) = 0 ∧ V.L M (t,r,θ,a) = 0 :=
  combine_zero ((h.wave_eq hf.first ht hr hθ a).symm.trans (hf.wave_zero t r θ a ht hr hθ))

theorem Classical.periodic (h : Classical M F U V) :
    Scalar.Periodic M U ∧ Scalar.Periodic M V := by
  have he (t) (ht : 0 < t) (r) (hr : M < r) (θ) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
      U.u (t,r,θ,a+2*π) = U.u (t,r,θ,a) ∧ V.u (t,r,θ,a+2*π) = V.u (t,r,θ,a) := by
    apply combine_injective
    rw [← h.values t ht.le r hr.le θ (Ioo_subset_Icc_self hθ),
      ← h.values t ht.le r hr.le θ (Ioo_subset_Icc_self hθ)]
    simp only [lift, AddCircle.coe_add_period]
  exact ⟨fun _ ht _ hr _ hθ a => (he _ ht _ hr _ hθ a).1,
    fun _ ht _ hr _ hθ a => (he _ ht _ hr _ hθ a).2⟩

theorem Classical.solutions (h : Classical M F U V) (hf : Homogeneous M F) :
    Scalar.Solution M U ∧ Scalar.Solution M V :=
  ⟨Scalar.solution_of_periodic h.left
    (fun _ ht _ hr _ hθ a => (h.equation hf ht hr hθ a).1) h.periodic.1,
   Scalar.solution_of_periodic h.right
    (fun _ ht _ hr _ hθ a => (h.equation hf ht hr hθ a).2) h.periodic.2⟩

end
end ExtremalKerr.Chart

