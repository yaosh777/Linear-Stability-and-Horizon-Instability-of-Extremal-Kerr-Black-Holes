import ExtremalKerr.TimeBalance
import ExtremalKerr.ConeWindow

/-! # Energy balance after angular integration -/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Set Real MeasureTheory

variable {f g : Point → ℝ}

theorem sphere_scale (f : Point → ℝ) (l r c : ℝ) :
    sphere l (fun x => c*f x) r = c * sphere l f r := by
  simp only [sphere,intervalIntegral.integral_const_mul]

theorem sphere_mono (hf : Continuous f) (hg : Continuous g) {r : ℝ}
    (h : ∀ θ ∈ Ioo 0 π, ∀ a, f (r,θ,a) ≤ g (r,θ,a)) (l : ℝ) :
    sphere l f r ≤ sphere l g r := by
  have hn : 0 ≤ sphere l (g-f) r :=
    sphere_nonneg (hg.sub hf) (fun θ ht a => sub_nonneg.mpr (h θ ht a)) l
  have he := sphere_add (hg.sub hf) hf l r
  rw [sub_add_cancel] at he
  rw [he]
  exact le_add_of_nonneg_left hn

def avg (l : ℝ) (F : Event → ℝ) (t r : ℝ) := sphere l (fun x => F (t,x)) r

variable {F G : Event → ℝ} {t r M : ℝ}

theorem onSlice (h : Continuous F) (t : ℝ) : Continuous (fun x => F (t,x)) := by fun_prop

theorem avg_cont (h : Continuous F) (l : ℝ) : Continuous (avg l F).uncurry := by
  refine mean_cont (f := fun x : ℝ × ℝ =>
    fun θ => ∫ a in l..l+2*π, F (x.1,x.2,θ,a)) ?_ _ _
  refine mean_cont (f := fun y : (ℝ × ℝ) × ℝ => fun a => F (y.1.1,y.1.2,y.2,a)) ?_ _ _
  unfold Function.uncurry
  fun_prop

theorem avg_time (hf : Continuous F) (hg : Continuous G) (ht : 0 < t)
    (h : ∀ y, 0 < y → ∀ θ ∈ Ioo 0 π, ∀ a,
      HasDerivAt (fun z => F (z,r,θ,a)) (G (y,r,θ,a)) y) (l : ℝ) :
    HasDerivAt (fun z => avg l F z r) (avg l G t r) t :=
  sphere_deriv (f := fun x => F (x.1,r,x.2)) (g := fun x => G (x.1,r,x.2))
    (by fun_prop) (by fun_prop) ht h l

namespace Scalar

structure Solution (M : ℝ) (U : Scalar) : Prop where
  smooth : ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.Jet t r θ a
  equation : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.L M (t,r,θ,a) = 0
  periodic : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
    U.H M (t,r,θ,a+2*π) = U.H M (t,r,θ,a)

variable {U : Scalar} {θ a : ℝ}

theorem Solution.axis_relation (h : Solution M U) (ht : 0 ≤ t) (hr : M ≤ r)
    (hθ : θ ∈ Ioo 0 π) (a : ℝ) : U.p (t,r,θ,a) = sin θ * U.b (t,r,θ,a) := by
  have he : EqOn (fun y => U.p (t,y,θ,a)) (fun y => sin θ * U.b (t,y,θ,a)) (Ioi M) := by
    intro y hy
    change U.p (t,y,θ,a) = sin θ * U.b (t,y,θ,a)
    rw [(h.smooth t ht y hy θ hθ a).bval, mul_div_cancel₀ _
      (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne']
  exact he.closure (by fun_prop) (by fun_prop) (by rwa [closure_Ioi] : r ∈ _)

theorem Solution.positive (h : Solution M U) (hM : 0 < M) (ht : 0 ≤ t) (hr : M < r)
    (θ : ℝ) (hθ : θ ∈ Ioo 0 π) (a : ℝ) : 0 ≤ U.E M (t,r,θ,a) :=
  mul_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    (energy_nonneg hM hr.le (h.axis_relation ht hr.le hθ a))

theorem Solution.speed (h : Solution M U) (hM : 0 < M) (ht : 0 < t) (hr : M < r)
    (l : ℝ) : |avg l (U.F M) t r| ≤ 128 * avg l (U.E M) t r := by
  have he := onSlice (U.continuous_E M) t
  have hf := onSlice (U.continuous_F M) t
  have hh (θ) (hθ : θ ∈ Ioo 0 π) (a) :
      |U.F M (t,r,θ,a)| ≤ 128 * U.E M (t,r,θ,a) := by
    simp only [F,E,abs_mul,abs_of_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
    rw [mul_left_comm (128:ℝ)]
    exact mul_le_mul_of_nonneg_left (flow_bound hM hr.le
      (h.axis_relation ht.le hr.le hθ a)) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  apply abs_le.mpr
  constructor
  · have hl := sphere_mono (he.const_mul (-128)) hf (r := r)
      (fun θ hθ a => by simpa only [neg_mul] using (abs_le.mp (hh θ hθ a)).1) l
    rw [sphere_scale,neg_mul] at hl
    exact hl
  · have hu := sphere_mono hf (he.const_mul 128) (r := r)
      (fun θ hθ a => (abs_le.mp (hh θ hθ a)).2) l
    rw [sphere_scale] at hu
    exact hu

theorem Solution.growth (h : Solution M U) (hM : 0 < M) (ht : 0 < t) (hr : M < r)
    (l : ℝ) : avg l (U.dE M) t r ≤ avg l (U.dF M) t r + 64/M * avg l (U.E M) t r := by
  have he := onSlice (U.continuous_E M) t
  have hf := onSlice (U.continuous_dF M) t
  have hg := onSlice U.continuous_dG t
  have hh := onSlice (U.continuous_dH M) t
  have hG := polar_zero (onSlice U.continuous_G t) hg (r := r)
    (fun θ hθ a => (h.smooth t ht.le r hr θ hθ a).polar)
    (fun a => by simp [G]) l
  have hH := axial_zero (onSlice (U.continuous_H M) t) hh (r := r)
    (fun θ hθ a => (h.smooth t ht.le r hr θ hθ a).axial M) l
    (fun θ hθ => h.periodic t ht r hr θ hθ l)
  have hc := ((hf.add hg).add hh)
  have ha := he.const_mul (64/M)
  have hb := sphere_mono (onSlice (U.continuous_dE M) t) (hc.add ha) (r := r) (by
    intro θ hθ a
    have hi := (h.smooth t ht.le r hr θ hθ a).identity M hθ
    rw [h.equation t ht r hr θ hθ a, mul_zero] at hi
    have hn := mul_le_mul_of_nonneg_left (bulk_bound (T := U.w (t,r,θ,a))
      (v := U.v (t,r,θ,a)) (q := U.q (t,r,θ,a)) hM hr.le (h.axis_relation ht.le hr.le hθ a))
      (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    simp only [Pi.add_apply, E]
    linarith only [hi,hn]) l
  rw [sphere_add hc ha, sphere_add (hf.add hg) hh, sphere_add hf hg, hG, hH, add_zero,
    add_zero, sphere_scale] at hb
  exact hb

theorem Solution.balance (h : Solution M U) (hM : 0 < M) (l : ℝ) :
    Balance M (64/M) (avg l (U.E M)) (avg l (U.F M)) (avg l (U.dE M)) (avg l (U.dF M)) := by
  refine ⟨avg_cont (U.continuous_E M) l,avg_cont (U.continuous_F M) l,
    avg_cont (U.continuous_dE M) l,avg_cont (U.continuous_dF M) l,?_,?_,?_,?_,
    fun _ ht _ hr => h.speed hM ht hr l,fun _ ht _ hr => h.growth hM ht hr l⟩
  · intro t ht r hr
    exact avg_time (U.continuous_E M) (U.continuous_dE M) ht
      (fun y hy θ hθ a => (h.smooth y hy.le r hr θ hθ a).time M) l
  · intro t ht r hr
    exact sphere_deriv (onSlice (U.continuous_F M) t) (onSlice (U.continuous_dF M) t) hr
      (fun y hy θ hθ a => (h.smooth t ht.le y hy θ hθ a).radial M) l
  · intro t ht
    exact sphere_nonneg (onSlice (U.continuous_F M) t) (r := M)
      (fun θ hθ a => mul_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
        (flow_horizon (h.axis_relation ht.le le_rfl hθ a))) l
  · intro t ht r hr
    exact sphere_nonneg (onSlice (U.continuous_E M) t) (h.positive hM ht hr) l

end Scalar
end
end ExtremalKerr.Chart.Energy

