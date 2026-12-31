import ExtremalKerr.SliceEnergy

/-!
# Nondegenerate energy for a finite family of differentiated fields

No angular decomposition occurs. The inhomogeneities may couple all
the fields. They are estimated before integration, since the expression
for the angular Laplacian separately contains singular polar factors.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Real Set

variable {M r θ w v p q b : ℝ}

theorem source_cost (hM : 0 < M) (hr : M ≤ r) (hp : p = sin θ * b)
    (z : ℝ) :
    r^2 * (bulk M r w v - 2*(2*w-v)*z - (64/M+40)*energy M r θ w v q p b) ≤ z^2 := by
  have he : r^2 * (2*w-v)^2 ≤ 40 * energy M r θ w v q p b := by
    have hc := energy_control (T := w) (v := v) (q := q) hM hr hp
    unfold size at hc
    linarith only [hc, sq_nonneg (r*(w+2*v)), sq_nonneg q,sq_nonneg b]
  have hd := bulk_bound (T := w) (v := v) (q := q) hM hr hp
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r),
    mul_le_mul_of_nonneg_left hd (sq_nonneg r),sq_nonneg (z+r^2*(2*w-v))]

theorem Scalar.Jet.forced {U : Scalar} {t a : ℝ} (hj : U.Jet t r θ a)
    (hM : 0 < M) (hr : M < r) (hθ : θ ∈ Ioo 0 π) :
    r^2 * (U.dE M (t,r,θ,a) - (U.dF M (t,r,θ,a)+U.dG (t,r,θ,a)+U.dH M (t,r,θ,a)) -
      (64/M+40)*U.E M (t,r,θ,a)) ≤ sin θ * U.L M (t,r,θ,a)^2 := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hp : U.p (t,r,θ,a) = sin θ * U.b (t,r,θ,a) := by
    rw [hj.bval,mul_div_cancel₀ _ hs.ne']
  have hb := source_cost (w := U.w (t,r,θ,a)) (v := U.v (t,r,θ,a))
    (q := U.q (t,r,θ,a)) hM hr.le hp (U.L M (t,r,θ,a))
  unfold E
  linarith only [mul_le_mul_of_nonneg_left hb hs.le,
    congrArg (fun z : ℝ => r^2*z) (hj.identity M hθ)]

namespace System
variable {ι : Type} [Fintype ι] (U : ι → Scalar)

def E (M : ℝ) (x : Event) := ∑ i, (U i).E M x
def F (M : ℝ) (x : Event) := ∑ i, (U i).F M x
def G (x : Event) := ∑ i, (U i).G x
def H (M : ℝ) (x : Event) := ∑ i, (U i).H M x
def Et (M : ℝ) (x : Event) := ∑ i, (U i).dE M x
def Fr (M : ℝ) (x : Event) := ∑ i, (U i).dF M x
def Gθ (x : Event) := ∑ i, (U i).dG x
def Ha (M : ℝ) (x : Event) := ∑ i, (U i).dH M x

@[fun_prop] theorem contE (M : ℝ) : Continuous (E U M) := by unfold E; fun_prop
@[fun_prop] theorem contF (M : ℝ) : Continuous (F U M) := by unfold F; fun_prop
@[fun_prop] theorem contG : Continuous (G U) := by unfold G; fun_prop
@[fun_prop] theorem contH (M : ℝ) : Continuous (H U M) := by unfold H; fun_prop
@[fun_prop] theorem contEt (M : ℝ) : Continuous (Et U M) := by unfold Et; fun_prop
@[fun_prop] theorem contFr (M : ℝ) : Continuous (Fr U M) := by unfold Fr; fun_prop
@[fun_prop] theorem contGθ : Continuous (Gθ U) := by unfold Gθ; fun_prop
@[fun_prop] theorem contHa (M : ℝ) : Continuous (Ha U M) := by unfold Ha; fun_prop

def rate (M C : ℝ) := 64/M+40+C

structure Coupled (M C : ℝ) : Prop where
  smooth : ∀ i t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, (U i).Jet t r θ a
  periodic : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
    H U M (t,r,θ,a+2*π) = H U M (t,r,θ,a)
  residual : ∀ t, 0 < t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
    sin θ * (∑ i, (U i).L M (t,r,θ,a)^2) ≤ r^2*C*E U M (t,r,θ,a)

variable {U} {t C : ℝ}

theorem Coupled.differential (h : Coupled U M C) (hM : 0 < M)
    (ht : 0 < t) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    Et U M (t,r,θ,a) ≤ Fr U M (t,r,θ,a)+Gθ U (t,r,θ,a)+Ha U M (t,r,θ,a)
      + rate M C * E U M (t,r,θ,a) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (h.smooth i t ht.le r hr θ hθ a).forced hM hr hθ)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib] at hh
  have he := hh.trans (h.residual t ht r hr θ hθ a)
  apply le_of_mul_le_mul_left _ (pow_pos (hM.trans hr) 2)
  unfold rate Et Fr Gθ Ha E
  unfold E at he
  linarith only [he]

theorem Coupled.axis (h : Coupled U M C) (i : ι) (ht : 0 ≤ t) (hr : M ≤ r)
    (hθ : θ ∈ Ioo 0 π) (a : ℝ) : (U i).p (t,r,θ,a) = sin θ * (U i).b (t,r,θ,a) := by
  have he : EqOn (fun y => (U i).p (t,y,θ,a)) (fun y => sin θ * (U i).b (t,y,θ,a))
      (Ioi M) := by
    intro y hy
    change (U i).p (t,y,θ,a) = sin θ * (U i).b (t,y,θ,a)
    rw [(h.smooth i t ht y hy θ hθ a).bval, mul_div_cancel₀ _
      (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne']
  exact he.closure (by fun_prop) (by fun_prop) (by rwa [closure_Ioi] : r ∈ _)

theorem Coupled.positive (h : Coupled U M C) (hM : 0 < M)
    (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    0 ≤ E U M (t,r,θ,a) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    (energy_nonneg hM hr (h.axis i ht hr hθ a))

theorem Coupled.speed (h : Coupled U M C) (hM : 0 < M)
    (ht : 0 < t) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    |F U M (t,r,θ,a)| ≤ 128 * E U M (t,r,θ,a) := by
  unfold E F
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [Scalar.F,Scalar.E,abs_mul,abs_of_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
  rw [mul_left_comm (128:ℝ)]
  exact mul_le_mul_of_nonneg_left (flow_bound hM hr.le
    (h.axis i ht.le hr.le hθ a)) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le

end System
end
end ExtremalKerr.Chart.Energy
