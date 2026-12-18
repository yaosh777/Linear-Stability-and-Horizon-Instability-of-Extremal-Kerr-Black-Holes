import ExtremalKerr.TraceIntegral
import ExtremalKerr.CoupledEnergy

/-!
# Estimating a pointwise value by the energy of differentiated fields

There are two polar derivatives and one azimuthal derivative, including
the mixed derivatives. The hypotheses involve local comparisons only.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Set Real MeasureTheory

namespace Trace

def Orbit (f g : ℝ → ℝ) : Prop :=
  Function.Periodic f (2*π) ∧ ∃ d : ℝ → ℝ, Continuous d ∧
    (∀ a, HasDerivAt f (d a) a) ∧ ∀ a, |f a| ≤ g a ∧ |d a| ≤ g a

theorem Orbit.bound {f g : ℝ → ℝ} (h : Orbit f g) (hg : Continuous g) (a : ℝ) :
    |f a| ≤ 3 * ∫ x in (0:ℝ)..2*π, g x := by
  obtain ⟨hp,d,hd,hf,he⟩ := h
  exact circle (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt) hd hg hp hf he a

def Angular (f g : ℝ → ℝ → ℝ) : Prop :=
  ∃ d e : ℝ → ℝ → ℝ,
    (∀ a, Continuous (fun x => f x a) ∧ Continuous (fun x => d x a) ∧
      Continuous (fun x => e x a)) ∧
    (∀ x ∈ Ioo 0 π, ∀ a, HasDerivAt (fun y => f y a) (d x a) x ∧
      HasDerivAt (fun y => d y a) (e x a) x) ∧
    (∀ x ∈ Ioo 0 π, Orbit (f x) (g x) ∧ Orbit (d x) (g x) ∧ Orbit (e x) (g x))

theorem Angular.bound {f g : ℝ → ℝ → ℝ} (h : Angular f g) (hg : Continuous g.uncurry)
    {θ : ℝ} (hθ : θ ∈ Icc 0 π) (a : ℝ) :
    |f θ a| ≤ (3*polarConstant) *
      (∫ x in (0:ℝ)..π, ∫ b in (0:ℝ)..2*π, sin x * g x b) := by
  obtain ⟨d,e,hc,hd,ho⟩ := h
  have hh := polar (hc a).1 (hc a).2.1 (hc a).2.2
    ((mean_cont hg 0 (2*π)).const_mul 3)
    (fun x hx => (hd x hx a).1) (fun x hx => (hd x hx a).2)
    (fun x hx => ⟨(ho x hx).1.bound (frozen hg x) a,
      (ho x hx).2.1.bound (frozen hg x) a,(ho x hx).2.2.bound (frozen hg x) a⟩) hθ
  simp only [intervalIntegral.integral_const_mul]
  simp only [mul_left_comm (sin _) (3:ℝ),intervalIntegral.integral_const_mul] at hh
  linarith only [hh]

end Trace

namespace System
open Trace

variable {ι : Type} [Fintype ι] (U : ι → Scalar)

def squares (x : Event) :=
  ∑ i, size x.2.1 ((U i).w x) ((U i).v x) ((U i).q x) ((U i).b x)

@[fun_prop] theorem contSq : Continuous (squares U) := by unfold squares size; fun_prop

def envelope (K t r θ a : ℝ) := K * (1+squares U (t,r,θ,a))

def traceFactor (K : ℝ) := 3*polarConstant*K

theorem factor_nonneg {K : ℝ} (hk : 0 ≤ K) : 0 ≤ traceFactor K := by
  unfold traceFactor polarConstant
  positivity

variable {U} {M C K t r θ : ℝ}

theorem Coupled.control (h : Coupled U M C) (hM : 0 < M) (ht : 0 ≤ t) (hr : M ≤ r)
    (hθ : θ ∈ Ioo 0 π) (a : ℝ) : sin θ*squares U (t,r,θ,a) ≤ 8*E U M (t,r,θ,a) := by
  unfold squares E
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Scalar.E]
  rw [mul_left_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left (energy_control hM hr (h.axis i ht hr hθ a))
    (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le

theorem Coupled.sphere_bound (h : Coupled U M C) (hM : 0 < M) (ht : 0 < t)
    (hr : M < r) (hk : 0 ≤ K) {f : ℝ → ℝ → ℝ}
    (hf : Angular f (envelope U K t r)) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    |f θ a| ≤ traceFactor K * (2*π^2 + 8*avg 0 (E U M) t r) := by
  let G := fun p : Point => sin p.2.1 * envelope U K t p.1 p.2.1 p.2.2
  have hg : Continuous G := by unfold G envelope; fun_prop
  have hb := hf.bound (by unfold Function.uncurry envelope; fun_prop)
    (Ioo_subset_Icc_self hθ) a
  have hh : |f θ a| ≤ 3*polarConstant * sphere 0 G r := by
    simpa only [sphere,G,zero_add] using hb
  have he := onSlice (contE U M) t
  have hc : Continuous (fun _ : Point => (1:ℝ)) := continuous_const
  have hm := sphere_mono hg ((hc.add (he.const_mul 8)).const_mul K) (r := r) (by
    intro x hx b
    simp only [G,envelope,Pi.add_apply]
    rw [mul_left_comm (sin x) K]
    apply mul_le_mul_of_nonneg_left _ hk
    rw [mul_add,mul_one]
    exact add_le_add (sin_le_one x) (h.control hM ht.le hr.le hx b)) 0
  have hi : sphere 0 (fun _ => 1) r = 2*π^2 := by
    simp [sphere]
    ring
  rw [sphere_scale,sphere_add hc (he.const_mul 8),hi,sphere_scale] at hm
  rw [traceFactor,mul_assoc (3*polarConstant)]
  apply hh.trans
  exact mul_le_mul_of_nonneg_left hm (by unfold polarConstant; positivity)

end System
end
end ExtremalKerr.Chart.Energy
