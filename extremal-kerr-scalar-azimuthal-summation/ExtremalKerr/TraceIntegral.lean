import ExtremalKerr.FluxIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Field.Periodic

/-!
# One-dimensional estimates for traces on an angular strip

The polar estimate uses a second derivative with the spherical
measure. It has the same constant at both poles and in the interior.
-/

namespace ExtremalKerr.Chart.Energy.Trace
noncomputable section
open Set Real MeasureTheory

variable {f d g : ℝ → ℝ} {l u a b K : ℝ}

theorem segment (hf : Continuous f) (hd : Continuous d) (hg : Continuous g)
    (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) (hk : 0 ≤ K)
    (hg₀ : ∀ x ∈ Icc l u, 0 ≤ g x)
    (h : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (he : ∀ x ∈ Ioo a b, |d x| ≤ K*g x) :
    |f b-f a| ≤ K * ∫ x in l..u, g x := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn h
    (hd.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hab
    (hd.abs.intervalIntegrable a b) ((hg.const_mul K).intervalIntegrable a b) he
  rw [intervalIntegral.integral_const_mul] at hi
  apply hi.trans
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha hab hb
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hg₀ x (Ioc_subset_Icc_self hx))
    (hg.intervalIntegrable _ _)) hk

theorem circle (hf : Continuous f) (hd : Continuous d) (hg : Continuous g)
    (hp : Function.Periodic f (2*π)) (h : ∀ x, HasDerivAt f (d x) x)
    (he : ∀ x, |f x| ≤ g x ∧ |d x| ≤ g x) (a : ℝ) :
    |f a| ≤ 3 * ∫ x in (0:ℝ)..2*π, g x := by
  have hπ : 1 ≤ 2*π := by
    have hx := Real.sin_le (show (0:ℝ) ≤ π/2 by positivity)
    rw [sin_pi_div_two] at hx
    linarith
  have hg₀ (x) (_ : x ∈ Icc 0 (2*π)) : 0 ≤ g x := (abs_nonneg _).trans (he x).1
  have ha := segment (f := fun x => (1-x)*f x) (d := fun x => -f x+(1-x)*d x)
    (by fun_prop) (by fun_prop) hg (le_refl 0) zero_le_one hπ
    (by norm_num : (0:ℝ) ≤ 2) hg₀ (by
      intro x _
      convert ((hasDerivAt_id' x).const_sub (1:ℝ)).mul (h x) using 1
      simp) (by
      intro x hx
      apply (abs_add_le _ _).trans
      rw [abs_neg,abs_mul,abs_of_pos (sub_pos.mpr hx.2)]
      have hv := mul_le_of_le_one_left (abs_nonneg (d x)) (sub_le_self _ hx.1.le)
      linarith [(he x).1,(he x).2])
  simp only [sub_self,zero_mul,sub_zero,one_mul,zero_sub,abs_neg] at ha
  obtain ⟨y,hy,ey⟩ := hp.exists_mem_Ico₀ (by positivity) a
  have hb := segment hf hd hg (le_refl 0) hy.1 hy.2.le zero_le_one hg₀
    (fun x _ => h x) (fun x _ => by simpa only [one_mul] using (he x).2)
  rw [ey]
  linarith [abs_sub_abs_le_abs_sub (f y) (f 0)]

theorem center (hf : Continuous f) (hd : Continuous d) (hg : Continuous g)
    (h : ∀ x ∈ Ioo 0 π, HasDerivAt f (d x) x)
    (he : ∀ x ∈ Ioo 0 π, |f x| ≤ g x ∧ |d x| ≤ g x) :
    |f (π/2)| ≤ 3 * ∫ x in (0:ℝ)..π, sin x * g x := by
  have hg₀ := close_nonneg hg pi_pos (fun x hx => (abs_nonneg _).trans (he x hx).1)
  have hn (x) (hx : x ∈ Icc 0 π) : 0 ≤ sin x*g x :=
    mul_nonneg (sin_nonneg_of_mem_Icc hx) (hg₀ x hx)
  have ht : π/2 ≤ π := by linarith [pi_pos]
  have hb := segment (f := fun x => (sin x)^2 * f x)
    (d := fun x => 2*sin x*cos x*f x+(sin x)^2*d x) (by fun_prop) (by fun_prop)
    (by fun_prop : Continuous (fun x => sin x*g x)) (le_refl 0) (by positivity) ht
    (by norm_num : (0:ℝ) ≤ 3) hn (by
      intro x hx
      convert ((Real.hasDerivAt_sin x).pow 2).mul (h x ⟨hx.1,hx.2.trans_le ht⟩) using 1
      simp) (by
      intro x hx
      have hx' : x ∈ Ioo 0 π := ⟨hx.1,hx.2.trans_le ht⟩
      have hs := sin_pos_of_pos_of_lt_pi hx'.1 hx'.2
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_pow,abs_of_pos hs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hf' := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg (f x)) (abs_cos_le_one x)).trans (he x hx').1)
        hs.le
      have hd' := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg (d x)) (sin_le_one x)).trans (he x hx').2)
        hs.le
      linarith only [hf',hd'])
  simpa using hb

theorem near_north {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ π/2) :
    |x-y| ≤ π/2 * sin x := by
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  have hi := Real.mul_le_sin (hy.trans hyx) hx
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hi
  linarith

theorem near_south {x y : ℝ} (hy : y ≤ π) (hyx : x ≤ y) (hx : π/2 ≤ x) :
    |x-y| ≤ π/2 * sin x := by
  have h := near_north (sub_nonneg.mpr hy) (sub_le_sub_left hyx π)
    (by linarith : π-x ≤ π/2)
  rw [sin_pi_sub,show π-x-(π-y) = -(x-y) by ring,abs_neg] at h
  exact h

def polarConstant := 3 + 3*π/2 + π/2

theorem polar {e : ℝ → ℝ} (hf : Continuous f) (hd : Continuous d)
    (he : Continuous e) (hg : Continuous g)
    (h : ∀ x ∈ Ioo 0 π, HasDerivAt f (d x) x)
    (h' : ∀ x ∈ Ioo 0 π, HasDerivAt d (e x) x)
    (hs : ∀ x ∈ Ioo 0 π, |f x| ≤ g x ∧ |d x| ≤ g x ∧ |e x| ≤ g x)
    {y : ℝ} (hy : y ∈ Icc 0 π) :
    |f y| ≤ polarConstant * ∫ x in (0:ℝ)..π, sin x * g x := by
  have ha := center hf hd hg h (fun x hx => ⟨(hs x hx).1,(hs x hx).2.1⟩)
  have hb := center hd he hg h' (fun x hx => (hs x hx).2)
  let F := fun x => f x-(x-y)*d x
  let D := fun x => -((x-y)*e x)
  have hF : Continuous F := by unfold F; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have derivF (x) (hx : x ∈ Ioo 0 π) : HasDerivAt F (D x) x := by
    convert (h x hx).sub (((hasDerivAt_id' x).sub_const y).mul (h' x hx)) using 1
    unfold D
    ring
  have hg₀ := close_nonneg hg pi_pos (fun x hx => (abs_nonneg _).trans (hs x hx).1)
  have hn (x) (hx : x ∈ Icc 0 π) : 0 ≤ sin x*g x :=
    mul_nonneg (sin_nonneg_of_mem_Icc hx) (hg₀ x hx)
  have hk (x) (hx : x ∈ Ioo 0 π) (hx' : |x-y| ≤ π/2*sin x) :
      |D x| ≤ π/2*(sin x*g x) := by
    rw [show D x = -((x-y)*e x) from rfl, abs_neg,abs_mul,← mul_assoc]
    exact mul_le_mul hx' (hs x hx).2.2 (abs_nonneg _) ((abs_nonneg _).trans hx')
  have h0 : 0 ≤ π/2 := by positivity
  have h1 : π/2 ≤ π := by linarith [pi_pos]
  have hc : Continuous (fun x => sin x*g x) := by fun_prop
  have ht : |F y - F (π/2)| ≤ π/2 * ∫ x in (0:ℝ)..π, sin x*g x := by
    rcases le_total y (π/2) with hle|hge
    · rw [abs_sub_comm]
      have hin := Ioo_subset_Ioo hy.1 h1
      exact segment hF hD hc hy.1 hle h1 h0 hn
        (fun x hx => derivF x (hin hx))
        (fun x hx => hk x (hin hx) (near_north hy.1 hx.1.le hx.2.le))
    · have hin := Ioo_subset_Ioo h0 hy.2
      exact segment hF hD hc h0 hge hy.2 h0 hn
        (fun x hx => derivF x (hin hx))
        (fun x hx => hk x (hin hx) (near_south hy.2 hx.2.le hx.1.le))
  have hw := abs_sub_abs_le_abs_sub (F y) (F (π/2))
  have hz : |π/2-y| ≤ π/2 := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
  have hu := abs_sub (f (π/2)) ((π/2-y)*d (π/2))
  rw [abs_mul] at hu
  have hd' := mul_le_mul hz hb (abs_nonneg _) h0
  have hv := hw.trans ht
  simp only [F,sub_self,zero_mul,sub_zero] at hv
  unfold polarConstant
  linarith only [ha,hd',hu,hv]

end
end ExtremalKerr.Chart.Energy.Trace
