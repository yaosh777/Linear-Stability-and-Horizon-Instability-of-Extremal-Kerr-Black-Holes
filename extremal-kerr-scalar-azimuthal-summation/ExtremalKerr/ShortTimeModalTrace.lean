import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Radial and polar trace inequalities for the short-time estimate -/

namespace ExtremalKerr.ShortTimeTrace
noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate

private def radialFlux (u v : ℂ) : ℝ := 2*(conj u*v).re

private theorem norm_sq_derivative {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => ‖f s‖^2) (radialFlux (f x) f') x := by
  simpa only [radialFlux,real_inner_eq_re_inner ℂ,RCLike.inner_apply,RCLike.re_eq_complex_re,
    mul_comm f' (conj (f x))]
    using hf.norm_sq

private theorem radialFlux_derivative {u v : ℝ → ℂ} {p q : ℂ} {x : ℝ}
    (hu : HasDerivAt u p x) (hv : HasDerivAt v q x) :
    HasDerivAt (fun s => radialFlux (u s) (v s)) (radialFlux p (v x)+radialFlux (u x) q) x := by
  have h : HasDerivAt (fun s => conj (u s)*v s) (conj p*v x+conj (u x)*q) x :=
    hu.star.mul hv
  convert ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).const_mul 2) using 1
  · rfl
  · change 2*(conj p*v x).re+2*(conj (u x)*q).re = 2*(conj p*v x+conj (u x)*q).re
    rw [Complex.add_re,mul_add]

private theorem abs_radialFlux_le (u v : ℂ) :
    |radialFlux u v| ≤ 2*‖u‖*‖v‖ := by
  rw [radialFlux,abs_mul,abs_of_pos two_pos,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj])

/-- Control a nonzero azimuthal mode using two regular angular derivatives.
The three relations are the norms of the Fourier identities
`Z = i m` and `Z = sin θ B`, where `B` is the normalized azimuthal derivative. -/
theorem nonzero_mode_sq_le {M L k r θ : ℝ} (hr : r ∈ Icc M L) (hθ : θ ∈ Icc 0 Real.pi)
    {u v q s bR qZ bZ : ℝ × ℝ → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hq : Continuous q) (hs : Continuous s)
    (hbR : Continuous bR) (hqZ : Continuous qZ) (hbZ : Continuous bZ)
    (hR : ∀ x ∈ Ioo M L, ∀ y ∈ Icc 0 Real.pi,
      HasDerivAt (fun a => u (a,y)) (v (x,y)) x)
    (hQ : ∀ x ∈ Ioo M L, ∀ y ∈ Ioo 0 Real.pi,
      HasDerivAt (fun a => u (x,a)) (q (x,y)) y ∧
        HasDerivAt (fun a => v (x,a)) (s (x,y)) y)
    (hL : ∀ y ∈ Icc 0 Real.pi, u (L,y) = 0)
    (h0 : ∀ x ∈ Ioo M L, u (x,0) = 0)
    (hA : ∀ x ∈ Ioo M L, ∀ y ∈ Ioo 0 Real.pi,
      k*‖v (x,y)‖ = Real.sin y*‖bR (x,y)‖ ∧
        k*‖q (x,y)‖ = ‖qZ (x,y)‖ ∧
        k^2*‖u (x,y)‖ = Real.sin y*‖bZ (x,y)‖) :
    k^2*‖u (r,θ)‖^2 ≤ ∫ x in M..L, ∫ y in (0:ℝ)..Real.pi, Real.sin y*
      (‖bR (x,y)‖^2+‖qZ (x,y)‖^2+‖bZ (x,y)‖^2+‖s (x,y)‖^2) := by
  let F := fun x : ℝ × ℝ => -k^2*radialFlux (u x) (v x)
  let DF := fun x : ℝ × ℝ => -k^2*(radialFlux (q x) (v x)+radialFlux (u x) (s x))
  let D := fun p : ℝ × ℝ => Real.sin p.2*
    (‖bR p‖^2+‖qZ p‖^2+‖bZ p‖^2+‖s p‖^2)
  have hF : Continuous F := by unfold F radialFlux; fun_prop
  have hDF : Continuous DF := by unfold DF radialFlux; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have hD₀ (x : ℝ) (y : ℝ) (hy : y ∈ Icc 0 Real.pi) : 0 ≤ D (x,y) :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2) (by positivity)
  have hD' (x : ℝ) : Continuous (fun y => D (x,y)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hG : Continuous (fun x => ∫ y in (0:ℝ)..Real.pi, D (x,y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD _ _
  have hP (x) (hx : x ∈ Ioo M L) : F (x,θ) ≤ ∫ y in (0:ℝ)..Real.pi, D (x,y) := by
    have hDF' : Continuous (fun y => DF (x,y)) :=
      hDF.comp (continuous_const.prodMk continuous_id)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy => by
        have hy' : y ∈ Ioo 0 Real.pi := ⟨hy.1,hy.2.trans_le hθ.2⟩
        exact (radialFlux_derivative (hQ x hx y hy').1 (hQ x hx y hy').2).const_mul (-k^2))
      (hDF'.intervalIntegrable 0 θ)
    have hzero : F (x,0) = 0 := by simp [F,radialFlux,h0 x hx]
    change (∫ y in (0:ℝ)..θ, DF (x,y)) = F (x,θ)-F (x,0) at hI
    rw [hzero,sub_zero] at hI
    rw [← hI]
    calc
      _ ≤ ∫ y in (0:ℝ)..θ, D (x,y) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hθ.1
          (hDF'.intervalIntegrable _ _) ((hD' x).intervalIntegrable _ _)
        intro y hy
        have hy' : y ∈ Ioo 0 Real.pi := ⟨hy.1,hy.2.trans_le hθ.2⟩
        obtain ⟨ha,hb,hc⟩ := hA x hx y hy'
        let z : ℝ × ℝ := (x,y)
        have hterm (a b : ℂ) : -radialFlux a b ≤ 2*‖a‖*‖b‖ :=
          (neg_le_abs _).trans (abs_radialFlux_le a b)
        change -k^2*(radialFlux (q z) (v z)+radialFlux (u z) (s z)) ≤ _
        calc
          _ ≤ k^2*(2*‖q z‖*‖v z‖+2*‖u z‖*‖s z‖) := by
            rw [neg_mul,← mul_neg,neg_add]
            exact mul_le_mul_of_nonneg_left (add_le_add (hterm _ _) (hterm _ _)) (sq_nonneg k)
          _ = Real.sin y*(2*‖qZ z‖*‖bR z‖+2*‖bZ z‖*‖s z‖) := by
            change k*‖v z‖ = _ at ha
            change k*‖q z‖ = _ at hb
            change k^2*‖u z‖ = _ at hc
            rw [show k^2*(2*‖q z‖*‖v z‖+2*‖u z‖*‖s z‖) =
                2*(k*‖q z‖)*(k*‖v z‖)+2*(k^2*‖u z‖)*‖s z‖ by ring,ha,hb,hc]
            ring
          _ ≤ D (x,y) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy'.2.le)
            nlinarith only [sq_nonneg (‖qZ z‖-‖bR z‖),sq_nonneg (‖bZ z‖-‖s z‖)]
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2
        ((ae_restrict_mem measurableSet_Ioc).mono (fun y hy => hD₀ x y (Ioc_subset_Icc_self hy)))
        ((hD' x).intervalIntegrable _ _)
  have hrF : Continuous (fun x => F (x,θ)) := hF.comp (continuous_id.prodMk continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
    (((hu.comp (continuous_id.prodMk continuous_const)).norm.pow 2).const_mul (-k^2)).continuousOn
    (fun x hx => (norm_sq_derivative (hR x ⟨hr.1.trans_lt hx.1,hx.2⟩ θ hθ)).const_mul (-k^2))
    (hrF.intervalIntegrable r L)
  change (∫ x in r..L, F (x,θ)) = -k^2*‖u (L,θ)‖^2-(-k^2*‖u (r,θ)‖^2) at he
  rw [hL θ hθ,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_sub,neg_mul,neg_neg] at he
  rw [← he]
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hr.2 (hrF.intervalIntegrable _ _)
    (hG.intervalIntegrable _ _) (fun x hx => hP x ⟨hr.1.trans_lt hx.1,hx.2⟩)).trans ?_
  exact intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl (Eventually.of_forall fun x =>
    intervalIntegral.integral_nonneg Real.pi_pos.le (hD₀ x)) (hG.intervalIntegrable _ _)

/-- A temporal trace on the actual switch interval. In particular, this
allows a square-summable modal energy bound uniform over the switch interval. -/
theorem time_norm_sq_le {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t ∈ Ioo (0:ℝ) 2, HasDerivAt u (v t) t) {t : ℝ} (ht : t ∈ Icc 0 2) :
    ‖u t‖^2 ≤ 2*∫ s in (0:ℝ)..2, ‖u s‖^2+‖v s‖^2 := by
  let F := fun s => ‖u s‖^2
  let G := fun s => ‖u s‖^2+‖v s‖^2
  let D := fun s => radialFlux (u s) (v s)
  have hF : Continuous F := hu.norm.pow 2
  have hG : Continuous G := hF.add (hv.norm.pow 2)
  have hD : Continuous D := by unfold D radialFlux; fun_prop
  have hG₀ (s : ℝ) : 0 ≤ G s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE₀ := intervalIntegral.integral_nonneg (μ := volume)
    (by norm_num : (0:ℝ) ≤ 2) (fun s _ => hG₀ s)
  have hdiff (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
      |F b-F a| ≤ ∫ s in (0:ℝ)..2, G s := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF.continuousOn
      (fun s hs => norm_sq_derivative (h s ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩))
      (hD.intervalIntegrable a b)
    calc
      _ = |∫ s in a..b, D s| := congrArg abs he.symm
      _ ≤ ∫ s in a..b, |D s| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ s in a..b, G s := by
        apply intervalIntegral.integral_mono_on hab (hD.abs.intervalIntegrable _ _)
          (hG.intervalIntegrable _ _)
        intro s _
        exact (abs_radialFlux_le _ _).trans (by dsimp only [G]; nlinarith [sq_nonneg (‖u s‖-‖v s‖)])
      _ ≤ _ := intervalIntegral.integral_mono_interval ha hab hb (Eventually.of_forall hG₀)
        (hG.intervalIntegrable _ _)
  let E := ∫ s in (0:ℝ)..2, G s
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 2) : F t-E ≤ G s := by
    have he : |F t-F s| ≤ E := by
      rcases le_total s t with hst|hts
      · exact hdiff s t hs.1 hst ht.2
      · rw [abs_sub_comm]
        exact hdiff t s ht.1 hts hs.2
    have hFG : F s ≤ G s := le_add_of_nonneg_right (sq_nonneg _)
    linarith only [(abs_le.mp he).2,hFG]
  have he := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    (intervalIntegrable_const (μ := volume) (c := F t-E)) (hG.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_const] at he
  change (2-0)*(F t-E) ≤ E at he
  change F t ≤ 2*E
  linarith only [he,hE₀]

private theorem weighted_integral_norm_sq {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ} {f : ℝ → ℂ}
    (hw : Continuous w) (hf : Continuous f) (hw₀ : ∀ y ∈ Icc a b, 0 ≤ w y)
    (hW : 0 < ∫ y in a..b, w y) :
    ‖∫ y in a..b, (w y : ℂ)*f y‖^2 ≤ (∫ y in a..b, w y)*(∫ y in a..b, w y*‖f y‖^2) := by
  let W := ∫ y in a..b, w y
  let A := ∫ y in a..b, w y*‖f y‖
  let B := ∫ y in a..b, w y*‖f y‖^2
  have hA : IntervalIntegrable (fun y => w y*‖f y‖) volume a b :=
    (hw.mul hf.norm).intervalIntegrable a b
  have hB : IntervalIntegrable (fun y => w y*‖f y‖^2) volume a b :=
    (hw.mul (hf.norm.pow 2)).intervalIntegrable a b
  have hw' : IntervalIntegrable w volume a b := hw.intervalIntegrable a b
  have hNorm : ‖∫ y in a..b, (w y : ℂ)*f y‖ ≤ A := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hab] at hy
    change ‖(w y : ℂ)*f y‖ = w y*‖f y‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw₀ y hy)]
  have hQ : 0 ≤ ∫ y in a..b, w y*(W*‖f y‖-A)^2 :=
    intervalIntegral.integral_nonneg hab (fun y hy => mul_nonneg (hw₀ y hy) (sq_nonneg _))
  have he : (∫ y in a..b, w y*(W*‖f y‖-A)^2) = W^2*B-(2*W*A)*A+A^2*W := by
    calc
      _ = ∫ y in a..b, (W^2*(w y*‖f y‖^2)-(2*W*A)*(w y*‖f y‖))+A^2*w y :=
        intervalIntegral.integral_congr (fun _ _ => by ring)
      _ = _ := by
        rw [intervalIntegral.integral_add ((hB.const_mul _).sub (hA.const_mul _)) (hw'.const_mul _),
          intervalIntegral.integral_sub (hB.const_mul _) (hA.const_mul _)]
        simp only [intervalIntegral.integral_const_mul,A,B,W]
  rw [he] at hQ
  have h' : 0 ≤ W*(W*B-A^2) := by linarith only [hQ]
  have hAB : A^2 ≤ W*B := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hW).mp h')
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hAB

private theorem polar_derivative_sq_le {v g : ℝ → ℂ} (hv : Continuous v) (hg : Continuous g)
    (hEq : ∀ t ∈ Ioo 0 Real.pi,
      HasDerivAt (fun y => (Real.sin y : ℂ)*v y) ((Real.sin t : ℂ)*g t) t)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    ‖v θ‖^2 ≤ ∫ y in (0:ℝ)..Real.pi, Real.sin y*‖g y‖^2 := by
  let E := ∫ y in (0:ℝ)..Real.pi, Real.sin y*‖g y‖^2
  have hc (a b : ℝ) : IntervalIntegrable (fun y => (Real.sin y : ℂ)*g y) volume a b :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul hg).intervalIntegrable a b
  have hk := (Complex.continuous_ofReal.comp Real.continuous_sin).mul hv
  have hp := (Real.continuous_sin.mul (hg.norm.pow 2)).intervalIntegrable (μ := volume) 0 Real.pi
  have hsin₀ (s : ℝ) (hs : s ∈ Icc 0 Real.pi) : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
  have hE₀ : 0 ≤ E := intervalIntegral.integral_nonneg Real.pi_pos.le (fun y hy =>
    mul_nonneg (hsin₀ y hy) (sq_nonneg _))
  have lower (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
      ‖∫ y in a..b, (Real.sin y : ℂ)*g y‖^2 ≤ (∫ y in a..b, Real.sin y)*E := by
    have hsin (y) (hy : y ∈ Icc a b) : 0 ≤ Real.sin y :=
      hsin₀ y ⟨ha.trans hy.1,hy.2.trans hb⟩
    have hW : 0 < ∫ y in a..b, Real.sin y := by
      refine intervalIntegral.integral_pos hab Real.continuous_sin.continuousOn
        (fun y hy => hsin y (Ioc_subset_Icc_self hy)) ⟨(a+b)/2, ⟨by linarith,by linarith⟩,?_⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine (weighted_integral_norm_sq hab.le Real.continuous_sin hg hsin hW).trans
      (mul_le_mul_of_nonneg_left ?_ hW.le)
    exact intervalIntegral.integral_mono_interval ha hab.le hb
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
        mul_nonneg (hsin₀ y (Ioc_subset_Icc_self hy)) (sq_nonneg _)) hp
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have he : (Real.sin θ)^2*‖v θ‖^2 ≤ (Real.sin θ)^2*E := by
    rcases le_or_gt θ (Real.pi/2) with hhalf|hhalf
    · have h := lower 0 θ le_rfl hθ.1 hθ.2.le
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1.le hk.continuousOn
        (fun y hy => hEq y ⟨hy.1,hy.2.trans hθ.2⟩) (hc 0 θ)
      change (∫ y in (0:ℝ)..θ, (Real.sin y : ℂ)*g y) =
        (Real.sin θ : ℂ)*v θ-(Real.sin 0 : ℂ)*v 0 at hI
      rw [Real.sin_zero,Complex.ofReal_zero,zero_mul,sub_zero] at hI
      rw [hI,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_pow,integral_sin,Real.cos_zero] at h
      have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,Real.pi_pos],hhalf⟩
      have htrig : 1-Real.cos θ ≤ Real.sin θ^2 := by
        nlinarith only [Real.sin_sq_add_cos_sq θ,
          mul_nonneg hcos (sub_nonneg.mpr (Real.cos_le_one θ))]
      exact h.trans (mul_le_mul_of_nonneg_right htrig hE₀)
    · have h := lower θ Real.pi hθ.1.le hθ.2 le_rfl
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.2.le hk.continuousOn
        (fun y hy => hEq y ⟨hθ.1.trans hy.1,hy.2⟩) (hc θ Real.pi)
      change (∫ y in θ..Real.pi, (Real.sin y : ℂ)*g y) =
        (Real.sin Real.pi : ℂ)*v Real.pi-(Real.sin θ : ℂ)*v θ at hI
      rw [Real.sin_pi,Complex.ofReal_zero,zero_mul,zero_sub] at hI
      rw [hI,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_pow,integral_sin,Real.cos_pi] at h
      have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith [hθ.2,Real.pi_pos])
      have htrig : Real.cos θ-(-1) ≤ Real.sin θ^2 := by
        nlinarith only [Real.sin_sq_add_cos_sq θ,
          mul_nonneg (neg_nonneg.mpr hcos) (show 0 ≤ 1+Real.cos θ by linarith only [Real.neg_one_le_cos θ])]
      exact h.trans (mul_le_mul_of_nonneg_right htrig hE₀)
  exact le_of_mul_le_mul_left he (pow_pos hs _)

/-- Angular trace of the zero azimuthal mode. Here `g` is the spherical
Laplacian of `u`, with `v` its polar derivative. -/
theorem zero_mode_angular_sq_le {u v g : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hg : Continuous g) (hD : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt u (v t) t)
    (hEq : ∀ t ∈ Ioo 0 Real.pi,
      HasDerivAt (fun y => (Real.sin y : ℂ)*v y) ((Real.sin t : ℂ)*g t) t)
    {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    ‖u θ‖^2 ≤ ∫ y in (0:ℝ)..Real.pi, Real.sin y*(‖u y‖^2+2*Real.pi^2*‖g y‖^2) := by
  let E := ∫ y in (0:ℝ)..Real.pi, Real.sin y*‖g y‖^2
  have hE₀ : 0 ≤ E := intervalIntegral.integral_nonneg Real.pi_pos.le (fun y hy =>
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2) (sq_nonneg _))
  have hdist (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
      ‖u b-u a‖ ≤ Real.pi*Real.sqrt E := by
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hu.continuousOn
      (fun y hy => hD y ⟨ha.trans_lt hy.1,hy.2.trans_le hb⟩) (hv.intervalIntegrable a b)
    rw [← hI]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    calc
      _ ≤ ∫ _ in a..b, Real.sqrt E := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hab (hv.norm.intervalIntegrable _ _)
          intervalIntegrable_const
        exact fun y hy => Real.le_sqrt_of_sq_le
          (polar_derivative_sq_le hv hg hEq ⟨ha.trans_lt hy.1,hy.2.trans_le hb⟩)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hv' (y : ℝ) (hy : y ∈ Icc 0 Real.pi) : ‖u θ‖^2 ≤ 2*(‖u y‖^2+Real.pi^2*E) := by
    have h : ‖u θ-u y‖ ≤ Real.pi*Real.sqrt E := by
      rcases le_total y θ with hw|hw
      · exact hdist y θ hy.1 hw hθ.2
      · rw [norm_sub_rev]
        exact hdist θ y hθ.1 hw hy.2
    have hh : ‖u θ‖ ≤ ‖u y‖+Real.pi*Real.sqrt E := by
      rw [← sub_add_cancel (u θ) (u y)]
      exact (norm_add_le _ _).trans (by linarith only [h])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [← Real.sq_sqrt hE₀]
    nlinarith only [hsq,sq_nonneg (‖u y‖-Real.pi*Real.sqrt E)]
  have hu' : IntervalIntegrable (fun y => Real.sin y*‖u y‖^2) volume 0 Real.pi :=
    (Real.continuous_sin.mul (hu.norm.pow 2)).intervalIntegrable 0 Real.pi
  have hg' : IntervalIntegrable (fun y => Real.sin y*‖g y‖^2) volume 0 Real.pi :=
    (Real.continuous_sin.mul (hg.norm.pow 2)).intervalIntegrable 0 Real.pi
  have hs' := Real.continuous_sin.intervalIntegrable (μ := volume) 0 Real.pi
  have hInt := intervalIntegral.integral_mono_on Real.pi_pos.le (hs'.mul_const (‖u θ‖^2))
    ((hu'.add (hs'.mul_const (Real.pi^2*E))).const_mul 2) (fun y hy => by
      have h := mul_le_mul_of_nonneg_left (hv' y hy) (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
      change Real.sin y*‖u θ‖^2 ≤ 2*(Real.sin y*‖u y‖^2+Real.sin y*(Real.pi^2*E))
      linarith only [h])
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hu' (hs'.mul_const _),intervalIntegral.integral_mul_const,
    integral_sin,Real.cos_zero,Real.cos_pi] at hInt
  have he : (∫ y in (0:ℝ)..Real.pi, Real.sin y*(‖u y‖^2+2*Real.pi^2*‖g y‖^2)) =
      (∫ y in (0:ℝ)..Real.pi, Real.sin y*‖u y‖^2)+(2*Real.pi^2)*E := by
    simp only [mul_add,mul_left_comm (Real.sin _) (2*Real.pi^2)]
    rw [intervalIntegral.integral_add hu' (hg'.const_mul _),intervalIntegral.integral_const_mul]
  rw [he]
  linarith only [hInt]

/-- The zero mode with an outer zero trace. The field `g` is the angular
Laplacian of the radial derivative `v`. -/
theorem zero_mode_sq_le {M L r θ : ℝ} (hr : r ∈ Icc M L) (hθ : θ ∈ Icc 0 Real.pi)
    {u v q g : ℝ × ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hq : Continuous q) (hg : Continuous g)
    (hR : ∀ x ∈ Ioo M L, ∀ y ∈ Icc 0 Real.pi, HasDerivAt (fun a => u (a,y)) (v (x,y)) x)
    (hD : ∀ x ∈ Ioo M L, ∀ y ∈ Ioo 0 Real.pi, HasDerivAt (fun a => v (x,a)) (q (x,y)) y)
    (hEq : ∀ x ∈ Ioo M L, ∀ y ∈ Ioo 0 Real.pi,
      HasDerivAt (fun a => (Real.sin a : ℂ)*q (x,a)) ((Real.sin y : ℂ)*g (x,y)) y)
    (hL : ∀ y ∈ Icc 0 Real.pi, u (L,y) = 0) :
    ‖u (r,θ)‖^2 ≤ (L-M)*(∫ x in M..L, ∫ y in (0:ℝ)..Real.pi,
      Real.sin y*(‖v (x,y)‖^2+2*Real.pi^2*‖g (x,y)‖^2)) := by
  let D := fun p : ℝ × ℝ => Real.sin p.2*(‖v p‖^2+2*Real.pi^2*‖g p‖^2)
  let E := fun x => ∫ y in (0:ℝ)..Real.pi, D (x,y)
  have hC : Continuous D := by unfold D; fun_prop
  have hE : Continuous E := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hC _ _
  have hE₀ (x : ℝ) : 0 ≤ E x :=
    intervalIntegral.integral_nonneg Real.pi_pos.le (fun y hy =>
      mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2) (by positivity))
  have hRight : 0 ≤ (L-M)*(∫ x in M..L, E x) :=
    mul_nonneg (sub_nonneg.mpr (hr.1.trans hr.2))
      (intervalIntegral.integral_nonneg (hr.1.trans hr.2) (fun x _ => hE₀ x))
  rcases hr.2.eq_or_lt with he|he
  · rw [he,hL θ hθ,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact hRight
  have hV : Continuous (fun x => v (x,θ)) := hv.comp (continuous_id.prodMk continuous_const)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.le
    (hu.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun x hx => hR x ⟨hr.1.trans_lt hx.1,hx.2⟩ θ hθ) (hV.intervalIntegrable r L)
  change (∫ x in r..L, v (x,θ)) = u (L,θ)-u (r,θ) at hI
  have hW : 0 < ∫ _ in r..L, (1:ℝ) := by simpa using sub_pos.mpr he
  have h := weighted_integral_norm_sq he.le continuous_const hV (fun _ _ => zero_le_one) hW
  simp only [Complex.ofReal_one,one_mul,intervalIntegral.integral_const,smul_eq_mul,mul_one] at h
  rw [hI,hL θ hθ,zero_sub,norm_neg] at h
  refine h.trans ?_
  have h' : (∫ x in r..L, ‖v (x,θ)‖^2) ≤ ∫ x in M..L, E x := calc
    _ ≤ ∫ x in r..L, E x := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo he.le
        ((hV.norm.pow 2).intervalIntegrable _ _) (hE.intervalIntegrable _ _)
      intro x hx
      have hx' : x ∈ Ioo M L := ⟨hr.1.trans_lt hx.1,hx.2⟩
      exact zero_mode_angular_sq_le (hv.comp (continuous_const.prodMk continuous_id))
        (hq.comp (continuous_const.prodMk continuous_id)) (hg.comp (continuous_const.prodMk continuous_id))
        (hD x hx') (hEq x hx') hθ
    _ ≤ _ := intervalIntegral.integral_mono_interval hr.1 he.le le_rfl (Eventually.of_forall hE₀)
      (hE.intervalIntegrable _ _)
  exact mul_le_mul (sub_le_sub_left hr.1 L) h'
    (intervalIntegral.integral_nonneg he.le (fun _ _ => sq_nonneg _)) (sub_nonneg.mpr (hr.1.trans hr.2))

end
end ExtremalKerr.ShortTimeTrace
