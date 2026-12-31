import ExtremalKerr.OscillatoryEnergy
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A weighted oscillatory energy and one-sided propagation from the asymptotic region. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter
open scoped ComplexConjugate Topology

def tailVelocity (s : ℝ → ℝ) (w v : ℝ → ℂ) (y : ℝ) := v y+(s y:ℂ)*w y

def tailEnergy (p s : ℝ → ℝ) (w v : ℝ → ℂ) (y : ℝ) :=
  p y*‖w y‖^2+‖tailVelocity s w v y‖^2/p y

theorem tail_energy_deriv {q w v : ℝ → ℂ} (hf : Solves q w v)
    {p s : ℝ → ℝ} {y ds : ℝ} (hp : 0 < p y) (hq : q y = ((p y ^ 2 : ℝ):ℂ))
    (hP : HasDerivAt p (2*p y*s y) y) (hS : HasDerivAt s ds y) :
    HasDerivAt (tailEnergy p s w v)
      (2*(ds-s y^2)/p y*(conj (w y)*tailVelocity s w v y).re) y := by
  let D := tailVelocity s w v
  have hD : HasDerivAt D ((s y:ℂ)*D y + ((ds-s y^2-p y^2:ℝ):ℂ)*w y) y := by
    have h := (hf.second y).add (hS.ofReal_comp.mul (hf.first y))
    apply h.congr_deriv
    rw [hq]
    push_cast
    dsimp [D,tailVelocity]
    ring
  have h := (hP.mul (hf.first y).norm_sq).add ((hD.norm_sq).div hP hp.ne')
  apply h.congr_deriv
  let a := w y
  let b := D y
  have hv : v y = b-(s y:ℂ)*a := by dsimp [a,b,D,tailVelocity]; ring
  rw [hv]
  have hp' := hp.ne'
  simp only [Complex.inner,mul_re,mul_im,add_re,add_im,sub_re,sub_im,ofReal_re,ofReal_im,
    conj_re,conj_im,zero_mul,sub_zero,add_zero]
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply,normSq_apply]
  field_simp
  ring

theorem tail_energy_nonneg {p s : ℝ → ℝ} {w v : ℝ → ℂ} {y : ℝ} (hp : 0 < p y) :
    0 ≤ tailEnergy p s w v y := by unfold tailEnergy; positivity

theorem twice_real_prod_le_tail_energy {p s : ℝ → ℝ} {w v : ℝ → ℂ} {y : ℝ} (hp : 0 < p y) :
    2*|(conj (w y)*tailVelocity s w v y).re| ≤ tailEnergy p s w v y := by
  let a := ‖w y‖
  let b := ‖tailVelocity s w v y‖
  have hu := Complex.abs_re_le_norm (conj (w y)*tailVelocity s w v y)
  rw [norm_mul,norm_conj] at hu
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : 0 ≤ (2:ℝ))).trans
  unfold tailEnergy
  change 2*(a*b) ≤ p y*a^2+b^2/p y
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add,mul_comm (p y) (b^2/p y),div_mul_cancel₀ _ hp.ne']
  nlinarith [sq_nonneg (p y*a-b)]

theorem tail_energy_weight_monotone {q w v : ℝ → ℂ} (hf : Solves q w v)
    {p s d g dg : ℝ → ℝ} {S : Set ℝ} (hconv : Convex ℝ S)
    (hp : ∀ y ∈ S, 0 < p y) (hq : ∀ y ∈ S, q y = ((p y ^ 2 : ℝ):ℂ))
    (hP : ∀ y ∈ S, HasDerivAt p (2*p y*s y) y)
    (hS : ∀ y ∈ S, HasDerivAt s (d y) y)
    (hG : ∀ y ∈ S, HasDerivAt g (dg y) y)
    (hdec : ∀ y ∈ S, |d y-s y^2|/p y ≤ -dg y) :
    MonotoneOn (fun y => tailEnergy p s w v y*Real.exp (-g y)) S := by
  let E := tailEnergy p s w v
  let J := fun y => E y*Real.exp (-g y)
  let f := fun y => 2*(d y-s y^2)/p y*(conj (w y)*tailVelocity s w v y).re
  have hJ (y : ℝ) (hy : y ∈ S) : HasDerivAt J ((f y-dg y*E y)*Real.exp (-g y)) y := by
    have h := (tail_energy_deriv hf (hp y hy) (hq y hy) (hP y hy) (hS y hy)).mul
      ((hG y hy).neg.exp)
    apply h.congr_deriv
    dsimp [E,f]
    ring
  show MonotoneOn J S
  refine monotoneOn_of_deriv_nonneg hconv
    (fun y hy => (hJ y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hJ y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  have hz : y ∈ S := interior_subset hy
  have hE : 0 ≤ E y := tail_energy_nonneg (hp y hz)
  have hF : |f y| ≤ |d y-s y^2|/p y*E y := by
    dsimp [f]
    rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (hp y hz).le,
      abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    rw [show 2*|d y-s y^2|/p y*|(conj (w y)*tailVelocity s w v y).re| =
      (|d y-s y^2|/p y)*(2*|(conj (w y)*tailVelocity s w v y).re|) by ring]
    exact mul_le_mul_of_nonneg_left (twice_real_prod_le_tail_energy (hp y hz))
      (div_nonneg (abs_nonneg _) (hp y hz).le)
  have hneg := (neg_le_abs (f y)).trans (hF.trans (mul_le_mul_of_nonneg_right (hdec y hz) hE))
  rw [(hJ y hz).deriv]
  exact mul_nonneg (by linarith) (Real.exp_nonneg _)

theorem tail_energy_between {q w v : ℝ → ℂ} (hf : Solves q w v)
    {p s d g dg : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ∀ y ∈ Icc a b, 0 < p y) (hq : ∀ y ∈ Icc a b, q y = ((p y ^ 2 : ℝ):ℂ))
    (hP : ∀ y ∈ Icc a b, HasDerivAt p (2*p y*s y) y)
    (hS : ∀ y ∈ Icc a b, HasDerivAt s (d y) y)
    (hG : ∀ y ∈ Icc a b, HasDerivAt g (dg y) y)
    (hdec : ∀ y ∈ Icc a b, |d y-s y^2|/p y ≤ -dg y) :
    tailEnergy p s w v a ≤ tailEnergy p s w v b*Real.exp (g a-g b) := by
  have hM := tail_energy_weight_monotone hf (convex_Icc a b) hp hq hP hS hG hdec
  have h := hM (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (g a))
  simpa only [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one,neg_add_eq_sub] using hh

theorem tail_energy_from_eventually {q w v : ℝ → ℂ} (hf : Solves q w v)
    {p s d g dg : ℝ → ℝ} {a A : ℝ}
    (hp : ∀ y ≥ a, 0 < p y) (hq : ∀ y ≥ a, q y = ((p y ^ 2 : ℝ):ℂ))
    (hP : ∀ y ≥ a, HasDerivAt p (2*p y*s y) y)
    (hS : ∀ y ≥ a, HasDerivAt s (d y) y)
    (hG : ∀ y ≥ a, HasDerivAt g (dg y) y)
    (hg : ∀ y ≥ a, 0 ≤ g y) (hdec : ∀ y ≥ a, |d y-s y^2|/p y ≤ -dg y)
    (htail : ∀ᶠ y in atTop, tailEnergy p s w v y ≤ A) :
    tailEnergy p s w v a ≤ A*Real.exp (g a) := by
  let E := tailEnergy p s w v
  let J := fun y => E y*Real.exp (-g y)
  have hmono := tail_energy_weight_monotone hf (convex_Ici a) hp hq hP hS hG hdec
  have hex : ∃ y, a ≤ y ∧ E y ≤ A := ((eventually_ge_atTop a).and htail).exists
  obtain ⟨y,hy,hEy⟩ := hex
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  have hg' : Real.exp (-g y) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (hg y hy))
  have hJE : J a ≤ A := le_trans hle ((mul_le_of_le_one_right (tail_energy_nonneg (hp y hy)) hg').trans hEy)
  have hprod := mul_le_mul_of_nonneg_right hJE (Real.exp_nonneg (g a))
  change (E a*Real.exp (-g a))*Real.exp (g a) ≤ _ at hprod
  simpa only [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] using hprod

theorem tail_energy_comparison {q w v : ℝ → ℂ} {p s : ℝ → ℝ} {y : ℝ}
    (hp : 0 < p y) (hs : |s y| ≤ p y) (hq : (q y).re = p y^2) :
    oscillatoryEnergy q w v y ≤ 3*p y*tailEnergy p s w v y ∧
      tailEnergy p s w v y ≤ 3*p y*‖w y‖^2+2*‖v y‖^2/p y := by
  let c := (s y:ℂ)*w y
  let D := tailVelocity s w v y
  have hc : ‖c‖ ≤ p y*‖w y‖ := by
    dsimp [c]
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have hd := (norm_add_le (v y) c).trans (add_le_add le_rfl hc)
  have hv : ‖v y‖ ≤ ‖D‖+p y*‖w y‖ := by
    have he : v y = D-c := by dsimp [D,c,tailVelocity]; ring
    conv_lhs => rw [he]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hc)
  change ‖D‖ ≤ ‖v y‖+p y*‖w y‖ at hd
  have hd' := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hv' := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [oscillatoryEnergy,hq]
  change ‖v y‖^2+p y^2*‖w y‖^2 ≤ 3*p y*(p y*‖w y‖^2+‖D‖^2/p y) ∧
    p y*‖w y‖^2+‖D‖^2/p y ≤ 3*p y*‖w y‖^2+2*‖v y‖^2/p y
  constructor
  · field_simp
    nlinarith [sq_nonneg (‖D‖-p y*‖w y‖),sq_nonneg ‖D‖]
  · apply (mul_le_mul_iff_right₀ hp).mp
    field_simp
    nlinarith [sq_nonneg (‖v y‖-p y*‖w y‖)]

end
end ExtremalKerr.Radial.Entire
