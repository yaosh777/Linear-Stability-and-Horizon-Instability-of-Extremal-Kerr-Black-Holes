import ExtremalKerr.ExponentialTail
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The logarithmic width and local potential floors of the real Kerr barrier. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

def radialWeight (A C y : ℝ) := A*Real.exp y+|C| * Real.exp (-y)

theorem radial_weight_pos {A C y : ℝ} (hA : 0 < A) :
    0 < radialWeight A C y := by unfold radialWeight; positivity

theorem radial_weight_lower {A C y t R : ℝ} (hA : 0 ≤ A) (ht : |t-y| ≤ R) :
    Real.exp (-R)*radialWeight A C y ≤ radialWeight A C t := by
  have ht' := abs_le.mp ht
  have h₁ : Real.exp (-R)*Real.exp y ≤ Real.exp t := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp (-R)*Real.exp (-y) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold radialWeight
  calc
    _ = A*(Real.exp (-R)*Real.exp y)+|C| * (Real.exp (-R)*Real.exp (-y)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ hA)
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

theorem radial_weight_width {A C a b N : ℝ} (hA : 0 < A) (hC : C ≠ 0) (hN : 0 < N)
    (ha : radialWeight A C a ≤ N) (hb : radialWeight A C b ≤ N) :
    b-a ≤ 2*Real.log (N/Real.sqrt (A*|C|)) := by
  let k := Real.sqrt (A*|C|)
  have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos hA (abs_pos.mpr hC))
  have hk₂ : k^2 = A*|C| := Real.sq_sqrt (by positivity)
  have hl : |C| * Real.exp (-a) ≤ N :=
    (le_add_of_nonneg_left (mul_nonneg hA.le (Real.exp_nonneg _))).trans ha
  have hr : A*Real.exp b ≤ N :=
    (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))).trans hb
  have he : Real.exp (b-a) ≤ (N/k)^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
    rw [hk₂,Real.exp_sub,div_eq_mul_inv,← Real.exp_neg]
    have h := mul_le_mul hr hl (by positivity : 0 ≤ |C| * Real.exp (-a)) hN.le
    convert h using 1 <;> ring
  have h := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp,pow_two,Real.log_mul (div_pos hN hk).ne' (div_pos hN hk).ne'] at h
  change _ ≤ 2*Real.log (N/k)
  linarith

theorem radial_weight_le_four_height {A b C μ y : ℝ} (hμ : 0 < μ)
    (hb : 0 ≤ b) (hb' : b ≤ 2*μ) (hgap : 4*A*|C| ≤ 2*μ^2)
    (hF : |expProfile A b C y| ≤ μ) :
    radialWeight A C y ≤ 4*μ := by
  rcases le_or_gt 0 C with hC|hC
  · have he : radialWeight A C y = expProfile A b C y-b := by
      simp only [radialWeight,expProfile,abs_of_nonneg hC]; ring
    rw [he]
    linarith [(abs_le.mp hF).2]
  have he : radialWeight A C y = expSlope A C y := by
    simp only [radialWeight,expSlope,abs_of_neg hC]; ring
  have hsq : radialWeight A C y^2 = (expProfile A b C y-b)^2+4*A*|C| := by
    rw [he,exp_slope_square A b C y,abs_of_neg hC]
    ring
  have hf : |expProfile A b C y-b| ≤ 3*μ := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hF).1,(abs_le.mp hF).2]
  have h' : radialWeight A C y^2 ≤ (4*μ)^2 := by
    nlinarith [sq_le_sq.mpr (hf.trans_eq (abs_of_pos (show 0 < 3*μ by positivity)).symm)]
  exact (le_abs_self _).trans ((sq_le_sq.mp h').trans_eq (abs_of_pos (by positivity)))

theorem negative_profile_floor {A b C μ y t r R : ℝ} (hA : 0 < A) (hC : C < 0)
    (hr : 0 < r) (hlo : y-R ≤ t-r) (hhi : t+r ≤ y+R)
    (h₁ : -μ ≤ expProfile A b C (t-r)) (h₂ : expProfile A b C (t+r) ≤ μ) :
    (r*(Real.exp (-R)*radialWeight A C y))^2 ≤ μ^2-expProfile A b C t^2 := by
  let F := expProfile A b C
  let B := radialWeight A C
  let L := Real.exp (-R)*B y
  have hD (x : ℝ) : HasDerivAt F (B x) x := by
    have e : expSlope A C x = B x := by simp only [B,expSlope,radialWeight,abs_of_neg hC]; ring
    exact (exp_profile_deriv A b C x).congr_deriv e
  have hL (x : ℝ) (hx : x ∈ Icc (t-r) (t+r)) : L ≤ B x :=
    radial_weight_lower hA.le (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  obtain ⟨x,hx,hEx⟩ := exists_hasDerivAt_eq_slope F B (show t-r < t by linarith)
    (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => hD x)
  obtain ⟨z,hz,hEz⟩ := exists_hasDerivAt_eq_slope F B (show t < t+r by linarith)
    (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => hD x)
  have hix : x ∈ Icc (t-r) (t+r) := ⟨hx.1.le,by linarith [hx.2]⟩
  have hiz : z ∈ Icc (t-r) (t+r) := ⟨by linarith [hz.1],hz.2.le⟩
  have hxL := hL x hix
  have hzL := hL z hiz
  rw [hEx,show t-(t-r)=r by ring] at hxL
  rw [hEz,show t+r-t=r by ring] at hzL
  have hl : r*L ≤ μ+F t := by
    have hh := (le_div_iff₀ hr).mp hxL
    change -μ ≤ F (t-r) at h₁
    nlinarith
  have hh : r*L ≤ μ-F t := by
    have hh := (le_div_iff₀ hr).mp hzL
    change F (t+r) ≤ μ at h₂
    nlinarith
  have hp : 0 ≤ r*L := mul_nonneg hr.le
    (mul_nonneg (Real.exp_nonneg _) (radial_weight_pos (C := C) (y := y) hA).le)
  have hprod := mul_le_mul hl hh hp (hp.trans hl)
  change (r*L)^2 ≤ μ^2-F t^2
  convert hprod using 1 <;> ring

theorem positive_profile_second_difference {A b C t r : ℝ} (hC : 0 ≤ C) :
    expProfile A b C (t+r)+expProfile A b C (t-r)-2*expProfile A b C t =
      2*radialWeight A C t*(Real.cosh r-1) := by
  simp only [expProfile,radialWeight,abs_of_nonneg hC,sub_eq_add_neg,neg_add,neg_neg,
    Real.exp_add,Real.cosh_eq]
  ring

theorem positive_profile_floor {A b C μ t r : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hμ : 0 ≤ μ) (hr : 0 ≤ r)
    (h₁ : expProfile A b C (t-r) ≤ μ) (h₂ : expProfile A b C (t+r) ≤ μ) :
    μ*(radialWeight A C t*r^2/2) ≤ μ^2-expProfile A b C t^2 := by
  let F := expProfile A b C t
  let B := radialWeight A C t
  have hF : 0 ≤ F := by unfold F expProfile; positivity
  have hcosh : r^2/2 ≤ Real.cosh r-1 := by
    have hr₂ : 0 ≤ r/2 := by positivity
    have hs := Real.self_le_sinh_iff.mpr hr₂
    have hs₂ := pow_le_pow_left₀ hr₂ hs 2
    rw [show r = 2*(r/2) by ring,Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (r/2)]
  have hB : 0 ≤ B := (radial_weight_pos hA).le
  have hdiff := positive_profile_second_difference (A := A) (b := b) (t := t) (r := r) hC
  have hl : B*r^2/2 ≤ μ-F := by
    have hm := mul_le_mul_of_nonneg_left hcosh hB
    change expProfile A b C (t+r)+expProfile A b C (t-r)-2*F =
      2*B*(Real.cosh r-1) at hdiff
    nlinarith
  have hh := mul_le_mul (show μ ≤ μ+F by linarith) hl (by positivity) (by positivity)
  change _ ≤ μ^2-F^2
  convert hh using 1 <;> ring

end
end ExtremalKerr.Radial.Entire
