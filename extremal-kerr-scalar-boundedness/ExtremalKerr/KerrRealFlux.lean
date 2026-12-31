import ExtremalKerr.KerrTailBounds
import ExtremalKerr.RayFluxDensity

/-! The real-part flux in the small-frequency almost-vertical ray regime. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter
open scoped Topology

def lowFrequency (M L : ℝ) := 1/(1+160*M^2+16*M*L)

theorem lowFrequency_pos {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) :
    0 < lowFrequency M L := by unfold lowFrequency; positivity

theorem small_frequency_algebra {M L p : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hp : 0 ≤ p) (h : p ≤ lowFrequency M L) :
    20*M^2*p^2+2*M*L*p ≤ 1/4 := by
  let D := 1+160*M^2+16*M*L
  have hD : 1 ≤ D := by unfold D; nlinarith [sq_nonneg M, mul_nonneg hM hL]
  have hD' := one_pos.trans_le hD
  have hp' : p ≤ 1 := h.trans (div_le_self zero_le_one hD)
  have hpd : p*D ≤ 1 := (le_div_iff₀ hD').mp h
  have ha : p^2 ≤ p := by
    rw [sq]
    exact mul_le_of_le_one_right hp hp'
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 20*M^2 by positivity)
  have he : D-8*(20*M^2+2*M*L) = 1 := by unfold D; ring
  have hc := mul_nonneg hp (show 0 ≤ D-8*(20*M^2+2*M*L) by rw [he]; norm_num)
  nlinarith only [hb,hpd,hc]

theorem small_frequency_potential {M m E S L : ℝ} {ζ : ℂ}
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hS₀ : 0 ≤ S) (hS : S ≤ 1)
    (hm : |m| ≤ L) (hL : 0 ≤ L) (hp : ‖ζ‖ ≤ lowFrequency M L)
    (hcos : Real.cos (2*meanAngle ζ (kappa M m ζ)) ≤ -(7/8:ℝ)) (y : ℝ) :
    (rayQ M m E S ζ y).re ≤ -(rayA ζ (kappa M m ζ) y)^2/2 := by
  let z := kappa M m ζ
  let a := rayA ζ z y
  let ψ := meanAngle ζ z
  let p := ‖ζ‖
  let U := Radial.phase ψ
  let F := Radial.phase (2*ψ)*(a:ℂ)^2
  let B := 4*M*ζ*(a:ℂ)*U
  let C := (4-S)*(M:ℂ)^2*ζ^2
  let D := 2*M*m*ζ
  have ha : 0 ≤ a := by unfold a rayA; positivity
  have hp₀ : 0 ≤ p := norm_nonneg _
  have he : (rayQ M m E S ζ y).re = F.re+B.re+C.re+D.re-E-1/4 := by
    have h := rayQ_re M m E S ζ y
    change rayQ M m E S ζ y = F+B+C+D-E-1/4 at h
    rw [h,show (1:ℂ)/4 = ((1/4:ℝ):ℂ) by rw [ofReal_div,ofReal_one,ofReal_ofNat]]
    simp only [add_re,sub_re,ofReal_re]
  have hF : F.re ≤ -(7/8:ℝ)*a^2 := by
    unfold F Radial.phase
    rw [← ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,exp_ofReal_mul_I_re]
    exact mul_le_mul_of_nonneg_right hcos (sq_nonneg _)
  have hB : B.re ≤ 4*M*p*a := by
    apply (re_le_norm _).trans_eq
    unfold B U p
    simp only [norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM,
      abs_of_nonneg ha,phase_norm,mul_one]
  have hC : C.re ≤ 4*M^2*p^2 := by
    have hc : 0 ≤ 4-S := by linarith
    apply (re_le_norm _).trans
    unfold C p
    rw [← ofReal_ofNat (n := 4),← ofReal_sub]
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM,
      abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (sq_nonneg _)
  have hD : D.re ≤ 2*M*L*p := by
    apply (re_le_norm _).trans
    unfold D p
    simp only [norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hp₀
  have hsmall := small_frequency_algebra hM hL hp₀ hp
  rw [he]
  nlinarith only [hF,hB,hC,hD,hsmall,hE,sq_nonneg (a/2-4*M*p),sq_nonneg a]

theorem end_real_flux_bound {M m E S L s : ℝ} {ζ k c : ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS₀ : 0 ≤ S) (hS : S ≤ 1)
    (hζ : 0 ≤ ζ.im) (hB : ParameterBounds M m E S ζ L)
    (hs : s^2 = 1) (hk : k ≠ 0) (hkL : ‖k‖ ≤ L) (hcL : ‖c‖ ≤ L)
    (hηk : ζ.im ≤ etaFactor M*‖k‖)
    (hangle : k.arg+s*angle ζ (kappa M m ζ) = meanAngle ζ (kappa M m ζ))
    (hψ : 0 < meanAngle ζ (kappa M m ζ)) (hψ' : meanAngle ζ (kappa M m ζ) < Real.pi)
    (hA : ∀ X > 0, X ≤ rayA ζ (kappa M m ζ) (outwardLog s ‖k‖ X))
    (hp : ‖ζ‖ ≤ lowFrequency M L)
    (hc : Real.cos (2*meanAngle ζ (kappa M m ζ)) ≤ -(7/8:ℝ))
    (F : LogEnd s (logQ M m E S ζ) k (2*M*ζ) c (angularValue M m E S ζ)) :
    let a := F.state (line (angle ζ (kappa M m ζ)) 0)
    tailConstant M L*‖k‖/2 ≤ s*current (-I) a.1 a.2 := by
  let κ := kappa M m ζ
  let θ := angle ζ κ
  let h := height ζ κ
  let q := rayQ M m E S ζ
  let w := fun y => (F.state (line θ y)).1
  let v := fun y => (F.state (line θ y)).2
  let J := fun y => current (-I) (w y) (v y)
  let dJ := currentRate (-I) q w v
  let C := tailConstant M L*‖k‖
  let R := tailStart L
  have hL := zero_le_one.trans hB.one
  have hK := norm_pos_iff.mpr hk
  have hKR : ‖k‖ ≤ R := hkL.trans (tailStart_gt hB.one).le
  have hC : 0 ≤ C := mul_nonneg (tailConstant_pos _ _).le (norm_nonneg _)
  have hh := height_pos hψ hψ'
  have hh₁ := height_le_one ζ κ
  have hQ : Solves q w v := end_along_solves F.equation θ
  have hD : ∀ y, HasDerivAt J (dJ y) y := has_currentRate hQ (-I)
  have hN (y : ℝ) : (q y).re ≤ -(rayA ζ κ y)^2/2 :=
    small_frequency_potential hM.le hE hS₀ hS hB.azimuth hL hp hc y
  have hd (y : ℝ) : dJ y ≤ 0 := by
    unfold dJ
    rw [real_current_rate]
    exact add_nonpos (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonpos_of_nonpos_of_nonneg ((hN y).trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
      (sq_nonneg _))
  have hb : 0 ≤ (2*(M:ℂ)*ζ).im := by rw [b_im]; positivity
  have ht : Tendsto (fun t : ℝ => J (s*t)) atTop (𝓝 0) :=
    ray_current_limit hs hk hb (by rwa [hangle]) (by rwa [hangle]) F
  have hseg (X : ℝ) (hX : X ∈ Ioo R (R+1)) : C/2 ≤ -dJ (outwardLog s ‖k‖ X)/X := by
    let y := outwardLog s ‖k‖ X
    have hXp := (hK.trans_le hKR).trans hX.1
    have hXX : X ∈ Icc R (R+1/h) :=
      ⟨hX.1.le,hX.2.le.trans (add_le_add le_rfl ((one_le_div hh).mpr hh₁))⟩
    have hu : C/X ≤ ‖w y‖^2 :=
      (tail_estimates hM hζ hB hs hk hkL hcL hηk hangle hψ hψ' hXX F).1
    have ha : X ≤ rayA ζ κ y := hA X hXp
    apply (le_div_iff₀ hXp).mpr
    change C/2*X ≤ -dJ y
    unfold dJ
    rw [real_current_rate]
    have hq : (X^2)/2 ≤ -(q y).re := by
      have hh := pow_le_pow_left₀ hXp.le ha 2
      linarith only [hh,hN y]
    have he : C/2*X = (X^2/2)*(C/X) := by field_simp
    calc
      _ = _ := he
      _ ≤ (-(q y).re)*‖w y‖^2 := mul_le_mul hq hu (div_nonneg hC hXp.le)
        ((by positivity : 0 ≤ X^2/2).trans hq)
      _ ≤ _ := by nlinarith only [sq_nonneg ‖v y‖]
  have hdrop := segment_current_lower (L := R) (R := R+1) (C := C/2)
    hs hK hKR (le_add_of_nonneg_right (by norm_num)) hD hd ht hseg
  simpa only [add_sub_cancel_left,mul_one] using hdrop

end
end ExtremalKerr.Radial.Entire
