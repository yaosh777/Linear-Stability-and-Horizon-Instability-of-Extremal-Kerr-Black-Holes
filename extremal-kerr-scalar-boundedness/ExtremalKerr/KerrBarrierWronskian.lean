import ExtremalKerr.Barrier
import ExtremalKerr.BarrierWronskian
import ExtremalKerr.OscillatoryEnergy

/-! The superradiant Wronskian bound from the two oscillatory-region energy estimates. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

theorem superradiant_wronskian_of_tail_energy {M m ω μ C : ℝ} (h : Band M m ω)
    (hμ : 12 ≤ μ) (hl : m^2/4 ≤ μ^2) (hC : 0 < C) (hbig : 48*C ≤ μ)
    {q wL vL wR vR : ℝ → ℂ}
    (hQ : ∀ y, q y = ((barrier M m ω y ^ 2 - μ^2 : ℝ) : ℂ))
    (hL : Solves q wL vL) (hR : Solves q wR vR)
    (hJL : |current 1 (wL 0) (vL 0)| = 1) (hJR : |current 1 (wR 0) (vR 0)| = 1)
    (hTailL : ∀ y, barrier M m ω y = -(5*μ) → oscillatoryEnergy q wL vL y ≤ C*μ)
    (hTailR : ∀ y, barrier M m ω y = 5*μ → oscillatoryEnergy q wR vR y ≤ C*μ)
    (y : ℝ) :
    (12*C)⁻¹*Real.exp (μ/12) ≤ ‖wr (wL y) (vL y) (wR y) (vR y)‖ := by
  have hμ' : 0 < μ := by linarith
  let F := barrier M m ω
  let D := slope M m ω
  let H := Real.sqrt (C*μ)
  have hH : 0 < H := Real.sqrt_pos.mpr (mul_pos hC hμ')
  have hH2 : H^2 = C*μ := Real.sq_sqrt (mul_nonneg hC.le hμ'.le)
  have hRe (x : ℝ) : (q x).re = F x ^ 2 - μ^2 := by rw [hQ,Complex.ofReal_re]
  have hIm (x : ℝ) : (q x).im = 0 := by rw [hQ,Complex.ofReal_im]
  have hder x : HasDerivAt (fun t => (q t).re) (2*F x*D x) x := by
    simp only [hRe]
    convert ((barrier_deriv h.mass m ω x).pow 2).sub_const (μ^2) using 1
    simp [F,D]
  have hp (x : ℝ) : 0 ≤ D x := by
    unfold D slope
    have hx := X_pos h.mass x
    have hneg := div_neg_of_neg_of_pos h.offset_neg hx
    exact sub_nonneg.mpr (hneg.le.trans (mul_nonneg h.freq.le hx.le))
  obtain ⟨xL,hxL⟩ := h.level (-(5*μ))
  obtain ⟨aL,haL⟩ := h.level (-μ)
  obtain ⟨sL,hsL⟩ := h.level (-(μ/2))
  obtain ⟨z,hz⟩ := h.level 0
  obtain ⟨sR,hsR⟩ := h.level (μ/2)
  obtain ⟨aR,haR⟩ := h.level μ
  obtain ⟨xR,hxR⟩ := h.level (5*μ)
  have hmono : StrictMono F := h.increasing
  have hsL' : aL ≤ sL := hmono.le_iff_le.mp (by change barrier M m ω aL ≤ barrier M m ω sL; rw [haL,hsL]; linarith)
  have hsR' : sR ≤ aR := hmono.le_iff_le.mp (by change barrier M m ω sR ≤ barrier M m ω aR; rw [hsR,haR]; linarith)
  have hLA : xL ≤ aL := hmono.le_iff_le.mp (by change barrier M m ω xL ≤ barrier M m ω aL; rw [hxL,haL]; linarith)
  have hRA : aR ≤ xR := hmono.le_iff_le.mp (by change barrier M m ω aR ≤ barrier M m ω xR; rw [haR,hxR]; linarith)
  have hwL := h.central_width (a := sL) (b := z) hμ' hl
    (by rw [hsL]) (by rw [hz]; linarith) (by rw [hz,hsL]; linarith)
  have hwR := h.central_width (a := z) (b := sR) hμ' hl
    (by rw [hz]; linarith) (by rw [hsR]) (by rw [hz,hsR]; linarith)
  have hnL : ‖vL aL‖ ≤ H := by
    apply (oscillatory_turning_bound hL hIm hder hLA hH.le).1
    · intro x hx
      have hf := hmono.monotone hx.2
      change F x ≤ barrier M m ω aL at hf
      rw [haL] at hf
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hp x)
    · rw [hRe,show F aL = -μ from haL]; ring
    · rw [hH2]; exact hTailL xL hxL
  have hnR : ‖vR aR‖ ≤ H := by
    apply (oscillatory_turning_bound hR hIm hder hRA hH.le).2
    · intro x hx
      have hf := hmono.monotone hx.1
      change barrier M m ω aR ≤ F x at hf
      rw [haR] at hf
      exact mul_nonneg (by linarith) (hp x)
    · rw [hRe,show F aR = μ from haR]; ring
    · rw [hH2]; exact hTailR xR hxR
  have hforb (x : ℝ) (hx : x ∈ Icc aL aR) : (q x).re ≤ 0 := by
    have ha := hmono.monotone hx.1
    have hb := hmono.monotone hx.2
    change barrier M m ω aL ≤ F x at ha
    change F x ≤ barrier M m ω aR at hb
    rw [haL] at ha
    rw [haR] at hb
    have hf := sq_le_sq.mpr ((abs_le.mpr ⟨ha,hb⟩).trans_eq (abs_of_pos hμ').symm)
    rw [hRe]; linarith
  have hcore (x : ℝ) (hx : x ∈ Icc sL sR) : (q x).re ≤ -(μ/2)^2 := by
    have ha := hmono.monotone hx.1
    have hb := hmono.monotone hx.2
    change barrier M m ω sL ≤ F x at ha
    change F x ≤ barrier M m ω sR at hb
    rw [hsL] at ha
    rw [hsR] at hb
    have hp : 0 < μ/2 := by positivity
    have hf := sq_le_sq.mpr ((abs_le.mpr ⟨ha,hb⟩).trans_eq (abs_of_pos hp).symm)
    rw [hRe]; nlinarith
  have hHC : 48*H^2 ≤ μ^2 := by
    rw [hH2]
    nlinarith [mul_le_mul_of_nonneg_right hbig hμ'.le]
  have hW := barrier_wronskian hL hR hIm hJL hJR hnL hnR hH hμ hHC
    hsL' hsR' hwL hwR hforb hcore y
  rw [hH2] at hW
  convert hW using 1
  have hnC : C ≠ 0 := hC.ne'
  have hnμ : μ ≠ 0 := hμ'.ne'
  field_simp

end
end ExtremalKerr.Radial.Entire
