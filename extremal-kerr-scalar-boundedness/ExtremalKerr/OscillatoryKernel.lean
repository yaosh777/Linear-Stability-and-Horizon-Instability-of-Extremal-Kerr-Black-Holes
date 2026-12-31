import ExtremalKerr.BarrierGreenReduction

/-! The same-side and opposite-side estimates from one-point turning amplitudes. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section

theorem mixed_turning_scale {s t C₀ μ T c d W : ℝ}
    (hS : s ≤ C₀*(1+μ)) (hT : 1 ≤ t) (hC₀ : 0 ≤ C₀)
    (hc : 0 < c) (hd : 0 < d) (hW : c ≤ W) (hGrowth : T ≤ μ → d*Real.exp (μ/12) ≤ W) :
    s ≤ (C₀*max ((1+T)/c) (12/d))*t*W := by
  have hw : 0 < W := hc.trans_le hW
  have ht : 0 ≤ t := zero_le_one.trans hT
  have htw : W ≤ t*W := le_mul_of_one_le_left hw.le hT
  by_cases h : T ≤ μ
  · have hExp := Real.add_one_le_exp (μ/12)
    have h1 : 1+μ ≤ 12*Real.exp (μ/12) := by linarith
    have h2 : Real.exp (μ/12) ≤ W/d := (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact hGrowth h)
    have hr : 1+μ ≤ max ((1+T)/c) (12/d)*(t*W) := calc
      _ ≤ 12*Real.exp (μ/12) := h1
      _ ≤ 12*(W/d) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (12/d)*W := by ring
      _ ≤ (12/d)*(t*W) := mul_le_mul_of_nonneg_left htw (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg ht hw.le)
    exact hS.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr hC₀)
  · have hLT : μ ≤ T := le_of_not_ge h
    have hmax : 0 ≤ max ((1+T)/c) (12/d) := (by positivity : 0 ≤ 12/d).trans (le_max_right _ _)
    have hr : 1+μ ≤ max ((1+T)/c) (12/d)*(t*W) := calc
      _ ≤ 1+T := by linarith
      _ = ((1+T)/c)*c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ max ((1+T)/c) (12/d)*c := mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hW.trans htw) hmax
    exact hS.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr hC₀)

theorem weighted_oscillatory_pairs {H G : ℝ → ℂ} {W : ℂ} {a b P L R C : ℝ}
    {weight : ℝ → ℝ} (hab : a ≤ b) (hP : 0 ≤ P) (hL : 0 < L) (hR : 0 < R)
    (hC : 0 ≤ C) (hW : W ≠ 0) (hWeight : ∀ y, 0 ≤ weight y)
    (hHL : ∀ y ≤ a, L*‖H y‖ ≤ P ∧ weight y*‖H y‖ ≤ P*L)
    (hGR : ∀ y ≥ b, R*‖G y‖ ≤ P ∧ weight y*‖G y‖ ≤ P*R)
    (hSameL : ∀ y x, ‖greenKernel H G W y x‖ ≤ C*‖H y‖*‖H x‖)
    (hSameR : ∀ y x, ‖greenKernel H G W y x‖ ≤ C*‖G y‖*‖G x‖)
    (hMixedL : L ≤ C*R*‖W‖) (hMixedR : R ≤ C*L*‖W‖)
    {y x : ℝ} (hy : barrierExterior a b y) (hx : barrierExterior a b x) :
    weight y*‖greenKernel H G W y x‖ ≤ C*P^2 := by
  have mul_cancel {l f g w : ℝ} (hl : 0 < l) (hf : l*g ≤ P) (hg : w*f ≤ P*l)
      (hpos : 0 ≤ l*g) : (w*f)*g ≤ P^2 := by
    apply (mul_le_mul_iff_right₀ hl).mp
    have h := mul_le_mul hg hf hpos (mul_nonneg hP hl.le)
    convert h using 1 <;> ring
  have mixed {l r f g w : ℝ} (hr : 0 < r) (hf : r*g ≤ P) (hg : w*f ≤ P*l)
      (hpos : 0 ≤ r*g) (hl : 0 ≤ l) (hM : l ≤ C*r*‖W‖) :
      w*(f*g/‖W‖) ≤ C*P^2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (norm_pos_iff.mpr hW)).mpr
    apply (mul_le_mul_iff_right₀ hr).mp
    calc
      _ = (w*f)*(r*g) := by ring
      _ ≤ (P*l)*P := mul_le_mul hg hf hpos (mul_nonneg hP hl)
      _ = P^2*l := by ring
      _ ≤ P^2*(C*r*‖W‖) := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
      _ = _ := by ring
  rcases hy with hy|hy <;> rcases hx with hx|hx
  · have hh := mul_cancel hL (hHL x hx).1 (hHL y hy).2 (mul_nonneg hL.le (norm_nonneg _))
    calc
      _ ≤ weight y*(C*‖H y‖*‖H x‖) := mul_le_mul_of_nonneg_left (hSameL y x) (hWeight y)
      _ = C*((weight y*‖H y‖)*‖H x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hC
  · rw [kernel_on_left (hy.trans (hab.trans hx)),norm_div,norm_mul]
    exact mixed hR (hGR x hx).1 (hHL y hy).2 (mul_nonneg hR.le (norm_nonneg _)) hL.le hMixedL
  · rw [kernel_on_right (hx.trans (hab.trans hy)),norm_div,norm_mul,mul_comm ‖H x‖ ‖G y‖]
    exact mixed hL (hHL x hx).1 (hGR y hy).2 (mul_nonneg hL.le (norm_nonneg _)) hR.le hMixedR
  · have hh := mul_cancel hR (hGR x hx).1 (hGR y hy).2 (mul_nonneg hR.le (norm_nonneg _))
    calc
      _ ≤ weight y*(C*‖G y‖*‖G x‖) := mul_le_mul_of_nonneg_left (hSameR y x) (hWeight y)
      _ = C*((weight y*‖G y‖)*‖G x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hC

end
end ExtremalKerr.Radial.Entire
