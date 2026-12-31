import ExtremalKerr.OscillatoryEndModes
import ExtremalKerr.OscillatoryKernel

/-! The all-radius weighted Green estimate for the real scalar radial profile. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter

theorem profile_real_green_uniform {c₀ d₀ T C₀ : ℝ} (hc₀ : 0 < c₀) (hd₀ : 0 < d₀) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {A b C μ : ℝ}, 0 < A → C ≠ 0 → 0 ≤ b → 1/2 ≤ μ →
    (C < 0 → b ≤ 2*μ ∧ -4*A*C ≤ 2*μ^2) →
    ∀ {H dH G dG : ℝ → ℂ},
    Solves (fun t => ((expProfile A b C t^2-μ^2:ℝ):ℂ)) H dH →
    Solves (fun t => ((expProfile A b C t^2-μ^2:ℝ):ℂ)) G dG →
    (∀ᶠ t in atTop, ‖H (-t)‖^2 ≤ 4/(|C| * Real.exp t) ∧ ‖dH (-t)‖^2 ≤ 4*(|C| * Real.exp t)) →
    (∀ᶠ t in atTop, ‖G t‖^2 ≤ 4/(A*Real.exp t) ∧ ‖dG t‖^2 ≤ 4*(A*Real.exp t)) →
    ∀ {W : ℂ}, c₀ ≤ ‖W‖ →
    (C < 0 → T ≤ μ → d₀*Real.exp (μ/12) ≤ ‖W‖) →
    (∀ t, wr (H t) (dH t) (G t) (dG t) = W) →
    (∀ x y, ‖greenKernel H G W y x‖ ≤ C₀*‖H y‖*‖H x‖) →
    (∀ x y, ‖greenKernel H G W y x‖ ≤ C₀*‖G y‖*‖G x‖) →
    ∀ x y, (1+Real.sqrt (radialWeight A C y)+Real.sqrt (radialWeight A C x))*‖greenKernel H G W y x‖ ≤
      K*barrierLogFactor A C μ^2 := by
  let C₁ := max C₀ (max c₀⁻¹ (30*max ((1+T)/c₀) (12/d₀)))
  have hC₁₀ : c₀⁻¹ ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : 0 < C₁ := (inv_pos.mpr hc₀).trans_le hC₁₀
  have hC₁₁ : 30*max ((1+T)/c₀) (12/d₀) ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
  let E := C₁*profileAmplitudeConstant^2
  let K := 3*(7*dirichletWeightConstant+(2+4*poissonWeightConstant)*E)
  have hE : 0 ≤ E := mul_nonneg hC₁.le (sq_nonneg _)
  have hK : 0 < K := by
    dsimp [K]
    positivity [dirichlet_weight_constant_pos,poisson_weight_constant_pos]
  refine ⟨K,hK,?_⟩
  intro A b C μ hA hC hb hμ hneg H dH G dG hH hG hFarH hFarG W hW hWexp hWconst hSameL hSameR x y
  obtain ⟨O⟩ := exists_oscillatory_ends hA hC hb hμ hneg
  obtain ⟨l,r,hl,hr,hEq,hm,hAmpL,hAmpR⟩ := O.endpoint_amplitudes hA hH hG hFarH hFarG
  have hW₀ := hc₀.trans_le hW
  have hmix : l ≤ C₁*r*‖W‖ ∧ r ≤ C₁*l*‖W‖ := by
    rcases lt_or_gt_of_ne hC with hn|hp
    · have h₁ := mixed_turning_scale (hm hn).1 hr (by norm_num) hc₀ hd₀ hW (hWexp hn)
      have h₂ := mixed_turning_scale (hm hn).2 hl (by norm_num) hc₀ hd₀ hW (hWexp hn)
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁₁
        (zero_le_one.trans hr)) (norm_nonneg _)),h₂.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁₁ (zero_le_one.trans hl)) (norm_nonneg _))⟩
    · have hInv := mul_le_mul_of_nonneg_right hC₁₀ (norm_nonneg W)
      have hLo := mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr hc₀.le)
      have hR : 1 ≤ C₁*‖W‖ := by rw [inv_mul_cancel₀ hc₀.ne'] at hLo; exact hLo.trans hInv
      rw [hEq hp]
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hR (zero_le_one.trans hr)]
  let P := profileAmplitudeConstant*barrierLogFactor A C μ
  have hP : 0 ≤ P := mul_nonneg profile_amplitude_constant_pos.le
    (zero_le_one.trans (barrier_log_factor_ge_one hA hC (by linarith)))
  have hOut (s t : ℝ) (hs : barrierExterior O.left O.right s) (ht : barrierExterior O.left O.right t) :
      Real.sqrt (1+radialWeight A C s)*‖greenKernel H G W s t‖ ≤ E*barrierLogFactor A C μ^2 := by
    have h := weighted_oscillatory_pairs O.ordered hP
      (zero_lt_one.trans_le hl) (zero_lt_one.trans_le hr) hC₁.le (norm_pos_iff.mp hW₀)
      (fun u => Real.sqrt_nonneg (1+radialWeight A C u)) hAmpL hAmpR
      (fun y x => (hSameL x y).trans (by
        have h₁ := mul_le_mul_of_nonneg_right (show C₀ ≤ C₁ from le_max_left _ _) (norm_nonneg (H y))
        exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg (H x))))
      (fun y x => (hSameR x y).trans (by
        have h₁ := mul_le_mul_of_nonneg_right (show C₀ ≤ C₁ from le_max_left _ _) (norm_nonneg (G y))
        exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg (G x))))
      hmix.1 hmix.2 hs ht
    convert h using 1
    dsimp only [E,P]
    ring
  by_cases haz : O.left < O.right
  · have hHol : Differentiable ℂ (profilePotential A b C μ) := by unfold profilePotential; fun_prop
    have hQ := profile_potential_on_axis A b C μ
    have hhH : Solves (fun t : ℝ => profilePotential A b C μ t) H dH := by simpa only [hQ] using hH
    have hhG : Solves (fun t : ℝ => profilePotential A b C μ t) G dG := by simpa only [hQ] using hG
    exact weighted_kernel_across_barrier hA hC hb (by linarith) (fun h => ⟨(hneg h).1,by
      rw [abs_of_neg h]; linarith [(hneg h).2]⟩) haz (O.profile_bound haz)
      (O.positive_endpoints haz) hHol hQ hhH hhG (norm_pos_iff.mp hW₀) hWconst hE hOut y x
  · have he := le_antisymm O.ordered (le_of_not_gt haz)
    have ho (t : ℝ) : barrierExterior O.left O.right t := by rw [← he]; exact le_total t _
    have hObs := hOut y x (ho y) (ho x)
    have hSrc := hOut x y (ho x) (ho y)
    have hsym : greenKernel H G W x y = greenKernel H G W y x := by rw [greenKernel,greenKernel,min_comm,max_comm]
    rw [hsym] at hSrc
    have h1 : 1 ≤ Real.sqrt (1+radialWeight A C y) := Real.sqrt_one.ge.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (radial_weight_pos hA).le))
    have h2 : Real.sqrt (radialWeight A C y) ≤ Real.sqrt (1+radialWeight A C y) := Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (radialWeight A C x) ≤ Real.sqrt (1+radialWeight A C x) := Real.sqrt_le_sqrt (by linarith)
    have hC_E : 3*E ≤ K := by
      dsimp [K]
      linarith [dirichlet_weight_constant_pos,mul_nonneg poisson_weight_constant_pos.le hE]
    calc
      _ ≤ (Real.sqrt (1+radialWeight A C y)+Real.sqrt (1+radialWeight A C y)+
          Real.sqrt (1+radialWeight A C x))*‖greenKernel H G W y x‖ :=
        mul_le_mul_of_nonneg_right (add_le_add (add_le_add h1 h2) h3) (norm_nonneg _)
      _ ≤ 3*E*barrierLogFactor A C μ^2 := by linarith only [hObs,hSrc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC_E (sq_nonneg _)

end
end ExtremalKerr.Radial.Entire
