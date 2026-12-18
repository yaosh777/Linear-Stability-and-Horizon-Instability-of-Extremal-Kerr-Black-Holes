import ExtremalKerr.UniformWronskian

/-! The two-threshold quantitative Wronskian estimate for bounded parameters. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex

theorem re_arg_cos (z : ℂ) : z.re = ‖z‖*Real.cos z.arg := by
  have h := congrArg Complex.re (polar z).symm
  simpa only [Radial.phase,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_ofReal_mul_I_re] using h

theorem flat_ray_wronskian {M m E S : ℝ} {ζ : ℂ}
    (hM : 0 < M) (hζ : 0 ≤ ζ.im) (hζn : ζ ≠ 0) (hkn : kappa M m ζ ≠ 0)
    (hψ : meanAngle ζ (kappa M m ζ) = 0 ∨ meanAngle ζ (kappa M m ζ) = Real.pi)
    (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ) (Y : ℂ) :
    2*Real.sqrt (‖ζ‖*‖kappa M m ζ‖) ≤
      ‖wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2‖ := by
  let κ := kappa M m ζ
  have hk : 0 ≤ κ.im := by unfold κ; rw [kappa_im]; positivity
  have hα := arg_nonneg_iff.mpr hζ
  have hβ := arg_nonneg_iff.mpr hk
  have haπ := arg_le_pi ζ
  have hbπ := arg_le_pi κ
  have hEnds : (ζ.arg = 0 ∧ κ.arg = 0) ∨ (ζ.arg = Real.pi ∧ κ.arg = Real.pi) := by
    rcases hψ with h|h
    · change (ζ.arg+κ.arg)/2 = 0 at h
      exact Or.inl ⟨by linarith,by linarith⟩
    · change (ζ.arg+κ.arg)/2 = Real.pi at h
      exact Or.inr ⟨by linarith,by linarith⟩
  have hreal : ζ.im = 0 := by
    rw [im_arg_sin]
    rcases hEnds with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
  have hprod : ζ.re*κ.re = ‖ζ‖*‖κ‖ := by
    rw [re_arg_cos ζ,re_arg_cos κ]
    rcases hEnds with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [h,h']
  obtain ⟨ω,rfl⟩ : ∃ ω : ℝ, ζ = (ω:ℂ) :=
    ⟨ζ.re,Complex.ext rfl (by simpa only [ofReal_im] using hreal)⟩
  have hκre : (kappa M m (ω:ℂ)).re = realKappa M m ω := by rw [kappa_real,ofReal_re]
  change ω*(kappa M m (ω:ℂ)).re = ‖(ω:ℂ)‖*‖kappa M m (ω:ℂ)‖ at hprod
  rw [hκre] at hprod
  have hp : 0 < ω*realKappa M m ω := by
    rw [hprod]
    exact mul_pos (norm_pos_iff.mpr hζn) (norm_pos_iff.mpr hkn)
  rw [← hprod]
  exact real_wronskian_lower hp H G Y

theorem closed_upper_wronskian {M m E S L : ℝ} {ζ : ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS₀ : 0 ≤ S) (hS : S ≤ 1) (hζ : 0 ≤ ζ.im)
    (hζn : ζ ≠ 0) (hkn : kappa M m ζ ≠ 0)
    (hB : ParameterBounds M m E S ζ L)
    (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ) (Y : ℂ) :
    2*wronskianConstant M L*Real.sqrt (‖ζ‖*‖kappa M m ζ‖) ≤
      ‖wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2‖ := by
  let ψ := meanAngle ζ (kappa M m ζ)
  have hk : 0 ≤ (kappa M m ζ).im := by rw [kappa_im]; positivity
  have hψ₀ : 0 ≤ ψ := by unfold ψ meanAngle; linarith [arg_nonneg_iff.mpr hζ,arg_nonneg_iff.mpr hk]
  have hψπ : ψ ≤ Real.pi := by unfold ψ meanAngle; linarith [arg_le_pi ζ,arg_le_pi (kappa M m ζ)]
  by_cases hψ : ψ = 0 ∨ ψ = Real.pi
  · apply le_trans _ (flat_ray_wronskian hM hζ hζn hkn hψ H G Y)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (wronskianConstant_le_one M L) (show 0 ≤ (2:ℝ) by norm_num))
      (Real.sqrt_nonneg (‖ζ‖*‖kappa M m ζ‖))
  · exact positive_height_wronskian hM hE hS₀ hS hζ hζn hkn hB
      (lt_of_le_of_ne hψ₀ (fun h => hψ (Or.inl h.symm)))
      (lt_of_le_of_ne hψπ (fun h => hψ (Or.inr h))) H G Y

/-- For fixed positive mass and a bounded frequency, azimuthal number
and separation constant, the normalized Wronskian is bounded away
from zero by a single multiple of the geometric mean of the two
endpoint frequencies. Both critical frequencies may be approached. -/
theorem bounded_parameter_wronskian {M K : ℝ} (hM : 0 < M) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m E S : ℝ) (ζ : ℂ), 0 ≤ E → 0 ≤ S → S ≤ 1 → 0 ≤ ζ.im →
        ζ ≠ 0 → kappa M m ζ ≠ 0 → |m| ≤ K → ‖ζ‖ ≤ K →
        ‖angularValue M m E S ζ‖ ≤ K →
        ∃ (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ), ∀ Y : ℂ,
          C*Real.sqrt (‖ζ‖*‖kappa M m ζ‖) ≤
            ‖wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2‖ := by
  let L := frequencyScale M K
  have hL : 1 ≤ L := by
    have h : 1 ≤ 2+2*M^2+3*M := by nlinarith [sq_nonneg M]
    exact hK.trans (le_mul_of_one_le_left (zero_le_one.trans hK) h)
  refine ⟨2*wronskianConstant M L,mul_pos (by norm_num) (wronskianConstant_pos hM hL),?_⟩
  intro m E S ζ hE hS₀ hS hζ hζn hk hm hz hl
  have hB := bounded_parameters hM.le hK hz hm hl
  have hb : 0 ≤ (2*(M:ℂ)*ζ).im := by rw [b_im]; positivity
  obtain ⟨H⟩ := horizon_end (E := E) (S := S) hk hb
  obtain ⟨G⟩ := infinity_end (M := M) (m := m) (E := E) (S := S) hζn hb
  exact ⟨H,G,fun Y => closed_upper_wronskian hM hE hS₀ hS hζ hζn hk hB H G Y⟩

end
end ExtremalKerr.Radial.Entire
