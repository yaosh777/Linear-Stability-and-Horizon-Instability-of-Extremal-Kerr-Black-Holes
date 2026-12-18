import ExtremalKerr.CriticalEndpoint
import ExtremalKerr.KerrWronskianBound

/-! The normalized scalar Green kernel at bounded complex frequencies.
The observation radius lies in a fixed shell and the source radius can
approach either endpoint. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set

/-- The radial Green kernel grows at most polynomially in the reciprocals
of the endpoint frequencies. The estimate holds for every normalized
choice of the ingoing and outgoing states and is uniform in the source
radius, including the horizon limit. -/
theorem kerrGreen_realShell_polynomial {M K B : ℝ}
    (hM : 0 < M) (hK : 1 ≤ K) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ {m E S : ℝ} {ζ : ℂ},
      0 ≤ E → 0 ≤ S → S ≤ 1 → 0 < ζ.im → |m| ≤ K → ‖ζ‖ ≤ K →
      ‖angularValue M m E S ζ‖ ≤ K →
      ∀ (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ),
      ∀ {y : ℝ}, |y| ≤ B → ∀ x : ℝ,
        ‖(H.state (min y x:ℝ)).1 * (G.state (max y x:ℝ)).1 /
            wr (H.state 0).1 (H.state 0).2 (G.state 0).1 (G.state 0).2‖ ≤
          D / ((‖ζ‖ * ‖kappa M m ζ‖)^N * Real.sqrt (‖ζ‖ * ‖kappa M m ζ‖)) := by
  let L := frequencyScale M K
  have hL : 1 ≤ L := by
    have hc : 1 ≤ 2+2*M^2+3*M := by nlinarith [sq_nonneg M]
    exact hK.trans (le_mul_of_one_le_left (zero_le_one.trans hK) hc)
  let W₀ := 2*wronskianConstant M L
  have hW₀ : 0 < W₀ := mul_pos (by norm_num) (wronskianConstant_pos hM hL)
  obtain ⟨C,hC,N,hState⟩ := logEnd_realShell_polynomial hL hB
  refine ⟨C^2/W₀, by positivity, N,?_⟩
  intro m E S ζ hE hS₀ hS hζ hm hζB hl H G y hy x
  let κ := kappa M m ζ
  let b := 2*(M:ℂ)*ζ
  let lam := angularValue M m E S ζ
  have hκ : 0 < κ.im := by dsimp only [κ]; rw [kappa_im]; positivity
  have hb : 0 ≤ b.im := by dsimp only [b]; rw [b_im]; positivity
  have hζn : ζ ≠ 0 := by intro h; simp [h] at hζ
  have hκn : κ ≠ 0 := by intro h; simp [h] at hκ
  have hP := bounded_parameters hM.le hK hζB hm hl
  have hQH (u : ℝ) :
      logQ M m E S ζ (((-1:ℝ)*u:ℝ):ℂ) =
        (κ*(Real.exp u:ℂ)+b+ζ/(Real.exp u:ℂ))^2-lam-1/4 := by
    simp only [logQ,Radial.potential,neg_one_mul,ofReal_neg,Complex.exp_neg,← ofReal_exp]
    simp only [κ,b,lam,div_eq_mul_inv,inv_inv]
    ring
  have hQG (u : ℝ) :
      logQ M m E S ζ (((1:ℝ)*u:ℝ):ℂ) =
        (ζ*(Real.exp u:ℂ)+b+κ/(Real.exp u:ℂ))^2-lam-1/4 := by
    simp only [logQ,Radial.potential,one_mul,← ofReal_exp,κ,b,lam]
  have hH := (hState H (by norm_num) hκ hb hP.horizon hP.coulomb hP.frequency hP.angular hQH).2
  have hG := (hState G (by norm_num) hζ hb hP.frequency hP.coulomb hP.horizon hP.angular hQG).2
  have hHy : -B ≤ (-1:ℝ) * min y x := by linarith [(abs_le.mp hy).2,min_le_left y x]
  have hGy : -B ≤ (1:ℝ) * max y x := by linarith [(abs_le.mp hy).1,le_max_left y x]
  let W := wr (H.state 0).1 (H.state 0).2 (G.state 0).1 (G.state 0).2
  have hW : W₀*Real.sqrt (‖ζ‖*‖κ‖) ≤ ‖W‖ :=
    closed_upper_wronskian hM hE hS₀ hS hζ.le hζn hκn hP H G 0
  have hw : 0 < W₀*Real.sqrt (‖ζ‖*‖κ‖) := mul_pos hW₀
    (Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr hζn) (norm_pos_iff.mpr hκn)))
  change ‖(H.state _).1*(G.state _).1/W‖ ≤ _
  rw [norm_div,norm_mul]
  calc
    _ ≤ (C/‖κ‖^N)*(C/‖ζ‖^N)/(W₀*Real.sqrt (‖ζ‖*‖κ‖)) :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hw hW |>.trans
        (div_le_div_of_nonneg_right
          (mul_le_mul (hH _ hHy) (hG _ hGy) (norm_nonneg _) (by positivity)) hw.le)
    _ = _ := by
      rw [mul_pow]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

end
end ExtremalKerr.Radial.Entire
