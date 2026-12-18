import ExtremalKerr.KerrFluxBounds
import ExtremalKerr.KerrRealFlux
import ExtremalKerr.RealModePair

/-! Uniform separation of the two actual radial endpoint solutions on bounded parameter sets. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex
open scoped ComplexConjugate

def wronskianConstant (M L : ℝ) :=
  min 1 (min (tailConstant M L/8) (2*M*lowFrequency M L*tailConstant M L/(tailStart L+1)))

theorem wronskianConstant_pos {M L : ℝ} (hM : 0 < M) (hL : 1 ≤ L) :
    0 < wronskianConstant M L := by
  have hd := tailConstant_pos M L
  have he := lowFrequency_pos hM.le (zero_le_one.trans hL)
  have hr := (zero_le_one.trans hL).trans_lt (tailStart_gt hL)
  unfold wronskianConstant
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

theorem wronskianConstant_le_one (M L : ℝ) : wronskianConstant M L ≤ 1 := min_le_left _ _

theorem wronskianConstant_le_tail (M L : ℝ) :
    wronskianConstant M L ≤ tailConstant M L/8 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem wronskianConstant_le_cross (M L : ℝ) :
    wronskianConstant M L ≤ 2*M*lowFrequency M L*tailConstant M L/(tailStart L+1) :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem wronskian_of_normalized_flux {M m E S : ℝ} {ζ γ : ℂ} {C : ℝ}
    (hc : 0 < C) (hζ : ζ ≠ 0) (hk : kappa M m ζ ≠ 0)
    (hγ : ‖γ‖ = 1) (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ)
    (x Y : ℂ)
    (hH : C*‖kappa M m ζ‖ ≤ -current γ (H.state x).1 (H.state x).2)
    (hG : C*‖ζ‖ ≤ current γ (G.state x).1 (G.state x).2) :
    2*C*Real.sqrt (‖ζ‖*‖kappa M m ζ‖) ≤
      ‖wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2‖ := by
  have hpH := mul_pos hc (norm_pos_iff.mpr hk)
  have hpG := mul_pos hc (norm_pos_iff.mpr hζ)
  have hH' := neg_pos.mp (hpH.trans_le hH)
  have hG' := hpG.trans_le hG
  rw [entire_wronskian H.equation G.equation Y x]
  apply le_trans _ (wronskian_lower hγ hH' hG')
  have he : (C*‖kappa M m ζ‖)*(C*‖ζ‖) = C^2*(‖ζ‖*‖kappa M m ζ‖) := by ring
  rw [mul_assoc,← Real.sqrt_sq hc.le,← Real.sqrt_mul (sq_nonneg C),← he]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul hH hG hpG.le (neg_nonneg.mpr hH'.le))) (by norm_num)

theorem positive_height_wronskian {M m E S L : ℝ} {ζ : ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS₀ : 0 ≤ S) (hS : S ≤ 1)
    (hζ : 0 ≤ ζ.im) (hζn : ζ ≠ 0) (hkn : kappa M m ζ ≠ 0)
    (hB : ParameterBounds M m E S ζ L)
    (hψ : 0 < meanAngle ζ (kappa M m ζ)) (hψ' : meanAngle ζ (kappa M m ζ) < Real.pi)
    (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ) (Y : ℂ) :
    2*wronskianConstant M L*Real.sqrt (‖ζ‖*‖kappa M m ζ‖) ≤
      ‖wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2‖ := by
  let κ := kappa M m ζ
  let θ := angle ζ κ
  let h := height ζ κ
  let x := line θ 0
  let γ := conj (Radial.phase ζ.arg)
  let d := tailConstant M L
  let p₀ := lowFrequency M L
  let R := tailStart L
  let C := wronskianConstant M L
  have hC : 0 < C := wronskianConstant_pos hM hB.one
  have hd : 0 < d := tailConstant_pos _ _
  have hL : 0 ≤ L := zero_le_one.trans hB.one
  have hp₀ : 0 < p₀ := lowFrequency_pos hM.le hL
  have hpR : 0 < R+1 := by
    have h := tailStart_gt hB.one
    change L < R at h
    linarith
  have heta := eta_frequency (m := m) (ζ := ζ) hM
  have hκ : 0 ≤ κ.im := by unfold κ; rw [kappa_im]; positivity
  have hγ : ‖γ‖ = 1 := by unfold γ; rw [norm_conj,phase_norm]
  have fluxH := end_flux_bounds hM hE hS hζ hζn hB (s := -1) (by norm_num)
    hkn hB.horizon hB.frequency heta.2 (angle_left ζ κ) hψ hψ'
    (fun _ hX => horizon_rayA_ge (ζ := ζ) hkn hX) H
  have fluxG := end_flux_bounds hM hE hS hζ hζn hB (s := 1) (by norm_num)
    hζn hB.frequency hB.horizon heta.1 (angle_right ζ κ) hψ hψ'
    (fun _ hX => infinity_rayA_ge (κ := κ) hζn hX) G
  have fluxH' : (d*‖κ‖/2)*Real.cos θ ≤ -current γ (H.state x).1 (H.state x).2 ∧
      4*M*‖ζ‖*h*(d*‖κ‖)/(R+1) ≤ -current γ (H.state x).1 (H.state x).2 := by
    simpa only [neg_one_mul] using fluxH
  have fluxG' : (d*‖ζ‖/2)*Real.cos θ ≤ current γ (G.state x).1 (G.state x).2 ∧
      4*M*‖ζ‖*h*(d*‖ζ‖)/(R+1) ≤ current γ (G.state x).1 (G.state x).2 := by
    simpa only [one_mul] using fluxG
  by_cases hcos : (1/4:ℝ) ≤ Real.cos θ
  · have hcommon (k : ℂ) : C*‖k‖ ≤ (d*‖k‖/2)*Real.cos θ := by
      apply (mul_le_mul_of_nonneg_right (wronskianConstant_le_tail M L) (norm_nonneg _)).trans
      nlinarith only [mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ d*‖k‖/2)]
    exact wronskian_of_normalized_flux hC hζn hkn hγ H G x Y
      ((hcommon κ).trans fluxH'.1) ((hcommon ζ).trans fluxG'.1)
  · have hcos' : Real.cos θ < (1/4:ℝ) := lt_of_not_ge hcos
    obtain ⟨hh,hc⟩ := small_angle_cos hζ hκ hcos'
    by_cases hp : p₀ ≤ ‖ζ‖
    · have hp' : p₀/2 ≤ ‖ζ‖*h := by
        have he := mul_le_mul hp hh (by norm_num : 0 ≤ (1/2:ℝ)) (norm_nonneg ζ)
        linarith only [he]
      have hcommon (k : ℂ) : C*‖k‖ ≤ 4*M*‖ζ‖*h*(d*‖k‖)/(R+1) := by
        apply (mul_le_mul_of_nonneg_right (wronskianConstant_le_cross M L) (norm_nonneg _)).trans
        change (2*M*p₀*d/(R+1))*‖k‖ ≤ _
        rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hpR]
        nlinarith only [mul_le_mul_of_nonneg_left hp'
          (by positivity : 0 ≤ 4*M*d*‖k‖)]
      exact wronskian_of_normalized_flux hC hζn hkn hγ H G x Y
        ((hcommon κ).trans fluxH'.2) ((hcommon ζ).trans fluxG'.2)
    · have hp' : ‖ζ‖ ≤ lowFrequency M L := le_of_lt (lt_of_not_ge hp)
      have hH := end_real_flux_bound hM hE hS₀ hS hζ hB (s := -1) (by norm_num)
        hkn hB.horizon hB.frequency heta.2 (angle_left ζ κ) hψ hψ'
        (fun _ hX => horizon_rayA_ge (ζ := ζ) hkn hX) hp' hc H
      have hG := end_real_flux_bound hM hE hS₀ hS hζ hB (s := 1) (by norm_num)
        hζn hB.frequency hB.horizon heta.1 (angle_right ζ κ) hψ hψ'
        (fun _ hX => infinity_rayA_ge (κ := κ) hζn hX) hp' hc G
      have hcommon (k : ℂ) : C*‖k‖ ≤ d*‖k‖/2 := by
        apply (mul_le_mul_of_nonneg_right (wronskianConstant_le_tail M L) (norm_nonneg _)).trans
        nlinarith only [mul_nonneg hd.le (norm_nonneg k)]
      exact wronskian_of_normalized_flux hC hζn hkn (by simp : ‖(-I:ℂ)‖ = 1) H G x Y
        ((hcommon κ).trans (by simpa only [neg_one_mul] using hH))
        ((hcommon ζ).trans (by simpa only [one_mul] using hG))

end
end ExtremalKerr.Radial.Entire
