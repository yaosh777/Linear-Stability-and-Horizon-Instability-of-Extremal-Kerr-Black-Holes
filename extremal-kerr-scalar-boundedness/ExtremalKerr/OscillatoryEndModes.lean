import ExtremalKerr.OscillatoryEndGeometry
import ExtremalKerr.HighSuperradiance

/-! Transferring the normalized endpoint envelopes to both turning coordinates. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter

theorem TurningMatch.sqrt_scale_le_of_height_eq {f₀ c d μ L : ℝ}
    (m : TurningMatch (turningPotential f₀ c d μ) L) (he : f₀ = μ)
    (hμ : 0 ≤ μ) (hc : 0 ≤ c) (hcd : 0 ≤ c+d) (hsize : c+max d 0 ≤ 8*f₀) :
    Real.sqrt m.scale ≤ 30*(1+μ) := by
  subst f₀
  have hH : 0 ≤ m.scale := zero_le_one.trans m.scale_ge
  have hs : Real.sqrt m.scale ≤ m.scale := by
    have hh : (Real.sqrt m.scale)^2 ≤ m.scale^2 := by
      rw [Real.sq_sqrt hH]
      nlinarith [mul_nonneg hH (sub_nonneg.mpr m.scale_ge)]
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hH] using sq_le_sq.mp hh
  exact hs.trans (m.scale_le_at_turning hμ hc hcd hsize)

theorem OscillatoryEnds.endpoint_amplitudes {A b C μ : ℝ} (O : OscillatoryEnds A b C μ)
    (hA : 0 < A) {H dH G dG : ℝ → ℂ}
    (hH : Solves (fun t => ((expProfile A b C t^2-μ^2:ℝ):ℂ)) H dH)
    (hG : Solves (fun t => ((expProfile A b C t^2-μ^2:ℝ):ℂ)) G dG)
    (hFarH : ∀ᶠ t in atTop, ‖H (-t)‖^2 ≤ 4/(|C| * Real.exp t) ∧ ‖dH (-t)‖^2 ≤ 4*(|C| * Real.exp t))
    (hFarG : ∀ᶠ t in atTop, ‖G t‖^2 ≤ 4/(A*Real.exp t) ∧ ‖dG t‖^2 ≤ 4*(A*Real.exp t)) :
    ∃ l r : ℝ, 1 ≤ l ∧ 1 ≤ r ∧ (0 < C → l = r) ∧
      (C < 0 → l ≤ 30*(1+μ) ∧ r ≤ 30*(1+μ)) ∧
      (∀ y ≤ O.left, l*‖H y‖ ≤ profileAmplitudeConstant*barrierLogFactor A C μ ∧
        Real.sqrt (1+radialWeight A C y)*‖H y‖ ≤ (profileAmplitudeConstant*barrierLogFactor A C μ)*l) ∧
      (∀ y ≥ O.right, r*‖G y‖ ≤ profileAmplitudeConstant*barrierLogFactor A C μ ∧
        Real.sqrt (1+radialWeight A C y)*‖G y‖ ≤ (profileAmplitudeConstant*barrierLogFactor A C μ)*r) := by
  let a := O.left
  let z := O.right
  let AL := |C| * Real.exp (-a)
  let BL := leftProfileSign C*b
  let CL := leftProfileSign C*A*Real.exp a
  let AR := A*Real.exp z
  let CR := C*Real.exp (-z)
  let q := fun t : ℝ => ((expProfile A b C t^2-μ^2:ℝ):ℂ)
  have hDL : OutwardTurningData AL BL CL μ := O.left_data
  have hDR : OutwardTurningData AR b CR μ := O.right_data
  obtain ⟨mR⟩ := hDR.matching_exists
  have hML : ∃ mL : TurningMatch (turningPotential (AL+BL+CL) (AL-CL) (AL+CL) μ)
      (10*barrierLogFactor AL CL μ), 0 < C → mL.scale = mR.scale := by
    by_cases hC : 0 < C
    · obtain ⟨hl,hb,hr⟩ := O.positive_symmetry hC
      have hl' : AL = AR := hl
      have hb' : BL = b := hb
      have hr' : CL = CR := hr
      rw [hl',hb',hr']
      exact ⟨mR,fun _ => rfl⟩
    · obtain ⟨mL⟩ := hDL.matching_exists
      exact ⟨mL,fun hc => (hC hc).elim⟩
  obtain ⟨mL,hm⟩ := hML
  let uL := fun t => H (-t+a)
  let vL := fun t => -dH (-t+a)
  let uR := fun t => G (t+z)
  let vR := fun t => dG (t+z)
  have hQL t : ((expProfile AL BL CL t^2-μ^2:ℝ):ℂ) = q (-t+a) := by
    dsimp only [AL,BL,CL,q]
    rw [outward_left_profile,mul_pow,left_profile_sign_sq,one_mul]
  have hQR t : ((expProfile AR b CR t^2-μ^2:ℝ):ℂ) = q (t+z) := by
    dsimp only [AR,CR,q]
    rw [outward_right_profile]
  have hl : Solves (fun t => ((expProfile AL BL CL t^2-μ^2:ℝ):ℂ)) uL vL := by
    simpa only [hQL,uL,vL] using sols_reflected (sols_shifted hH a)
  have hr : Solves (fun t => ((expProfile AR b CR t^2-μ^2:ℝ):ℂ)) uR vR := by
    simpa only [hQR,uR,vR] using sols_shifted hG z
  have hfl : ∀ᶠ t in atTop, ‖uL t‖^2 ≤ 4/(AL*Real.exp t) ∧ ‖vL t‖^2 ≤ 4*(AL*Real.exp t) := by
    have ht := (tendsto_atTop_add_const_right _ (-a) tendsto_id).eventually hFarH
    filter_upwards [ht] with t ht
    have he : |C| * Real.exp (t+ -a) = AL*Real.exp t := by dsimp [AL]; rw [Real.exp_add]; ring
    simpa only [Function.comp_apply,id_eq,he,neg_add,neg_neg,uL,vL,norm_neg] using ht
  have hfr : ∀ᶠ t in atTop, ‖uR t‖^2 ≤ 4/(AR*Real.exp t) ∧ ‖vR t‖^2 ≤ 4*(AR*Real.exp t) := by
    have ht := (tendsto_atTop_add_const_right _ z tendsto_id).eventually hFarG
    filter_upwards [ht] with t ht
    have he : A*Real.exp (t+z) = AR*Real.exp t := by dsimp [AR]; rw [Real.exp_add]; ring
    simpa only [Function.comp_apply,id_eq,he,uR,vR] using ht
  have hLenL : barrierLogFactor AL CL μ = barrierLogFactor A C μ := by
    dsimp only [AL,CL,barrierLogFactor]
    rw [outward_left_product hA.le]
  have hLenR : barrierLogFactor AR CR μ = barrierLogFactor A C μ := by
    dsimp only [AR,CR,barrierLogFactor]
    rw [outward_right_product]
  refine ⟨Real.sqrt mL.scale,Real.sqrt mR.scale,?_,?_,?_,?_,?_,?_⟩
  · exact Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt mL.scale_ge)
  · exact Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt mR.scale_ge)
  · intro hp
    rw [hm hp]
  · intro hn
    have hs : leftProfileSign C = -1 := ite_eq_right hn.not_ge
    have hCL : CL < 0 := by dsimp only [CL]; rw [hs]; nlinarith [mul_pos hA (Real.exp_pos a)]
    have hCR : CR < 0 := mul_neg_of_neg_of_pos hn (Real.exp_pos _)
    exact ⟨mL.sqrt_scale_le_of_height_eq (hDL.negative_data hCL).1 hDL.height_pos.le
      (sub_nonneg.mpr hDL.outward) (by linarith [hDL.leading_pos]) hDL.coefficient_size,
      mR.sqrt_scale_le_of_height_eq (hDR.negative_data hCR).1 hDR.height_pos.le
      (sub_nonneg.mpr hDR.outward) (by linarith [hDR.leading_pos]) hDR.coefficient_size⟩
  · intro y hy
    have hW := outward_weighted_amplitudes hDL mL hl hfl (t := a-y) (by linarith)
    have he : -(a-y)+a = y := by ring
    simpa only [hLenL,uL,he,AL,CL,outward_left_weight hA.le] using hW
  · intro y hy
    have hW := outward_weighted_amplitudes hDR mR hr hfr (t := y-z) (by linarith)
    have he : y-z+z = y := by ring
    simpa only [hLenR,uR,he,AR,CR,outward_right_weight] using hW

end
end ExtremalKerr.Radial.Entire
