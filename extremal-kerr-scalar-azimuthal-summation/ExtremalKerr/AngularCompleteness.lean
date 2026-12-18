import ExtremalKerr.AngularContour
import ExtremalKerr.AngularTruncationGeometry

/-! Strong convergence of the expanding angular contour projections. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology Classical ENNReal

theorem normalizedCircle_norm_le_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) {r : ℝ} (hr : 0 ≤ r) :
    ‖normalizedCircle f 0 r‖ ≤ r/(2*π)*(∫ t in (0:ℝ)..2*π, ‖f (circleMap 0 r t)‖) := by
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun t : ℝ =>
    deriv (circleMap 0 r) t • f (circleMap 0 r t)) Real.two_pi_pos.le
  simp only [norm_smul,deriv_circleMap,norm_mul,norm_circleMap_zero,norm_I,mul_one,
    abs_of_nonneg hr,intervalIntegral.integral_const_mul] at h
  unfold normalizedCircle circleIntegral
  rw [norm_smul,norm_inv,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_ofNat,div_eq_mul_inv]
  simp only [deriv_circleMap]
  calc
    _ ≤ (2*π)⁻¹*(r*∫ t in (0:ℝ)..2*π, ‖f (circleMap 0 r t)‖) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = _ := by rw [← mul_assoc,mul_comm (2*π)⁻¹ r]

private theorem integral_inverse_square (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    (∫ t in (0:ℝ)..π, ((s+c*t)^2)⁻¹) ≤ (c*s)⁻¹ := by
  let F := fun t : ℝ => -c⁻¹*(s+c*t)⁻¹
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) π) : HasDerivAt F (((s+c*t)^2)⁻¹) t := by
    have hst : 0 < s+c*t := hs.trans_le (le_add_of_nonneg_right (mul_nonneg hc.le ht.1))
    have hh := ((((hasDerivAt_id t).const_mul c).const_add s).inv hst.ne').const_mul (-c⁻¹)
    apply (hh.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
    dsimp only [id]
    field_simp [hc.ne',hst.ne']
  have hh : ContinuousOn (fun t : ℝ => ((s+c*t)^2)⁻¹) (Icc (0:ℝ) π) :=
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2).inv₀
      (fun t ht => pow_ne_zero _ (hs.trans_le
        (le_add_of_nonneg_right (mul_nonneg hc.le ht.1))).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) (hh.intervalIntegrable_of_Icc Real.pi_pos.le)]
  have h0 : F 0 = -(c*s)⁻¹ := by simp [F,mul_comm]
  have hπ : F π ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hc.le)) (by positivity)
  rw [h0]
  linarith

private theorem folded_inverse_square_continuous (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ContinuousOn (fun t => ((s+c*foldedAngle t)^2)⁻¹) (Icc (0:ℝ) (2*π)) := by
  have ha : Continuous foldedAngle := continuous_id.min (continuous_const.sub continuous_id)
  exact ((continuousOn_const.add (continuousOn_const.mul ha.continuousOn)).pow 2).inv₀
    (fun t ht => pow_ne_zero _ (hs.trans_le
      (le_add_of_nonneg_right (mul_nonneg hc.le (foldedAngle_nonneg ht)))).ne')

theorem integral_folded_inverse_square (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    (∫ t in (0:ℝ)..2*π, ((s+c*foldedAngle t)^2)⁻¹) ≤ 2/(c*s) := by
  let g := fun t : ℝ => ((s+c*foldedAngle t)^2)⁻¹
  let f := fun t : ℝ => ((s+c*t)^2)⁻¹
  have hp : π ≤ 2*π := by linarith [Real.pi_pos]
  have hg : ContinuousOn g (Icc (0:ℝ) (2*π)) := folded_inverse_square_continuous s c hs hc
  have hI₁ := (hg.mono (Icc_subset_Icc le_rfl hp)).intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le
  have hI₂ := (hg.mono (Icc_subset_Icc Real.pi_pos.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) hp
  have he₁ : (∫ t in (0:ℝ)..π, g t) = ∫ t in (0:ℝ)..π, f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le Real.pi_pos.le]
    intro t ht
    have hm : min t (2*π-t) = t := min_eq_left (by linarith [ht.2])
    simp only [g,f,foldedAngle,hm]
  have he₂ : (∫ t in π..2*π, g t) = ∫ t in (0:ℝ)..π, f t := by
    calc
      _ = ∫ t in π..2*π, f (2*π-t) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hp]
        intro t ht
        have hm : min t (2*π-t) = 2*π-t := min_eq_right (by linarith [ht.1])
        simp only [g,f,foldedAngle,hm]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left]
        rw [sub_self,show 2*π-π = π by ring]
  change (∫ t in (0:ℝ)..2*π, g t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂,he₁,he₂,div_eq_mul_inv]
  have hh := integral_inverse_square s c hs hc
  unfold f
  linarith

/-- The contour centered at zero and midway between two successive spherical eigenvalues. -/
def cumulativeAngularContour (m : ℤ) (V : CoefficientEnd) (n : ℕ) : CoefficientEnd :=
  normalizedCircle (angularResolvent m V) 0 (midpointRadius m n)

theorem cumulativeAngularContour_close (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : ‖V‖*(midpointMargin m n)⁻¹ ≤ 1/2) :
    ‖cumulativeAngularContour m V n-coordinateProjection (Iic n)‖ ≤ 8*‖V‖/(midpointMargin m n) := by
  let s := midpointMargin m n
  let R := midpointRadius m n
  let c := R/π
  have hs := midpointMargin_pos m n
  have hR := midpointRadius_pos m n
  have hc : 0 < c := div_pos hR Real.pi_pos
  have hSep {z : ℂ} (hz : z ∈ sphere 0 R) : uniformlySeparated m z :=
    ⟨s,hs,midpoint_sphere_gap m n hz⟩
  have hN {z : ℂ} (hz : z ∈ sphere 0 R) : ‖V*freeResolvent m z‖ ≤ 1/2 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (freeResolvent_bound hs (midpoint_sphere_gap m n hz))
      (norm_nonneg _)).trans hSmall)
  have hF : ContinuousOn (freeResolvent m) (sphere 0 R) :=
    (freeResolvent_hol m).continuousOn.mono (fun _ hz => hSep hz)
  have hG : ContinuousOn (angularResolvent m V) (sphere 0 R) := by
    intro z hz
    exact (angularResolvent_differentiableAt (ν := id) (V := fun _ => V)
      differentiableAt_id (differentiableAt_const V) (hSep hz)
      (neumannFactor_unit ((hN hz).trans_lt (by norm_num)))).continuousAt.continuousWithinAt
  have hSel : {j | (sphericalValue m j : ℂ) ∈ ball 0 R} = Iic n := by
    ext j
    simp only [mem_ofPred_eq,mem_Iic,mem_ball,dist_zero_right,Complex.norm_real,
      Real.norm_of_nonneg (sphericalValue_nonneg m j)]
    constructor
    · intro hj
      by_contra hn
      have hh := midpoint_after m (lt_of_not_ge hn)
      linarith
    · intro hj
      have hh := midpoint_before m hj
      linarith
  have hCoord := freeContour_eq_coordinate m hR (fun _ hz => hSep hz)
  rw [hSel] at hCoord
  let f := fun z => angularResolvent m V z-freeResolvent m z
  have hEq : cumulativeAngularContour m V n-coordinateProjection (Iic n) =
      normalizedCircle f 0 R := by
    unfold cumulativeAngularContour normalizedCircle
    rw [← hCoord]
    unfold normalizedCircle
    rw [← smul_sub,← circleIntegral.integral_sub (hG.circleIntegrable hR.le) (hF.circleIntegrable hR.le)]
  let g := fun t : ℝ => ((s+c*foldedAngle t)^2)⁻¹
  have hMajor (t : ℝ) (ht : t ∈ Icc (0:ℝ) (2*π)) :
      ‖f (circleMap 0 R t)‖ ≤ 8*‖V‖*g t := by
    have hd : 0 < s+c*foldedAngle t := hs.trans_le
      (le_add_of_nonneg_right (mul_nonneg hc.le (foldedAngle_nonneg ht)))
    have hR0 := freeResolvent_bound (half_pos hd) (fun j => midpoint_circle_gap m n j ht)
    have h1 := angularResolvent_perturbation (hN (circleMap_mem_sphere 0 hR.le t))
    apply h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR0 2)
      (by positivity : 0 ≤ 2*‖V‖)).trans_eq ?_)
    dsimp only [g]
    field_simp [ne_of_gt hd]
    ring
  have ht : ContinuousOn (fun t => ‖f (circleMap 0 R t)‖) (Icc (0:ℝ) (2*π)) :=
    (hG.sub hF).norm.comp (continuous_circleMap 0 R).continuousOn
      (fun t _ => circleMap_mem_sphere 0 hR.le t)
  have hg : ContinuousOn g (Icc (0:ℝ) (2*π)) := folded_inverse_square_continuous s c hs hc
  rw [hEq]
  apply (normalizedCircle_norm_le_integral f hR.le).trans
  calc
    _ ≤ R/(2*π)*(∫ t in (0:ℝ)..2*π, 8*‖V‖*g t) := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le (ht.intervalIntegrable_of_Icc Real.two_pi_pos.le)
        ((continuousOn_const.mul hg).intervalIntegrable_of_Icc Real.two_pi_pos.le) hMajor) (by positivity)
    _ ≤ R/(2*π)*(8*‖V‖*(2/(c*s))) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (integral_folded_inverse_square s c hs hc) (by positivity)) (by positivity)
    _ = _ := by
      change R/(2*π)*(8*‖V‖*(2/((R/π)*s))) = 8*‖V‖/s
      field_simp [show R ≠ 0 from hR.ne',show s ≠ 0 from hs.ne',Real.pi_ne_zero]

/-- A cumulative Green contour with the usual gap condition has uniformly
bounded angular projection norm. -/
theorem cumulativeAngularContour_norm_le (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : 8*‖V‖ < midpointMargin m n) :
    ‖cumulativeAngularContour m V n‖ ≤ 2 := by
  have hs := midpointMargin_pos m n
  have hb : ‖V‖*(midpointMargin m n)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hs]
    linarith only [hSmall,norm_nonneg V]
  have hDiff := cumulativeAngularContour_close m V n hb
  have hP : ‖coordinateProjection (Iic n)‖ ≤ 1 := by
    unfold coordinateProjection
    exact multiplier_norm_le _ _ _
  calc
    _ = ‖(cumulativeAngularContour m V n-coordinateProjection (Iic n))+coordinateProjection (Iic n)‖ :=
      congrArg norm (sub_add_cancel _ _).symm
    _ ≤ ‖cumulativeAngularContour m V n-coordinateProjection (Iic n)‖+‖coordinateProjection (Iic n)‖ :=
      norm_add_le _ _
    _ ≤ 1+1 := add_le_add (hDiff.trans (div_le_one_of_le₀ hSmall.le hs.le)) hP
    _ = _ := by norm_num

theorem coordinateProjection_tendsto (u : AngularCoefficients) :
    Tendsto (fun n : ℕ => coordinateProjection (Iic n) u) atTop (𝓝 u) := by
  have hs := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) u).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  apply hs.congr
  intro n
  apply lp.ext
  funext j
  rw [coordinateProjection_apply]
  change (∑ k ∈ Finset.range (n+1), lp.single 2 k (u k) : AngularCoefficients) j = _
  let L := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
  change L (∑ k ∈ Finset.range (n+1), lp.single 2 k (u k)) = _
  rw [map_sum]
  change (∑ k ∈ Finset.range (n+1), lp.single 2 k (u k) j) = _
  simp [lp.single_apply,Pi.single_apply]

theorem cumulativeAngularContour_tendsto (m : ℤ) (V : CoefficientEnd) (u : AngularCoefficients) :
    Tendsto (fun n : ℕ => cumulativeAngularContour m V n u) atTop (𝓝 u) := by
  have hm : Tendsto (midpointMargin m) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    unfold midpointMargin
    linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
  have hInv : Tendsto (fun n => (midpointMargin m n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hm
  have hSmall : ∀ᶠ n in atTop, ‖V‖*(midpointMargin m n)⁻¹ ≤ 1/2 := by
    have h := hInv.const_mul ‖V‖
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono (fun _ hh => hh.le)
  have hBound : ∀ᶠ n in atTop,
      ‖cumulativeAngularContour m V n u-coordinateProjection (Iic n) u‖ ≤
        8*‖V‖*‖u‖*(midpointMargin m n)⁻¹ := by
    filter_upwards [hSmall] with n hn
    have hh := (cumulativeAngularContour m V n-coordinateProjection (Iic n)).le_opNorm u
    exact hh.trans ((mul_le_mul_of_nonneg_right (cumulativeAngularContour_close m V n hn)
      (norm_nonneg u)).trans_eq (by rw [div_eq_mul_inv]; ring))
  have h0 : Tendsto (fun n => 8*‖V‖*‖u‖*(midpointMargin m n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul (8*‖V‖*‖u‖)
  have he := squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hBound h0
  have hDiff : Tendsto (fun n => cumulativeAngularContour m V n u-coordinateProjection (Iic n) u)
      atTop (𝓝 (0:AngularCoefficients)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using he)
  simpa only [sub_add_cancel,zero_add] using hDiff.add (coordinateProjection_tendsto u)

end
end ExtremalKerr.AngularSpectral
