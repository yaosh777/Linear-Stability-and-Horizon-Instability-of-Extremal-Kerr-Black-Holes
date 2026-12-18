import ExtremalKerr.KerrContourHighFrequency
import ExtremalKerr.KerrCumulativeFrequency

/-! The high-real-frequency bulk estimate for the actual Cauchy switched source. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory Metric AngularSpectral Radial.Entire Chart
open scoped Topology BigOperators
attribute [local instance] positivePeriod

private theorem kerrAxis_source_sq_integrable {M η : ℝ} (hM : 0 < M) (hη : 0 ≤ η)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun y => ‖(kerrAxisWeight M η y:ℂ) • J y‖^2))
    {Y : ℝ} (hY : ∀ y, Y < y → J y = 0) :
    Integrable (fun y => (‖J y‖/kerrAxisLength M y)^2) := by
  let L := kerrAxisLength M
  let w := kerrAxisWeight M η
  let A := M*Real.exp (-(2*M*η)*Y)
  have hA : 0 < A := by dsimp [A]; positivity
  have hLc : Continuous L := by
    unfold L kerrAxisLength
    exact (Real.continuous_exp.add continuous_const).add
      (continuous_const.div Real.continuous_exp Real.exp_ne_zero)
  have hL (y : ℝ) : 2*M ≤ L y := by
    unfold L kerrAxisLength
    linarith only [Real.exp_pos y,show 0 ≤ 2*M^2/Real.exp y by positivity]
  have hw (y : ℝ) (hy : y ≤ Y) : A ≤ w y := by
    unfold A w kerrAxisWeight
    apply mul_le_mul (le_add_of_nonneg_right (Real.exp_pos _).le) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*M*η by positivity)
    linarith only [h,show 0 ≤ 2*M^2*η*Real.exp (-y) by positivity]
  have hCont : Continuous (fun y => (‖J y‖/L y)^2) :=
    (hJ.norm.div hLc (fun y => (kerrAxisLength_pos hM y).ne')).pow 2
  refine (hI.const_mul ((2*M*A)⁻¹^2)).mono' hCont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hy : y ≤ Y
  · have hDL : 0 < L y := kerrAxisLength_pos hM y
    have hw' : 0 < w y := kerrAxisWeight_pos hM _ _
    have hb : 0 < 2*M*A := by positivity
    have hmul : 2*M*A ≤ w y*L y :=
      (mul_le_mul (hL y) (hw y hy) hA.le hDL.le).trans_eq (mul_comm _ _)
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hw'.le,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = ‖J y‖*(L y)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖J y‖*((2*M*A)⁻¹*w y) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [inv_mul_eq_div]
        apply (le_div_iff₀ hb).mpr
        calc
          _ = (2*M*A)/L y := by rw [div_eq_mul_inv,mul_comm]
          _ ≤ w y := (div_le_iff₀ hDL).mpr hmul
      _ = _ := by ring
  · rw [hY y (lt_of_not_ge hy),norm_zero,zero_div,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    positivity

set_option maxHeartbeats 900000 in
/-- At high real frequencies the actual switched source has a finite
cumulative Green response with the weighted square estimate, including
sources that meet the event horizon. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_highFrequency_sq
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hreal : ζ.re ≠ 0) (hhigh : 2*|(m:ℝ)| ≤ M*|ζ.re|)
    (hSmall : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m ζ
    let U := kerrCumulativeResponse hM m n ζ L
    let P := cumulativeAngularContour m (kerrModePotential M m ζ) n
    Integrable (fun y => (kerrAxisLength M y*‖U y‖)^2) ∧
      (ζ.im*|ζ.re|/2)^2*(∫ y, (kerrAxisLength M y*‖U y‖)^2) ≤
        ∫ y, (‖P (L y)‖/kerrAxisLength M y)^2 := by
  classical
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m ζ
  obtain ⟨Y,_,_,hY,_,hI⟩ := h.logarithmicFrequencySource_bounds hM m (isCompact_singleton (x := ζ))
  have hOut := hY ζ (mem_singleton ζ)
  have hW := hI ζ (mem_singleton ζ)
  let e := fun y : ℝ => (ζ,y)
  have heC : Continuous e := continuous_const.prodMk continuous_id
  have hJoint : Continuous (fun p : ℂ × ℝ => logarithmicFrequencySource M b
      (h.components.continuous 0) m p.1 p.2) :=
    logarithmicFrequencySource_continuous M b (h.components.continuous 0) m
  have hLc : Continuous L := by
    change Continuous ((fun p : ℂ × ℝ => logarithmicFrequencySource M b
      (h.components.continuous 0) m p.1 p.2) ∘ e)
    exact hJoint.comp heC
  let N := Classical.choice (kerrCumulativeContourNeighborhood_exists hM m hζ n hSmall)
  have hN : ζ ∈ closedBall ζ N.width := mem_closedBall_self N.width_pos.le
  let C (ν : {ν // ν ∈ N.centers}) : KerrGreenCircle hM m ζ :=
    ⟨ν,N.radius ν,N.radius_pos ν ν.property,N.separated ν ν.property,
      N.unit ζ hN ν ν.property,N.regular ζ hN ν ν.property⟩
  let U := kerrCumulativeResponse hM m n ζ L
  let P := cumulativeAngularContour m (kerrModePotential M m ζ) n
  let Q := ∑ ν ∈ N.centers.attach, (C ν).projection
  let V := fun y => ∑ ν ∈ N.centers.attach, (C ν).response L y
  have hSrc := kerrAxis_source_sq_integrable hM hζ.le hLc hW hOut
  have he : Integrable (fun y => (kerrAxisLength M y*‖V y‖)^2) ∧
      (ζ.im*|ζ.re|/2)^2*(∫ y, (kerrAxisLength M y*‖V y‖)^2) ≤
        ∫ y, (‖Q (L y)‖/kerrAxisLength M y)^2 :=
    kerrContourFamily_highFrequency_sq hζ hreal hhigh N.centers.attach C hLc hW hOut hSrc
  have hP : (∑ ν ∈ N.centers.attach, (C ν).projection) =
      cumulativeAngularContour m (kerrModePotential M m ζ) n := by
    change (∑ ν ∈ N.centers.attach, normalizedCircle (angularResolvent m
      (kerrModePotential M m ζ)) ν.val (N.radius ν.val)) = _
    rw [Finset.sum_attach N.centers (fun ν : ℂ =>
      normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) ν (N.radius ν))]
    exact N.projection_sum ζ hN
  have hU (y : ℝ) : (∑ ν ∈ N.centers.attach, (C ν).response L y) =
      kerrCumulativeResponse hM m n ζ L y := by
    change (∑ ν ∈ N.centers.attach, kerrContourSource hM m ν.val (N.radius ν.val) ζ L y) = _
    rw [Finset.sum_attach N.centers (fun ν : ℂ => kerrContourSource hM m ν (N.radius ν) ζ L y)]
    exact (kerrCumulativeResponse_eq_local hM m n N hN hSmall hLc hW hOut y).symm
  have hv : V = U := funext hU
  have hq : Q = P := hP
  rw [hv,hq] at he
  exact he

end
end ExtremalKerr
