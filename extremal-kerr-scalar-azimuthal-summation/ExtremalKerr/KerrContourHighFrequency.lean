import ExtremalKerr.KerrAxisHighFrequency
import ExtremalKerr.KerrContourEndCurrent
import ExtremalKerr.KerrContourOverlap

/-! The high-real-frequency estimate for the actual finite Kerr Green response. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set Filter MeasureTheory Metric Radial Radial.Entire
open scoped Topology InnerProductSpace BigOperators

local instance contourHighFrequencyNormedSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance contourHighFrequencyScalarTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

private theorem kerrModeAxisQ_zero_eq_axisScalar (M m : ℝ) (ζ : ℂ) (y : ℝ) :
    kerrModeAxisQ M m (ζ,0) y = kerrAxisScalar M m ζ y := by
  unfold kerrModeAxisQ kerrSeparatedQ separatedQ endpointPosition radialSeparation kerrAxisScalar
  simp only [Complex.ofReal_one,one_mul,← Complex.ofReal_exp,kerrAxisLength,Radial.kappa,ofReal_add,ofReal_mul,
    ofReal_div,ofReal_pow,ofReal_ofNat]
  have hExp : (Real.exp y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'
  field_simp [hExp]
  ring

private theorem kerrAxisLength_continuous (M : ℝ) : Continuous (kerrAxisLength M) := by
  unfold kerrAxisLength
  exact (Real.continuous_exp.add continuous_const).add
    (continuous_const.div Real.continuous_exp Real.exp_ne_zero)

/-- The coupled estimate for a sum of regular contour responses to a
compactly supported radial source. The right side depends on the total
angular projection, and the estimate has no constant from individual contours. -/
theorem kerrContourFamily_highFrequency_compact_sq {ι : Type*} {M : ℝ} {hM : 0 < M}
    {m : ℤ} {ζ : ℂ} (hζ : 0 < ζ.im) (hreal : ζ.re ≠ 0) (hhigh : 2*|(m:ℝ)| ≤ M*|ζ.re|)
    (t : Finset ι) (C : ι → KerrGreenCircle hM m ζ)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) :
    let P := ∑ i ∈ t, (C i).projection
    let U := fun y => ∑ i ∈ t, (C i).response J y
    Integrable (fun y => (kerrAxisLength M y*‖U y‖)^2) ∧
      (ζ.im*|ζ.re|/2)^2*(∫ y, (kerrAxisLength M y*‖U y‖)^2) ≤
        ∫ y, (‖P (J y)‖/kerrAxisLength M y)^2 := by
  let P := ∑ i ∈ t, (C i).projection
  let U := fun y => ∑ i ∈ t, (C i).response J y
  let V := fun y => ∑ i ∈ t, kerrContourSourceDeriv hM m (C i).center (C i).radius ζ J y
  obtain ⟨hDom,hU,hV,_⟩ := kerrContourFamily_compact_equation t C hζ hJ hSupport
  have hv (y : ℝ) :
      HasDerivAt V (P (J y)-kerrAxisAction M m ζ y (U y) (hDom y)) y := by
    apply (hV y).congr_deriv
    change P (J y)-kerrModeAxisQ M (m:ℝ) (ζ,0) y • U y +
      (sphericalOperator m (U y) (hDom y)+kerrModePotential M m ζ (U y)) = _
    rw [kerrModeAxisQ_zero_eq_axisScalar,kerrAxisAction,kerrModePotential]
    abel
  have hEnds (i : ι) :
      let S := fun y => ((C i).response J y,kerrContourSourceDeriv hM m (C i).center (C i).radius ζ J y)
      Tendsto S atBot (𝓝 0) ∧ Tendsto S atTop (𝓝 0) :=
    kerrContourSource_tendsto_ends hM m (C i).positive hζ (C i).regular (C i).separated (C i).unit hJ hSupport
  have hj (l : Filter ℝ) (h : ∀ i ∈ t,
      Tendsto (fun y => ((C i).response J y,kerrContourSourceDeriv hM m (C i).center (C i).radius ζ J y))
        l (𝓝 0)) :
      Tendsto (fun y => (⟪U y,V y⟫_ℂ).im) l (𝓝 0) := by
    have h₁ : Tendsto U l (𝓝 0) := by
      have hpart (i) (hi : i ∈ t) : Tendsto ((C i).response J) l (𝓝 0) :=
        (continuous_fst.tendsto (0 : AngularCoefficients × AngularCoefficients)).comp (h i hi)
      simpa only [U,Finset.sum_const_zero] using tendsto_finsetSum t hpart
    have h₂ : Tendsto V l (𝓝 0) := by
      have hpart (i) (hi : i ∈ t) : Tendsto
          (kerrContourSourceDeriv hM m (C i).center (C i).radius ζ J) l (𝓝 0) :=
        (continuous_snd.tendsto (0 : AngularCoefficients × AngularCoefficients)).comp (h i hi)
      simpa only [V,Finset.sum_const_zero] using tendsto_finsetSum t hpart
    have h₃ := (continuous_im.tendsto (0:ℂ)).comp
      (show Tendsto (fun y => ⟪U y,V y⟫_ℂ) l (𝓝 (0:ℂ)) from by
        simpa only [inner_zero_left] using h₁.inner h₂)
    exact h₃
  have hPJ : Continuous (fun y => P (J y)) := P.continuous.comp hJ
  have hR : Continuous (fun y => (‖P (J y)‖/kerrAxisLength M y)^2) :=
    (hPJ.norm.div (kerrAxisLength_continuous M) (fun y => (kerrAxisLength_pos hM y).ne')).pow 2
  have hRS : HasCompactSupport (fun y => (‖P (J y)‖/kerrAxisLength M y)^2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
    intro x hx
    by_contra hn
    exact hx (by simp [hSupport x hn])
  exact kerrAxisAction_highFrequency_sq hM m hζ hreal hhigh hPJ hDom hU hv
    (hj atBot (fun i _ => (hEnds i).1)) (hj atTop (fun i _ => (hEnds i).2))
    (hR.integrable_of_hasCompactSupport hRS)

private theorem integrable_limit_of_integral_bound {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hF : ∀ n, Integrable (F n)) (hF₀ : ∀ n x, 0 ≤ F n x) (hf₀ : ∀ x, 0 ≤ f x)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hB : 0 ≤ B)
    (hBound : ∀ n, (∫ x, F n x) ≤ B) :
    Integrable f ∧ (∫ x, f x) ≤ B := by
  have hLin (n : ℕ) : (∫⁻ x, ‖F n x‖ₑ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (F n x) := lintegral_congr_ae (Eventually.of_forall fun x => by
        rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hF₀ n x)])
      _ = ENNReal.ofReal (∫ x, F n x) :=
        (ofReal_integral_eq_lintegral_ofReal (hF n) (Eventually.of_forall (hF₀ n))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hBound n)
  have hL : liminf (fun n => ∫⁻ x, ‖F n x‖ₑ) atTop ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le' (Eventually.of_forall hLin).frequently
  have hAe : ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    Eventually.of_forall hlim
  have hInt := integrable_of_tendsto hAe (fun n => (hF n).aestronglyMeasurable)
    (hL.trans_lt ENNReal.ofReal_lt_top).ne
  have hLim := (lintegral_enorm_le_liminf_of_tendsto hAe
    (fun n => (hF n).aemeasurable.enorm)).trans hL
  have hEq : (∫⁻ x, ‖f x‖ₑ) = ENNReal.ofReal (∫ x, f x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hf₀)]
    exact lintegral_congr_ae (Eventually.of_forall fun x => by
      change ‖f x‖ₑ = ENNReal.ofReal (f x)
      rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hf₀ x)])
  exact ⟨hInt,(ENNReal.ofReal_le_ofReal_iff hB).mp (hEq ▸ hLim)⟩

/-- The same estimate holds for sources that can reach the horizon
by taking compact radial cutoffs at fixed positive imaginary frequency. -/
theorem kerrContourFamily_highFrequency_sq {ι : Type*} {M : ℝ} {hM : 0 < M}
    {m : ℤ} {ζ : ℂ} (hζ : 0 < ζ.im) (hreal : ζ.re ≠ 0) (hhigh : 2*|(m:ℝ)| ≤ M*|ζ.re|)
    (t : Finset ι) (C : ι → KerrGreenCircle hM m ζ)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun y => ‖(kerrAxisWeight M ζ.im y:ℂ) • J y‖^2))
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0)
    (hSrc : Integrable (fun y => (‖J y‖/kerrAxisLength M y)^2)) :
    let P := ∑ i ∈ t, (C i).projection
    let U := fun y => ∑ i ∈ t, (C i).response J y
    Integrable (fun y => (kerrAxisLength M y*‖U y‖)^2) ∧
      (ζ.im*|ζ.re|/2)^2*(∫ y, (kerrAxisLength M y*‖U y‖)^2) ≤
        ∫ y, (‖P (J y)‖/kerrAxisLength M y)^2 := by
  let L := kerrAxisLength M
  let P := ∑ i ∈ t, (C i).projection
  let U := fun y => ∑ i ∈ t, (C i).response J y
  let Jₙ := fun (n : ℕ) y => (sourceHorizonCutoff n y:ℂ) • J y
  let Uₙ := fun (n : ℕ) y => ∑ i ∈ t, (C i).response (Jₙ n) y
  let c := (ζ.im*|ζ.re|/2)^2
  let G := fun y => (‖P (J y)‖/L y)^2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨hCut,_⟩ := weightedSource_horizonApproximation hJ hI hY
  have hComp (n : ℕ) : Integrable (fun y => (L y*‖Uₙ n y‖)^2) ∧
      c*(∫ y, (L y*‖Uₙ n y‖)^2) ≤ ∫ y, (‖P (Jₙ n y)‖/L y)^2 :=
    kerrContourFamily_highFrequency_compact_sq hζ hreal hhigh t C (hCut n).1 (hCut n).2
  have hG : Integrable G := by
    have hGcont : Continuous G := ((P.continuous.comp hJ).norm.div (kerrAxisLength_continuous M)
      (fun y => (kerrAxisLength_pos hM y).ne')).pow 2
    apply (hSrc.const_mul (‖P‖^2)).mono' hGcont.aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    rw [show ‖G y‖ = G y from Real.norm_of_nonneg (sq_nonneg _)]
    have h := div_le_div_of_nonneg_right (P.le_opNorm (J y)) (kerrAxisLength_pos hM y).le
    dsimp only [G]
    exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (kerrAxisLength_pos hM y).le) h 2).trans_eq
      (by rw [mul_div_assoc,mul_pow])
  have hOrd (n : ℕ) (y : ℝ) : (‖P (Jₙ n y)‖/L y)^2 ≤ G y := by
    obtain ⟨h₀,h₁⟩ := sourceHorizonCutoff_bounds n y
    have h : ‖P (Jₙ n y)‖ ≤ ‖P (J y)‖ := by
      simp only [Jₙ,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg h₀]
      exact mul_le_of_le_one_left (norm_nonneg _) h₁
    have hL := (kerrAxisLength_pos hM y).le
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hL) (div_le_div_of_nonneg_right h hL) 2
  have hBn (n : ℕ) : (∫ y, (L y*‖Uₙ n y‖)^2) ≤ (∫ y, G y)/c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm _ c]
    refine (hComp n).2.trans (integral_mono ?_ hG (hOrd n))
    have hcont := (((P.continuous.comp (hCut n).1).norm.div (kerrAxisLength_continuous M)
      (fun y => (kerrAxisLength_pos hM y).ne')).pow 2)
    exact hG.mono' hcont.aestronglyMeasurable
      (Eventually.of_forall (fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hOrd n y))
  have hUlim (y : ℝ) : Tendsto (fun n => Uₙ n y) atTop (𝓝 (U y)) := by
    exact tendsto_finsetSum t (fun i _ => (kerrContourSource_horizonLimit hM m y hζ (C i).positive
      (fun z hz => (C i).regular z (sphere_subset_closedBall hz)) (C i).separated (C i).unit hJ hI hY).2)
  obtain ⟨hi,hb⟩ := integrable_limit_of_integral_bound (fun n => (hComp n).1)
    (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun y => ((hUlim y).norm.const_mul (L y)).pow 2)
    (div_nonneg (integral_nonneg fun y => sq_nonneg _) hc.le) hBn
  exact ⟨hi,by have h := (le_div_iff₀ hc).mp hb; rwa [mul_comm] at h⟩

end
end ExtremalKerr.AngularSpectral
