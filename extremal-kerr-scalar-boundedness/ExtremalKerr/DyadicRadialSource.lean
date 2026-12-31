import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The radial source estimate used with dyadic angular bands. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Set Filter
open scoped Real

/-- Splitting the source integral at the inverse fourth power of the band
scale controls the horizon part by a radial supremum and the remaining
part by the radial square norm. -/
theorem dyadic_radial_source_bound {f : ℝ → ℝ} {R L A B : ℝ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hf : ContinuousOn f (Icc 0 R)) (hf₀ : ∀ x ∈ Icc 0 R, 0 ≤ f x)
    (hfA : ∀ x ∈ Icc 0 R, f x ≤ A)
    (hfB : Real.sqrt (∫ x in (0:ℝ)..R, (f x)^2) ≤ (L^2)⁻¹*B) :
    IntervalIntegrable (fun x => (Real.sqrt x)⁻¹*f x) volume 0 R ∧
    (∫ x in (0:ℝ)..R, (Real.sqrt x)⁻¹*f x) ≤
      (L^2)⁻¹*(2*A+Real.sqrt (Real.log R+4*Real.log L)*B) := by
  let d := (L^4)⁻¹
  let w := fun x : ℝ => (Real.sqrt x)⁻¹
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd : 0 < d := inv_pos.mpr (pow_pos hL₀ _)
  have hdR : d ≤ R := ((inv_le_one₀ (pow_pos hL₀ 4)).mpr (one_le_pow₀ hL)).trans hR
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hwEq (x : ℝ) (hx : 0 ≤ x) : x^(-(1/2):ℝ) = w x := by
    rw [Real.rpow_neg hx,← Real.sqrt_eq_rpow]
  have hw₀ : IntervalIntegrable w volume 0 d := by
    have h := intervalIntegral.intervalIntegrable_rpow'
      (a := (0:ℝ)) (b := d) (r := -(1/2:ℝ)) (by norm_num)
    apply h.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le hd.le] at hx
    exact hwEq x hx.1.le
  have hfC₀ : ContinuousOn f (Icc 0 d) := hf.mono (Icc_subset_Icc le_rfl hdR)
  have hfC₁ : ContinuousOn f (Icc d R) := hf.mono (Icc_subset_Icc hd.le le_rfl)
  have hi₀ : IntervalIntegrable (fun x => w x*f x) volume 0 d :=
    hw₀.mul_continuousOn (by rwa [uIcc_of_le hd.le])
  have hwC : ContinuousOn w (Icc d R) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun x hx => (Real.sqrt_pos.mpr (hd.trans_le hx.1)).ne'
  have hi₁ : IntervalIntegrable (fun x => w x*f x) volume d R :=
    (hwC.mul hfC₁).intervalIntegrable_of_Icc hdR
  have hNearExact : (∫ x in (0:ℝ)..d, w x) = 2*(L^2)⁻¹ := by
    have he : (∫ x in (0:ℝ)..d, w x) = ∫ x in (0:ℝ)..d, x^(-(1/2):ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hd.le] at hx
      exact (hwEq x hx.1).symm
    rw [he,integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2:ℝ)))]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    have hS : Real.sqrt d = (L^2)⁻¹ := by
      rw [show d = ((L^2)⁻¹)^2 by dsimp [d]; rw [inv_pow,← pow_mul],
        Real.sqrt_sq (by positivity)]
    rw [hS]
    ring
  have hNear : (∫ x in (0:ℝ)..d, w x*f x) ≤ (L^2)⁻¹*(2*A) := by
    calc
      _ ≤ ∫ x in (0:ℝ)..d, w x*A := by
        apply intervalIntegral.integral_mono_on hd.le hi₀ (hw₀.mul_const A)
        intro x hx
        exact mul_le_mul_of_nonneg_left (hfA x (Icc_subset_Icc le_rfl hdR hx))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = _ := by rw [intervalIntegral.integral_mul_const,hNearExact]; ring
  let μ := volume.restrict (Ioc d R)
  have hMem {q : ℝ → ℝ} (hq : ContinuousOn q (Icc d R)) : MemLp q (ENNReal.ofReal 2) μ := by
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc d R)).exists_bound_of_continuousOn hq
    apply MemLp.of_bound
      ((hq.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) C
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with x hx
    exact hC x (Ioc_subset_Icc_self hx)
  have hf₁ : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with x hx
    exact hf₀ x ⟨hd.le.trans hx.1.le,hx.2⟩
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => inv_nonneg.mpr (Real.sqrt_nonneg x)) hf₁
    (hMem hwC) (hMem hfC₁)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hCS
  have hwSq : (∫ x in d..R, (w x)^2) = Real.log R+4*Real.log L := by
    have he : (∫ x in d..R, (w x)^2) = ∫ x in d..R, x⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hdR] at hx
      dsimp only [w]
      rw [inv_pow,Real.sq_sqrt (hd.le.trans hx.1)]
    rw [he,integral_inv_of_pos hd (zero_lt_one.trans_le hR),
      Real.log_div (zero_lt_one.trans_le hR).ne' hd.ne']
    dsimp only [d]
    rw [Real.log_inv,Real.log_pow]
    ring
  have hfSq : (∫ x in d..R, (f x)^2) ≤ ∫ x in (0:ℝ)..R, (f x)^2 := by
    apply intervalIntegral.integral_mono_interval hd.le hdR le_rfl _
      ((hf.pow 2).intervalIntegrable_of_Icc hR₀)
    exact Eventually.of_forall fun x => sq_nonneg _
  have hFar : (∫ x in d..R, w x*f x) ≤ (L^2)⁻¹*(Real.sqrt (Real.log R+4*Real.log L)*B) := by
    have hFarCS : (∫ x in d..R, w x*f x) ≤
        Real.sqrt (∫ x in d..R, (w x)^2)*Real.sqrt (∫ x in d..R, (f x)^2) := by
      simpa only [intervalIntegral.integral_of_le hdR,μ] using hCS
    rw [hwSq] at hFarCS
    exact (hFarCS.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hfSq).trans hfB) (Real.sqrt_nonneg _))).trans_eq (by ring)
  refine ⟨hi₀.trans hi₁,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
  exact (add_le_add hNear hFar).trans_eq (mul_add _ _ _).symm

end
end ExtremalKerr

