import ExtremalKerr.DyadicRadialSource
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Radial source norms of finite orthonormal angular bands. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open MeasureTheory Set
open scoped Real InnerProductSpace

private theorem finite_weighted_integral_minkowski {ι : Type*} [Fintype ι]
    {a : ℝ → ι → ℝ} {w : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hw : IntervalIntegrable w volume 0 R) (hw₀ : ∀ x, 0 ≤ w x)
    (ha : ∀ i, ContinuousOn (fun x => a x i) (Icc 0 R)) :
    Real.sqrt (∑ i, (∫ x in (0:ℝ)..R, w x*a x i)^2) ≤
      ∫ x in (0:ℝ)..R, w x*Real.sqrt (∑ i, (a x i)^2) := by
  let v (x : ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (a x)
  have hv : ContinuousOn v (Icc 0 R) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp_continuousOn (continuousOn_pi.mpr ha)
  have hI : IntervalIntegrable (fun x => w x • v x) volume 0 R :=
    hw.smul_continuousOn (by rwa [uIcc_of_le hR])
  have hcoord (i : ι) : (∫ x in (0:ℝ)..R, w x • v x : EuclideanSpace ℝ ι).ofLp i =
      ∫ x in (0:ℝ)..R, w x*a x i := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hI).symm
  calc
    _ = ‖∫ x in (0:ℝ)..R, w x • v x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (∫ x in (0:ℝ)..R, w x • v x)),
        EuclideanSpace.real_norm_sq_eq]
      simp only [hcoord]
    _ ≤ ∫ x in (0:ℝ)..R, ‖w x • v x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hR
    _ = _ := by
      congr 1
      ext x
      rw [norm_smul,Real.norm_of_nonneg (hw₀ x),EuclideanSpace.norm_eq]
      simp [v]

/-- For one spectral band, a single angular graph action supplies the
radial square norm, while the uncommuted source supplies the horizon
supremum. The left side is the square sum of the mode-by-mode weighted
radial integrals. -/
theorem finite_band_radial_source_bound {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : ι → E} (he : Orthonormal ℂ e)
    {U V : ℝ → E} {R L c A : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hc : 0 < c)
    (hU : ContinuousOn U (Icc 0 R)) (hV : ContinuousOn V (Icc 0 R))
    (hA : ∀ x ∈ Icc 0 R, ‖U x‖ ≤ A)
    {ρ : ι → ℝ} (hρ : ∀ i, c*L^2 ≤ ρ i)
    (hPair : ∀ x ∈ Ioo 0 R, ∀ i, ⟪e i,V x⟫_ℂ = (ρ i:ℂ)*⟪e i,U x⟫_ℂ) :
    Real.sqrt (∑ i, (∫ x in (0:ℝ)..R, (Real.sqrt x)⁻¹*‖⟪e i,U x⟫_ℂ‖)^2) ≤
      (L^2)⁻¹*(2*A+Real.sqrt (Real.log R+4*Real.log L)*
        (c⁻¹*Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2))) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let a (x : ℝ) (i : ι) := ‖⟪e i,U x⟫_ℂ‖
  let f (x : ℝ) := Real.sqrt (∑ i, (a x i)^2)
  let w (x : ℝ) := (Real.sqrt x)⁻¹
  have ha (i : ι) : ContinuousOn (fun x => a x i) (Icc 0 R) :=
    ((innerSL ℂ (e i)).continuous.comp_continuousOn hU).norm
  have hf : ContinuousOn f (Icc 0 R) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_finsetSum _ fun i _ => (ha i).pow 2)
  have hf₀ (x : ℝ) : 0 ≤ f x := Real.sqrt_nonneg _
  have hfA (x : ℝ) (hx : x ∈ Icc 0 R) : f x ≤ A :=
    (Real.sqrt_le_sqrt (he.sum_inner_products_le (U x))).trans
      (by rw [Real.sqrt_sq (norm_nonneg _)]; exact hA x hx)
  let D := c*L^2
  have hD : 0 < D := mul_pos hc (sq_pos_of_pos hL₀)
  have hpt (x : ℝ) (hx : x ∈ Ioo 0 R) : (f x)^2 ≤ (D⁻¹)^2*‖V x‖^2 := by
    have hcoeff (i : ι) : a x i ≤ D⁻¹*‖⟪e i,V x⟫_ℂ‖ := by
      rw [hPair x hx i,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hD.le.trans (hρ i)),
        ← mul_assoc]
      apply le_mul_of_one_le_left (norm_nonneg _)
      calc
        1 = D⁻¹*D := (inv_mul_cancel₀ hD.ne').symm
        _ ≤ D⁻¹*ρ i := mul_le_mul_of_nonneg_left (hρ i) (inv_nonneg.mpr hD.le)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a x i))]
    calc
      _ ≤ ∑ i, (D⁻¹)^2*‖⟪e i,V x⟫_ℂ‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoeff i) 2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (he.sum_inner_products_le (V x)) (sq_nonneg _)
  have hSq : (∫ x in (0:ℝ)..R, (f x)^2) ≤ (D⁻¹)^2*∫ x in (0:ℝ)..R, ‖V x‖^2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hR₀.le
      ((hf.pow 2).intervalIntegrable_of_Icc hR₀.le)
      (((hV.norm.pow 2).const_mul ((D⁻¹)^2)).intervalIntegrable_of_Icc hR₀.le)
    exact hpt
  have hB : Real.sqrt (∫ x in (0:ℝ)..R, (f x)^2) ≤
      (L^2)⁻¹*(c⁻¹*Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2)) := by
    refine (Real.sqrt_le_sqrt hSq).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hD.le)]
    dsimp only [D]
    rw [mul_inv,mul_comm (c⁻¹) ((L^2)⁻¹),mul_assoc]
  have hw : IntervalIntegrable w volume 0 R := by
    have h := intervalIntegral.intervalIntegrable_rpow'
      (a := (0:ℝ)) (b := R) (r := -(1/2:ℝ)) (by norm_num)
    apply h.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le hR₀.le] at hx
    rw [Real.rpow_neg hx.1.le,← Real.sqrt_eq_rpow]
  exact (finite_weighted_integral_minkowski hR₀.le hw
    (fun x => inv_nonneg.mpr (Real.sqrt_nonneg x)) ha).trans
    (dyadic_radial_source_bound hR hL hf (fun x _ => hf₀ x) hfA hB).2

private theorem radial_integral_le_sqrt_mul {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f (Icc 0 R))
    (hf₀ : ∀ x ∈ Icc 0 R, 0 ≤ f x) :
    (∫ x in (0:ℝ)..R, f x) ≤ Real.sqrt R*Real.sqrt (∫ x in (0:ℝ)..R, (f x)^2) := by
  let μ := volume.restrict (Ioc (0:ℝ) R)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) R)).exists_bound_of_continuousOn hf
  have hMem : MemLp f (ENNReal.ofReal 2) μ := by
    apply MemLp.of_bound
      ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) C
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with x hx
    exact hC x (Ioc_subset_Icc_self hx)
  have h₀ : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with x hx
    exact hf₀ x (Ioc_subset_Icc_self hx)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun _ => zero_le_one)) h₀ (memLp_const (1:ℝ)) hMem
  have hOne : (∫ x in (0:ℝ)..R, (1:ℝ)) = R := by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]
  have h' : (∫ x in (0:ℝ)..R, f x) ≤ Real.sqrt (∫ x in (0:ℝ)..R, (1:ℝ))*
      Real.sqrt (∫ x in (0:ℝ)..R, (f x)^2) := by
    simpa only [one_mul,one_pow,Real.one_rpow,Real.rpow_two,← Real.sqrt_eq_rpow,
      intervalIntegral.integral_of_le hR,μ] using h
  rwa [hOne] at h'

/-- The radial supremum on a finite interval is bounded by the square
integrals of the source and of its first radial derivative. -/
theorem radial_h1_pointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U D : ℝ → E} {R x : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Icc 0 R)) (hD : ContinuousOn D (Icc 0 R))
    (hDer : ∀ y ∈ Icc 0 R, HasDerivAt U (D y) y)
    (hx : x ∈ Icc 0 R) :
    ‖U x‖ ≤ (Real.sqrt R)⁻¹*Real.sqrt (∫ y in (0:ℝ)..R, ‖U y‖^2) +
      Real.sqrt R*Real.sqrt (∫ y in (0:ℝ)..R, ‖D y‖^2) := by
  let J := ∫ z in (0:ℝ)..R, ‖D z‖
  have hDint := hD.norm.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hsub (p q : ℝ) (hp : p ∈ Icc 0 R) (hq : q ∈ Icc 0 R) (hpq : p ≤ q) :
      ‖U q-U p‖ ≤ J := by
    have hIn : Icc p q ⊆ Icc 0 R := Icc_subset_Icc hp.1 hq.2
    have hEq : (∫ y in p..q, D y) = U q-U p :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (by rw [uIcc_of_le hpq]; exact fun y hy => hDer y (hIn hy))
        ((hD.mono hIn).intervalIntegrable_of_Icc hpq)
    rw [← hEq]
    exact (intervalIntegral.norm_integral_le_integral_norm hpq).trans
      (intervalIntegral.integral_mono_interval hp.1 hpq hq.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hDint)
  have hpoint (y : ℝ) (hy : y ∈ Icc 0 R) : ‖U x‖ ≤ ‖U y‖+J := by
    have htri := norm_add_le (U y) (U x-U y)
    rw [show U y+(U x-U y) = U x by abel] at htri
    refine htri.trans (add_le_add le_rfl ?_)
    rcases le_total y x with h | h
    · exact hsub y x hy hx h
    · rw [norm_sub_rev]
      exact hsub x y hx hy h
  have hmean : R*‖U x‖ ≤ (∫ y in (0:ℝ)..R, ‖U y‖)+R*J := by
    have hc := intervalIntegral.integral_mono_on (μ := volume) hR.le
      (continuous_const.intervalIntegrable 0 R)
      (hU.norm.add continuousOn_const |>.intervalIntegrable_of_Icc hR.le) hpoint
    change (∫ y in (0:ℝ)..R, ‖U x‖) ≤ (∫ y in (0:ℝ)..R, ‖U y‖+J) at hc
    simpa only [intervalIntegral.integral_add (hU.norm.intervalIntegrable_of_Icc hR.le)
      (continuous_const.intervalIntegrable 0 R),intervalIntegral.integral_const,smul_eq_mul,sub_zero]
      using hc
  have hU₀ := radial_integral_le_sqrt_mul hR.le hU.norm (fun _ _ => norm_nonneg _)
  have hD₀ := radial_integral_le_sqrt_mul hR.le hD.norm (fun _ _ => norm_nonneg _)
  have hmean' : ‖U x‖ ≤ ((∫ y in (0:ℝ)..R, ‖U y‖)+R*J)/R := by
    apply (le_div_iff₀ hR).mpr
    rwa [mul_comm (‖U x‖) R]
  rw [add_div,mul_comm R J,mul_div_cancel_right₀ _ hR.ne'] at hmean'
  refine hmean'.trans (add_le_add ?_ hD₀)
  have hS : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  apply (div_le_iff₀ hR).mpr
  refine hU₀.trans_eq ?_
  let s := Real.sqrt R
  let B := Real.sqrt (∫ y in (0:ℝ)..R, ‖U y‖^2)
  have hS₂ : s*s = R := by rw [← pow_two,Real.sq_sqrt hR.le]
  change s*B = (s⁻¹*B)*R
  calc
    _ = (s⁻¹*s)*(s*B) := by rw [inv_mul_cancel₀ hS.ne',one_mul]
    _ = (s⁻¹*B)*(s*s) := by ring
    _ = _ := by rw [hS₂]

end
end ExtremalKerr.AngularSpectral

