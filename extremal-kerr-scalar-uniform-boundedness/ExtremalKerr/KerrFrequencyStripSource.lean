import ExtremalKerr.KerrSourceFourierDecay
import ExtremalKerr.KerrFrequencySource
import ExtremalKerr.FrameReduction
import ExtremalKerr.KerrAxisHighFrequency

/-! Bounds on the switched source uniform over bounded frequency heights. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory AngularSpectral Radial.Entire Chart Chart.Energy.Frame
open scoped Topology
attribute [local instance] positivePeriod

/-- The canonical switched source vanishes outside its time and radial support cylinder. -/
theorem CauchyEstimates.sourceCylinderSupport
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) :
    SourceCylinderSupport M (max (M+1) (R₀+v*2)) (lift (J 0)) := by
  intro x hx
  have he := hx.1
  change lift (J 0) x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
  by_cases ht : x.1 ∈ Icc (1:ℝ) 2
  · have hR := hx.2.resolve_left (not_not_intro ht)
    exact h.source_exterior_zero he.1 ht.2 he.2.1 he.2.2.1 ((le_max_right _ _).trans_lt hR) _
  · rw [h.components.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 he.1 he.2.1 he.2.2.1]
    change Chart.source M timeCutoff (lift F) x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
    rw [mem_Icc,not_and_or] at ht
    rcases ht with ht | ht
    · apply source_cut_constant (c := 0)
      filter_upwards [Iio_mem_nhds (lt_of_not_ge ht)] with t hlt
      simp [timeCutoff,ramp_off (show t < 1 from hlt).le]
    · apply source_cut_constant (c := 1)
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge ht)] with t hlt
      simp [timeCutoff,ramp_on (show 2 < t from hlt).le]

private theorem kerrRadialFactor_upper_strip_norm {M H : ℝ} (hM : 0 < M)
    (m : ℤ) {ζ : ℂ} (hη : 0 ≤ ζ.im) (hζH : ζ.im ≤ H)
    {x Y : ℝ} (hx : x ≤ Y) :
    ‖kerrRadialFactor M (m:ℝ) ζ x‖ ≤ Real.exp (2*M*H*max 0 Y)*Real.exp (x/2) := by
  have hW : 0 < kerrAxisWeight M ζ.im x := kerrAxisWeight_pos hM _ _
  have hk := kerrRadialFactor_weighted_norm hM (m:ℝ) ζ x
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hW.le] at hk
  have hNorm : ‖kerrRadialFactor M (m:ℝ) ζ x‖ =
      Real.exp (2*M*ζ.im*x-2*M^2*ζ.im*Real.exp (-x))*Real.exp (x/2) := by
    apply mul_left_cancel₀ hW.ne'
    rw [hk]
    unfold kerrAxisWeight
    rw [mul_assoc,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
      show -(2*M*ζ.im)*x+2*M^2*ζ.im*Real.exp (-x)+(2*M*ζ.im*x-2*M^2*ζ.im*Real.exp (-x)) = 0 by ring,
      Real.exp_zero,one_mul]
  rw [hNorm]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have h₁ := mul_le_mul_of_nonneg_left (hx.trans (le_max_right 0 Y))
    (show 0 ≤ 2*M*ζ.im by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hζH (show 0 ≤ 2*M*max 0 Y by positivity)
  linarith only [h₁,h₂,show 0 ≤ 2*M^2*ζ.im*Real.exp (-x) by positivity]

private theorem CauchyEstimates.sourcePolarMoment_upper_decay
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E)
    (hF : FrameSmooth M F) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc M (max (M+1) (R₀+v*2)), M < r →
      ∀ (m : ℤ) (ζ : ℂ), 0 ≤ ζ.im →
        ((1+|ζ.re|)^p*(1+|(m:ℝ)|)^q)*‖sourcePolarMoment (h.components.continuous 0) m ζ r‖ ≤ C := by
  obtain ⟨U,V,hclass,hu,hv⟩ := hF
  obtain ⟨hPeriodU,hPeriodV⟩ := hclass.periodic
  have hs : SmoothPair M U V :=
    ⟨hu,hv,fun x hx => hPeriodU _ hx.1 _ hx.2.1 _ hx.2.2.1 _,
      fun x hx => hPeriodV _ hx.1 _ hx.2.1 _ hx.2.2.1 _⟩
  have hP : Pair M U V (lift F) :=
    ⟨_,_,.left [],.right [],fun x hx =>
      hclass.values _ (show 0 < x.1 from hx.1).le _ (show M < x.2.1 from hx.2.1).le _
        (Ioo_subset_Icc_self hx.2.2.1) _⟩
  let F₀ := Chart.source M timeCutoff (lift F)
  have hA : EqOn (packed (lift (J 0))) (packed F₀) (exterior M) := fun x hx =>
    h.components.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have hS : SourceCylinderSupport M (max (M+1) (R₀+v*2)) F₀ := fun _ hx =>
    (hA hx.1).symm.trans (h.sourceCylinderSupport hx)
  exact (hP.source hs).sourcePolarMoment_upper_decay hs hS (h.components.continuous 0) hA p q

set_option maxHeartbeats 650000 in
/-- The switched logarithmic source has rapid joint decay in the weighted
source norm used in the high-real-frequency estimate, uniformly for a fixed
range of nonnegative heights. -/
theorem CauchyEstimates.logarithmicFrequencySource_strip_sq
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E)
    (hF : FrameSmooth M F) (hM : 0 < M) (H₀ : ℝ) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (ζ : ℂ), 0 ≤ ζ.im → ζ.im ≤ H₀ →
      let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m ζ
      let g := fun y => (‖L y‖/kerrAxisLength M y)^2
      Integrable g ∧
        Real.sqrt (∫ y, g y) ≤ C/((1+|ζ.re|)^p*(1+|(m:ℝ)|)^q) := by
  obtain ⟨B,hB,hBound⟩ := h.sourcePolarMoment_upper_decay hF p q
  let R := max (M+1) (R₀+v*2)
  let Y := Real.log (R-M)
  have hR : M < R := (lt_add_of_pos_right M zero_lt_one).trans_le (le_max_left _ _)
  have hY : Real.exp Y = R-M := Real.exp_log (sub_pos.mpr hR)
  let D := Real.exp (2*M*H₀*max 0 Y)*‖continuousPolarToLp‖*B/(2*M)
  let S := ∫ y in Iic Y, Real.exp y
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS : 0 ≤ S := integral_nonneg fun y => (Real.exp_pos y).le
  refine ⟨D*Real.sqrt S,by positivity,?_⟩
  intro m ζ hη hζH
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m ζ
  let d := (1+|ζ.re|)^p*(1+|(m:ℝ)|)^q
  let g := fun y => (‖L y‖/kerrAxisLength M y)^2
  let f := (Iic Y).indicator (fun y => (D/d)^2*Real.exp y)
  have hd : 0 < d := by dsimp [d]; positivity
  have hLC : Continuous L := by
    let e : ℝ → ℂ × ℝ := fun y => (ζ,y)
    have he : Continuous e := continuous_const.prodMk continuous_id
    change Continuous ((fun p : ℂ × ℝ => logarithmicFrequencySource M 2
      (h.components.continuous 0) m p.1 p.2) ∘ e)
    exact (logarithmicFrequencySource_continuous M 2 (h.components.continuous 0) m).comp he
  have hLen : Continuous (kerrAxisLength M) := by
    unfold kerrAxisLength
    exact (Real.continuous_exp.add continuous_const).add
      (continuous_const.div Real.continuous_exp Real.exp_ne_zero)
  have hgc : Continuous g := (hLC.norm.div hLen (fun y => (kerrAxisLength_pos hM y).ne')).pow 2
  have hExp : IntegrableOn Real.exp (Iic Y) := by
    simpa only [one_mul] using integrableOn_exp_mul_Iic (a := 1) zero_lt_one Y
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Iic).mpr (hExp.const_mul _)
  have hgf (x : ℝ) : g x ≤ f x := by
    by_cases hx : x ≤ Y
    · rw [show f x = (D/d)^2*Real.exp x from indicator_of_mem (show x ∈ Iic Y from hx) _]
      let r := M+Real.exp x
      have hr : M < r := lt_add_of_pos_right _ (Real.exp_pos x)
      have hrR : r ≤ R := by
        have he := Real.exp_le_exp.mpr hx
        rw [hY] at he
        dsimp [r]
        linarith
      have hp : ‖sourcePolarMoment (h.components.continuous 0) m ζ r‖ ≤ B/d := by
        apply (le_div_iff₀ hd).mpr
        rw [mul_comm]
        exact hBound r ⟨hr.le,hrR⟩ hr m ζ hη
      have hQ : ‖polarCoefficients m (sourcePolarMoment (h.components.continuous 0) m ζ r)‖ ≤
          ‖continuousPolarToLp‖*(B/d) := by
        change ‖polarFourier m (continuousPolarToLp _)‖ ≤ _
        rw [LinearIsometryEquiv.norm_map]
        exact (continuousPolarToLp.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
      have hL : ‖L x‖ ≤ (Real.exp (2*M*H₀*max 0 Y)*Real.exp (x/2))*
          (‖continuousPolarToLp‖*(B/d)) := by
        change ‖kerrRadialFactor M (m:ℝ) ζ x •
          polarCoefficients m (sourcePolarMoment (h.components.continuous 0) m ζ r)‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul (kerrRadialFactor_upper_strip_norm hM m hη hζH hx) hQ (norm_nonneg _) (by positivity)
      have hLmin : 2*M ≤ kerrAxisLength M x := by
        unfold kerrAxisLength
        linarith only [Real.exp_pos x,show 0 ≤ 2*M^2/Real.exp x by positivity]
      have hb : ‖L x‖/kerrAxisLength M x ≤ (D/d)*Real.exp (x/2) := calc
        _ ≤ ‖L x‖/(2*M) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hLmin
        _ ≤ _ := (div_le_div_of_nonneg_right hL (by positivity)).trans_eq (by
          dsimp only [D]
          simp only [div_eq_mul_inv]
          ring)
      change (‖L x‖/kerrAxisLength M x)^2 ≤ _
      have he : Real.exp (x/2)^2 = Real.exp x := by
        rw [pow_two,← Real.exp_add,show x/2+x/2 = x by ring]
      exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (kerrAxisLength_pos hM x).le) hb 2).trans_eq
        (by rw [mul_pow,he])
    · have he := Real.exp_lt_exp.mpr (lt_of_not_ge hx)
      rw [hY] at he
      have h0 : L x = 0 := h.logarithmicFrequencySource_exterior_zero ζ m x
        (by linarith only [he,le_max_right (M+1) (R₀+v*2)])
      change (‖L x‖/kerrAxisLength M x)^2 ≤ _
      rw [h0,norm_zero,zero_div,show f x = 0 from indicator_of_notMem (show x ∉ Iic Y from hx) _]
      norm_num
  have hg : Integrable g := hf.mono' hgc.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hgf x)
  have hb := integral_mono hg hf hgf
  have he : (∫ y, f y) = (D/d)^2*S := by
    simp only [f,S,integral_indicator measurableSet_Iic,integral_const_mul]
  rw [he] at hb
  refine ⟨hg,(Real.sqrt_le_sqrt hb).trans_eq ?_⟩
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg hD hd.le),mul_div_right_comm]

end
end ExtremalKerr
