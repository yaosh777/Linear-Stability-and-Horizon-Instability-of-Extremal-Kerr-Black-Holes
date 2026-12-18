import ExtremalKerr.Thresholds

/-! A uniform integrable majorant for the radial threshold factors in real-frequency inversion. -/

namespace ExtremalKerr
noncomputable section
open Set MeasureTheory

/-- The exterior radial estimate with one power of frequency decay from the source. -/
def exteriorThresholdDensity (s c ω : ℝ) : ℝ :=
  (Real.sqrt |ω|)⁻¹*(1+Real.log (1+(Real.sqrt (|ω| * (s * |ω-c|)))⁻¹))^2/(1+|ω|)

private theorem exteriorThresholdDensity_bound {s : ℝ} (hs : 0 < s) {c ω : ℝ}
    (hω : ω ≠ 0) (hc : ω ≠ c) :
    exteriorThresholdDensity s c ω ≤
      256*(1+Real.log (1+(Real.sqrt s)⁻¹))^2*(kernel ω+kernel (ω-c)) := by
  let d := |ω|
  let e := |ω-c|
  let u := min d e
  let v := 1+d
  let A := 1+Real.log (1+(Real.sqrt s)⁻¹)
  have hd : 0 < d := abs_pos.mpr hω
  have he : 0 < e := abs_pos.mpr (sub_ne_zero.mpr hc)
  have hu : 0 < u := lt_min hd he
  have hud : u ≤ d := min_le_left _ _
  have hue : u ≤ e := min_le_right _ _
  have hv : 1 ≤ v := le_add_of_nonneg_right hd.le
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hRoot : Real.sqrt s*u ≤ Real.sqrt (d*(s*e)) := by
    rw [← Real.sqrt_sq hu.le,← Real.sqrt_mul hs.le]
    apply Real.sqrt_le_sqrt
    calc
      s*u^2 = s*(u*u) := by ring
      _ ≤ s*(d*e) := mul_le_mul_of_nonneg_left (mul_le_mul hud hue hu.le hd.le) hs.le
      _ = d*(s*e) := by ring
  let w := max 1 u⁻¹
  have hw : 1 ≤ w := le_max_left _ _
  have hInv' : (Real.sqrt (d*(s*e)))⁻¹ ≤ (Real.sqrt s*u)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hRoot
  have hInv : 1+(Real.sqrt (d*(s*e)))⁻¹ ≤ (1+(Real.sqrt s)⁻¹)*w := by
    calc
      _ ≤ 1+(Real.sqrt s*u)⁻¹ := add_le_add le_rfl hInv'
      _ = 1+(Real.sqrt s)⁻¹*u⁻¹ := by rw [mul_inv]
      _ ≤ w+(Real.sqrt s)⁻¹*w := add_le_add hw
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      _ = _ := by ring
  have hwLog : Real.log w = logPlusInv u := by
    by_cases h : u ≤ 1
    · have hi : 1 ≤ u⁻¹ := by simpa only [one_div] using (one_le_div hu).2 h
      rw [show w = u⁻¹ from max_eq_right hi,Real.log_inv,logPlusInv,
        max_eq_right (neg_nonneg.mpr (Real.log_nonpos hu.le h))]
    · have hi : u⁻¹ ≤ 1 := by simpa only [one_div] using (div_le_one hu).2 (le_of_not_ge h)
      rw [show w = 1 from max_eq_left hi,Real.log_one,logPlusInv,
        max_eq_left (neg_nonpos.mpr (Real.log_nonneg (le_of_not_ge h)))]
  have hLog := Real.log_le_log (show 0 < 1+(Real.sqrt (d*(s*e)))⁻¹ by positivity) hInv
  rw [Real.log_mul (by positivity) (one_pos.trans_le hw).ne',hwLog] at hLog
  have hL : 1+Real.log (1+(Real.sqrt (d*(s*e)))⁻¹) ≤ A*(1+logPlusInv u+logPlusInv u) := by
    have hP : 0 ≤ logPlusInv u := le_max_left _ _
    have h₀ : 1+Real.log (1+(Real.sqrt (d*(s*e)))⁻¹) ≤ A+logPlusInv u := by
      dsimp [A]
      linarith only [hLog]
    exact h₀.trans (by nlinarith only [hP,mul_nonneg (sub_nonneg.mpr hA) hP])
  have hPow : (Real.sqrt d)⁻¹ ≤ u^(-1/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hd.le]
    simpa only [neg_div] using Real.rpow_le_rpow_of_nonpos hu hud (show -(1/2:ℝ) ≤ 0 by norm_num)
  have hP : (Real.sqrt d)⁻¹*(1+Real.log (1+(Real.sqrt (d*(s*e)))⁻¹))^2 ≤ A^2*profile u := by
    refine (mul_le_mul hPow (pow_le_pow_left₀ ?_ hL 2) (sq_nonneg _) (by positivity)).trans_eq ?_
    · have h := Real.log_nonneg (show 1 ≤ 1+(Real.sqrt (d*(s*e)))⁻¹ from
        le_add_of_nonneg_right (by positivity))
      positivity
    · unfold profile
      rw [mul_pow]
      ring
  have hV : v⁻¹ ≤ v ^ (-3/4:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  have hK : v ^ (-3/4:ℝ)*profile u ≤ 256*(kernel ω+kernel (ω-c)) := by
    have huv : u ≤ v := hud.trans (le_add_of_nonneg_left zero_le_one)
    rcases le_total d e with h | h
    · have hU : u = |ω| := min_eq_left h
      rw [hU] at hu huv ⊢
      exact (profile_kernel hu hv huv).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (kernel_nonneg _)) (by norm_num))
    · have hU : u = |ω-c| := min_eq_right h
      rw [hU] at hu huv ⊢
      exact (profile_kernel hu hv huv).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (kernel_nonneg _)) (by norm_num))
  change (Real.sqrt d)⁻¹*(1+Real.log (1+(Real.sqrt (d*(s*e)))⁻¹))^2/v ≤ _
  calc
    _ ≤ (A^2*profile u)*v⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ A^2*(v ^ (-3/4:ℝ)*profile u) := by
      rw [mul_comm (v ^ (-3/4:ℝ)) (profile u),← mul_assoc]
      exact mul_le_mul_of_nonneg_left hV (by unfold profile; positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hK (sq_nonneg _)).trans_eq (by ring)

/-- The real-frequency majorant is integrable with a bound independent of the
location of the superradiant threshold (c). -/
theorem exteriorThresholdDensity_integrable {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, Integrable (exteriorThresholdDensity s c) ∧
      (∫ ω, exteriorThresholdDensity s c ω) ≤ C := by
  let K := 256*(1+Real.log (1+(Real.sqrt s)⁻¹))^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K*(2*kernelMass),mul_nonneg hK (mul_nonneg (by norm_num) kernelMass_nonneg),fun c => ?_⟩
  let g := fun ω => K*(kernel ω+kernel (ω-c))
  have hg : Integrable g := (kernel_integrable.add (kernel_integrable.comp_sub_right c)).const_mul K
  have hf : Measurable (exteriorThresholdDensity s c) := by
    unfold exteriorThresholdDensity
    fun_prop
  have hf0 (ω : ℝ) : 0 ≤ exteriorThresholdDensity s c ω := by
    unfold exteriorThresholdDensity
    positivity
  have hle : ∀ᵐ ω ∂volume, exteriorThresholdDensity s c ω ≤ g ω := by
    filter_upwards [(volume : Measure ℝ).ae_ne (0:ℝ),(volume : Measure ℝ).ae_ne c] with ω hω hc
    exact exteriorThresholdDensity_bound hs hω hc
  have hi : Integrable (exteriorThresholdDensity s c) := hg.mono' hf.aestronglyMeasurable (by
    filter_upwards [hle] with ω hω
    simpa only [Real.norm_of_nonneg (hf0 ω)] using hω)
  refine ⟨hi,(integral_mono_ae hi hg hle).trans_eq ?_⟩
  dsimp only [g]
  rw [integral_const_mul,integral_add kernel_integrable (kernel_integrable.comp_sub_right c),
    integral_sub_right_eq_self]
  unfold kernelMass
  ring

/-- Two powers of azimuthal decay suffice to sum the real-frequency masses
even when the centers depend on the azimuthal index. -/
theorem exteriorThresholdDensity_integral_summable {s : ℝ} (hs : 0 < s) (c : ℤ → ℝ) :
    Summable (fun m : ℤ => (∫ ω, exteriorThresholdDensity s (c m) ω) / scale m^2) := by
  obtain ⟨C,hC,h⟩ := exteriorThresholdDensity_integrable hs
  refine Summable.of_nonneg_of_le ?_ ?_ (early_sq_summable.mul_left C)
  · intro m
    apply div_nonneg _ (sq_nonneg _)
    apply integral_nonneg
    intro ω
    unfold exteriorThresholdDensity
    positivity
  · intro m
    have hm := div_le_div_of_nonneg_right (h (c m)).2 (sq_nonneg (scale m))
    simpa only [early,div_pow,one_pow,mul_one_div] using hm

end
end ExtremalKerr
