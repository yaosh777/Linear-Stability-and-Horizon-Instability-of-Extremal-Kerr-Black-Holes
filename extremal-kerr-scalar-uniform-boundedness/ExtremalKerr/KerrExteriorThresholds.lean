import ExtremalKerr.ExteriorThresholdDensity
import ExtremalKerr.RealModePair

/-! Integrability of the real Kerr exterior frequency weight. -/

namespace ExtremalKerr
noncomputable section
open Filter MeasureTheory Radial.Entire

/-- The threshold factor common to all separation values at the frequency. -/
def realFrequencyLog (M : ℝ) (m : ℤ) (ω : ℝ) : ℝ :=
  1+Real.log (1+(Real.sqrt (|ω| * |realKappa M (m:ℝ) ω|))⁻¹)

/-- The real-frequency exterior bound with two powers of decay in both
Fourier variables. -/
def realExteriorFrequencyWeight (M : ℝ) (m : ℤ) (ω : ℝ) : ℝ :=
  (Real.sqrt |ω|)⁻¹*(realFrequencyLog M m ω)^2/((1+|ω|)^2*scale m^2)

theorem realKappa_abs {M : ℝ} (hM : 0 < M) (m : ℤ) (ω : ℝ) :
    |realKappa M (m:ℝ) ω| = (2*M^2) * |ω-(m:ℝ)/(2*M)| := by
  have h : realKappa M (m:ℝ) ω = (2*M^2)*(ω-(m:ℝ)/(2*M)) := by
    unfold realKappa
    field_simp [hM.ne']
  rw [h,abs_mul,abs_of_nonneg (show 0 ≤ 2*M^2 by positivity)]

private theorem realExteriorFrequencyWeight_eq {M : ℝ} (hM : 0 < M) (m : ℤ) (ω : ℝ) :
    realExteriorFrequencyWeight M m ω =
      (exteriorThresholdDensity (2*M^2) ((m:ℝ)/(2*M)) ω / scale m^2) / (1+|ω|) := by
  unfold realExteriorFrequencyWeight realFrequencyLog exteriorThresholdDensity
  rw [realKappa_abs hM m ω,pow_two (1+|ω|),div_div,div_div]
  congr 1
  ring

/-- The threshold density in the Kerr exterior response is integrable for
every integer azimuthal index, with summable frequency masses. -/
theorem realExteriorFrequencyWeight_integrable_summable {M : ℝ} (hM : 0 < M) :
    (∀ m, Integrable (realExteriorFrequencyWeight M m)) ∧
    Summable (fun m : ℤ => ∫ ω, realExteriorFrequencyWeight M m ω) := by
  let c := fun m : ℤ => (m:ℝ)/(2*M)
  let s := 2*M^2
  let g := fun m ω => exteriorThresholdDensity s (c m) ω / scale m^2
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨_,_,hInt⟩ := exteriorThresholdDensity_integrable hs
  have hG (m : ℤ) : Integrable (g m) := ((hInt (c m)).1).div_const _
  have hS : Summable (fun m => ∫ ω, g m ω) := by
    simpa only [g,integral_div] using exteriorThresholdDensity_integral_summable hs c
  have hG0 (m : ℤ) (ω : ℝ) : 0 ≤ g m ω := by
    dsimp [g,exteriorThresholdDensity]
    positivity
  have hW0 (m : ℤ) (ω : ℝ) : 0 ≤ realExteriorFrequencyWeight M m ω := by
    rw [realExteriorFrequencyWeight_eq hM]
    exact div_nonneg (hG0 m ω) (by positivity)
  have hWG (m : ℤ) (ω : ℝ) : realExteriorFrequencyWeight M m ω ≤ g m ω := by
    rw [realExteriorFrequencyWeight_eq hM]
    exact div_le_self (hG0 m ω) (le_add_of_nonneg_right (abs_nonneg _))
  have hW (m : ℤ) : Integrable (realExteriorFrequencyWeight M m) := by
    refine (hG m).mono' ?_ (Eventually.of_forall fun ω => ?_)
    · have hMeas : Measurable (realExteriorFrequencyWeight M m) := by
        unfold realExteriorFrequencyWeight realFrequencyLog realKappa
        fun_prop
      exact hMeas.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hW0 m ω)]
      exact hWG m ω
  exact ⟨hW,Summable.of_nonneg_of_le (fun m => integral_nonneg (hW0 m))
    (fun m => integral_mono (hW m) (hG m) (hWG m)) hS⟩

/-- The combined radial threshold factor, with three powers of decay in
each Fourier variable. It controls the response uniformly in radius. -/
def realClosedFrequencyWeight (M : ℝ) (m : ℤ) (ω : ℝ) : ℝ :=
  ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹)*
    (realFrequencyLog M m ω)^2/((1+|ω|)^3*scale m^3)

theorem realClosedFrequencyWeight_nonneg {M : ℝ} (hM : 0 < M) (m : ℤ) (ω : ℝ) :
    0 ≤ realClosedFrequencyWeight M m ω := by
  unfold realClosedFrequencyWeight scale
  positivity

private theorem realClosedFrequencyWeight_bound {M : ℝ} (hM : 0 < M) (m : ℤ) (ω : ℝ) :
    let s := 2*M^2
    let c := (m:ℝ)/(2*M)
    let K := (M/Real.sqrt s)*(1+(2*M)⁻¹)
    realClosedFrequencyWeight M m ω ≤ exteriorThresholdDensity s c ω/scale m^2 +
      K*(exteriorThresholdDensity s (-c) (ω-c)/scale m^2) := by
  dsimp only
  let s := 2*M^2
  let c := (m:ℝ)/(2*M)
  let a := 1+|ω|
  let b := scale m
  let z := 1+|ω-c|
  let C := 1+(2*M)⁻¹
  let K := (M/Real.sqrt s)*C
  let L := realFrequencyLog M m ω
  let e₀ := exteriorThresholdDensity s c ω
  let e₁ := exteriorThresholdDensity s (-c) (ω-c)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb : 1 ≤ b := one_le_scale m
  have hap : 0 < a := zero_lt_one.trans_le ha
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hzp : 0 < z := by dsimp [z]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE₁ : 0 ≤ e₁ := by dsimp [e₁,exteriorThresholdDensity]; positivity
  have hK : 0 ≤ K := mul_nonneg (div_nonneg hM.le (Real.sqrt_nonneg _)) hC
  have hc : 1+|c| ≤ C*b := by
    have hc' : |c| = |(m:ℝ)| * (2*M)⁻¹ := by
      dsimp only [c]
      rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*M),div_eq_mul_inv]
    rw [hc']
    dsimp only [C,b,scale]
    nlinarith only [inv_nonneg.mpr (show 0 ≤ 2*M by positivity),abs_nonneg (m:ℝ)]
  have hz : z ≤ a*C*b := by
    have hAbs : |ω-c| ≤ |ω|+|c| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ω (-c)
    calc
      _ ≤ 1+(|ω|+|c|) := add_le_add (le_refl (1:ℝ)) hAbs
      _ ≤ a*(1+|c|) := by dsimp only [a]; nlinarith only [mul_nonneg (abs_nonneg ω) (abs_nonneg c)]
      _ ≤ a*(C*b) := mul_le_mul_of_nonneg_left hc hap.le
      _ = _ := (mul_assoc _ _ _).symm
  have hLog₀ : e₀ = (Real.sqrt |ω|)⁻¹*L^2/a := by
    dsimp only [e₀,exteriorThresholdDensity,L,realFrequencyLog,a]
    rw [realKappa_abs hM m ω]
  have hLog₁ : e₁ = (Real.sqrt |ω-c|)⁻¹*L^2/z := by
    dsimp only [e₁,exteriorThresholdDensity,L,realFrequencyLog,z]
    rw [realKappa_abs hM m ω,show ω-c-(-c) = ω by ring]
    change (Real.sqrt |ω-c|)⁻¹*(1+Real.log (1+(Real.sqrt (|ω-c| * (s * |ω|)))⁻¹))^2/(1+|ω-c|) =
      (Real.sqrt |ω-c|)⁻¹*(1+Real.log (1+(Real.sqrt (|ω| * (s * |ω-c|)))⁻¹))^2/(1+|ω-c|)
    rw [show |ω-c| * (s * |ω|) = |ω| * (s * |ω-c|) by ring]
  have hDen : a*b^2 ≤ a^3*b^3 := by
    have hab : 1 ≤ a^2*b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hb
    calc
      _ = (a*b^2)*1 := by rw [mul_one]
      _ ≤ (a*b^2)*(a^2*b) := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by ring
  have hFar : (Real.sqrt |ω|)⁻¹*L^2/(a^3*b^3) ≤ e₀/b^2 := by
    rw [hLog₀,div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
  have hNearNumerator :
      M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹*L^2 = (M/Real.sqrt s)*e₁*z := by
    rw [realKappa_abs hM m ω]
    change M*(Real.sqrt (s * |ω-c|))⁻¹*L^2 = (M/Real.sqrt s)*e₁*z
    rw [Real.sqrt_mul hs,mul_inv,mul_assoc (M/Real.sqrt s) e₁ z,hLog₁,
      div_mul_cancel₀ _ hzp.ne']
    simp only [div_eq_mul_inv]
    ring
  have hNear : M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹*L^2/(a^3*b^3) ≤ K*(e₁/b^2) := by
    rw [hNearNumerator]
    calc
      _ ≤ (M/Real.sqrt s)*e₁*(a*C*b)/(a^3*b^3) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz (mul_nonneg (div_nonneg hM.le (Real.sqrt_nonneg _)) hE₁))
          (by positivity)
      _ = K*(e₁/b^2)/a^2 := by
        dsimp only [K]
        field_simp [hap.ne',hbp.ne']
      _ ≤ _ := div_le_self (mul_nonneg hK (div_nonneg hE₁ (sq_nonneg _))) (one_le_pow₀ ha)
  change ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹)*L^2/(a^3*b^3) ≤
    e₀/b^2+K*(e₁/b^2)
  rw [add_mul,add_div]
  exact add_le_add hFar hNear

/-- Both singular frequency factors are integrable on the real axis,
and the masses can be summed over all azimuthal indices. -/
theorem realClosedFrequencyWeight_integrable_summable {M : ℝ} (hM : 0 < M) :
    (∀ m, Integrable (realClosedFrequencyWeight M m)) ∧
    Summable (fun m : ℤ => ∫ ω, realClosedFrequencyWeight M m ω) := by
  let s := 2*M^2
  let c := fun m : ℤ => (m:ℝ)/(2*M)
  let K := (M/Real.sqrt s)*(1+(2*M)⁻¹)
  let g₀ := fun m ω => exteriorThresholdDensity s (c m) ω/scale m^2
  let g₁ := fun m ω => exteriorThresholdDensity s (-c m) (ω-c m)/scale m^2
  let g := fun m ω => g₀ m ω+K*g₁ m ω
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨_,_,h⟩ := exteriorThresholdDensity_integrable hs
  have hI₀ (m : ℤ) : Integrable (g₀ m) := ((h (c m)).1).div_const _
  have hI₁ (m : ℤ) : Integrable (g₁ m) := ((h (-c m)).1.comp_sub_right (c m)).div_const _
  have hS₀ : Summable (fun m => ∫ ω, g₀ m ω) := by
    simpa only [g₀,integral_div] using exteriorThresholdDensity_integral_summable hs c
  have hS₁ : Summable (fun m => ∫ ω, g₁ m ω) := by
    simpa only [g₁,integral_div,integral_sub_right_eq_self] using
      exteriorThresholdDensity_integral_summable hs (fun m => -c m)
  have hI (m : ℤ) : Integrable (g m) := (hI₀ m).add ((hI₁ m).const_mul K)
  have hS : Summable (fun m => ∫ ω, g m ω) := by
    simpa only [g,integral_add (hI₀ _) ((hI₁ _).const_mul K),integral_const_mul] using
      hS₀.add (hS₁.mul_left K)
  have hG (m : ℤ) (ω : ℝ) : realClosedFrequencyWeight M m ω ≤ g m ω :=
    realClosedFrequencyWeight_bound hM m ω
  have hW (m : ℤ) : Integrable (realClosedFrequencyWeight M m) := by
    have hMeas : Measurable (realClosedFrequencyWeight M m) := by
      unfold realClosedFrequencyWeight realFrequencyLog realKappa
      fun_prop
    apply (hI m).mono' hMeas.aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (realClosedFrequencyWeight_nonneg hM m ω)]
      exact hG m ω
  exact ⟨hW,Summable.of_nonneg_of_le
    (fun m => integral_nonneg (realClosedFrequencyWeight_nonneg hM m))
    (fun m => integral_mono (hW m) (hI m) (hG m)) hS⟩

end
end ExtremalKerr
