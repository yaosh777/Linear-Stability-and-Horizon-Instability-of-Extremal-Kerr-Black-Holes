import ExtremalKerr.KerrSpatialPairing
import ExtremalKerr.Retarded

/-! The vertical sides of the frequency contour at fixed positive heights. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory AngularSpectral Chart
open scoped Topology InnerProductSpace
attribute [local instance] positivePeriod

set_option maxHeartbeats 850000 in
/-- For any positive height interval, the phase-weighted vertical integrals
of the actual switched Cauchy response tend to zero as the real frequency
goes to either infinity. The angular cutoffs may vary along the sequence
of vertical sides. -/
theorem CauchyEstimates.cumulativeSpatialPairing_vertical_zero
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M) (hF : FrameSmooth M F)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) (m : ℤ) (N : ℝ → ℕ)
    {x : ℝ → ℝ} (hx : Tendsto (fun R => |x R|) atTop atTop)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    Tendsto (fun R => ∫ η in a..b, oscillate d (ExtremalKerr.line η (x R))*
      kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line η (x R))) atTop (𝓝 0) := by
  let H₀ := max a b
  let H₁ := min a b
  have hH₁ : 0 < H₁ := lt_min ha hb
  obtain ⟨C,hC,hB⟩ := h.cumulativeSpatialPairing_strip_bound hM hF H₀ 0 0 hψ hψc
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let A := Real.exp (|d| * H₀)*(C/H₁)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hw : Tendsto (fun R => A*(|x R|)⁻¹) atTop (𝓝 0) := by
    have hi : Tendsto (fun R => (|x R|)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
    simpa only [mul_zero] using hi.const_mul A
  apply vertical_zero_of_uniform_decay hw
  filter_upwards [hx.eventually (eventually_gt_atTop (max 1 (2*|(m:ℝ)|/M)))] with R hR η hη
  have hη₀ : 0 < η := hH₁.trans_le hη.1
  have hηH : η ≤ H₀ := hη.2
  have hω : 0 < |x R| := zero_lt_one.trans ((le_max_left _ _).trans_lt hR)
  have hhigh : 2*|(m:ℝ)| ≤ M*|x R| := by
    rw [mul_comm M]
    exact (div_le_iff₀ hM).mp ((le_max_right _ _).trans hR.le)
  let ζ := ExtremalKerr.line η (x R)
  change ‖oscillate d ζ*kerrCumulativeSpatialPairing hM m (N R) L ψ ζ‖ ≤ A*(|x R|)⁻¹
  have hζ : 0 < ζ.im := by simpa [ζ] using hη₀
  have hPhase : ‖oscillate d ζ‖ ≤ Real.exp (|d| * H₀) := by
    change ‖oscillate d (ExtremalKerr.line η (x R))‖ ≤ _
    rw [oscillate_norm]
    exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self d) hη.2 hη₀.le (abs_nonneg _))
  by_cases hs : 8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)
  · obtain ⟨_,hEst⟩ := hB m (N R) hζ (by simpa only [ζ,line_im] using hηH)
      (by simpa [ζ] using abs_pos.mp hω) (by simpa [ζ] using hhigh) hs
    let f := fun y => (Real.exp (-y/2):ℂ)*⟪ψ y,kerrCumulativeResponse hM m (N R) ζ (L ζ) y⟫_ℂ
    have hC' : η*|x R| * (∫ y, ‖f y‖) ≤ C := by
      simpa only [pow_zero,one_mul,div_one,ζ,line_re,line_im] using hEst
    have hShift : ‖kerrCumulativeSpatialPairing hM m (N R) L ψ ζ‖ ≤ C/H₁*(|x R|)⁻¹ := by
      have hh : H₁*|x R| * (∫ y, ‖f y‖) ≤ C :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη.1 hω.le)
          (integral_nonneg fun y => norm_nonneg _)).trans hC'
      have hu : (∫ y, ‖f y‖) ≤ C/(H₁*|x R|) :=
        (le_div_iff₀ (mul_pos hH₁ hω)).mpr (by rw [mul_comm (∫ y, ‖f y‖)]; exact hh)
      have he : C/(H₁*|x R|) = C/H₁*(|x R|)⁻¹ := by
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      have hn : ‖∫ y, f y‖ ≤ ∫ y, ‖f y‖ := norm_integral_le_integral_norm f
      exact hn.trans (hu.trans_eq he)
    rw [norm_mul]
    exact (mul_le_mul hPhase hShift (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by dsimp [A]; ring)
  · have hz (y : ℝ) : kerrCumulativeResponse hM m (N R) ζ (L ζ) y = 0 := by
      unfold kerrCumulativeResponse
      exact dite_eq_right (fun hh => hs hh.2)
    have hh : kerrCumulativeSpatialPairing hM m (N R) L ψ ζ = 0 := by
      simp [kerrCumulativeSpatialPairing,hz]
    rw [hh,mul_zero,norm_zero]
    exact mul_nonneg hA (inv_nonneg.mpr (abs_nonneg _))

/-- On each finite frequency rectangle, a common angular cutoff can be
chosen above any prescribed starting index. -/
theorem exists_admissible_rectangle_cutoff (M : ℝ) (m : ℤ) (R a b : ℝ) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∀ ζ ∈ Complex.reProdIm (uIcc (-R) R) (uIcc a b),
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n := by
  have hK : IsCompact (Complex.reProdIm (uIcc (-R) R) (uIcc a b)) :=
    isCompact_uIcc.reProdIm isCompact_uIcc
  have hV : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hNorm : Continuous (fun ζ => 8*‖kerrModePotential M m ζ‖) :=
    hV.continuous.norm.const_mul _
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hNorm.continuousOn
  obtain ⟨k,hk⟩ := exists_nat_gt B
  let n := max k n₀
  refine ⟨n,le_max_right _ _,fun ζ hζ => ?_⟩
  have hkN : (k:ℝ) ≤ n := by exact_mod_cast le_max_left k n₀
  have hN : (n:ℝ) ≤ midpointMargin m n := by unfold midpointMargin; linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
  exact ((le_abs_self _).trans (hB ζ hζ)).trans_lt (hk.trans_le (hkN.trans hN))

set_option maxHeartbeats 800000 in
/-- When each expanding rectangle uses an admissible common cutoff, the
difference of its truncated horizontal integrals tends to zero. -/
theorem CauchyEstimates.cumulativeSpatialPairing_horizontal_difference
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M) (hF : FrameSmooth M F)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) (m : ℤ) (N : ℝ → ℕ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hN : ∀ᶠ R : ℝ in atTop, ∀ ζ ∈ Complex.reProdIm (uIcc (-R) R) (uIcc a b),
      8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)) :
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
    let V := fun R ζ => oscillate d ζ*kerrCumulativeSpatialPairing hM m (N R) L ψ ζ
    Tendsto (fun R => (∫ x in -R..R, V R (ExtremalKerr.line a x)) -
      ∫ x in -R..R, V R (ExtremalKerr.line b x)) atTop (𝓝 0) := by
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let V := fun R ζ => oscillate d ζ*kerrCumulativeSpatialPairing hM m (N R) L ψ ζ
  have hR := h.cumulativeSpatialPairing_vertical_zero hM hF ha hb d m N
    (x := id) tendsto_abs_atTop_atTop hψ hψc
  have hL := h.cumulativeSpatialPairing_vertical_zero hM hF ha hb d m N
    (x := fun R => -R) (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot) hψ hψc
  have ht : Tendsto (fun R => I*(∫ y in a..b, V R (ExtremalKerr.line y (-R))) -
      I*(∫ y in a..b, V R (ExtremalKerr.line y R))) atTop (𝓝 0) := by
    simpa only [id_eq,mul_zero,sub_zero] using (hL.const_mul I).sub (hR.const_mul I)
  apply ht.congr'
  filter_upwards [hN] with R hNR
  let Ω := {ζ : ℂ | 0 < ζ.im} ∩
    {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)}
  have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const)
  have hV : DifferentiableOn ℂ (V R) Ω := by
    have hPhase : Differentiable ℂ (oscillate d) := by unfold oscillate; fun_prop
    exact hPhase.differentiableOn.mul (h.cumulativeSpatialPairing_hol hM m (N R) hΩ
      (fun ζ hz => hz) hψ hψc)
  have hSub : Complex.reProdIm (uIcc (-R) R) (uIcc a b) ⊆ Ω := fun ζ hζ =>
    ⟨between_pos ha hb (Complex.mem_reProdIm.mp hζ).2,hNR ζ hζ⟩
  have he := integral_boundary_rect_eq_zero_of_differentiableOn (V R)
    (ExtremalKerr.line a (-R)) (ExtremalKerr.line b R)
    (hV.mono (by
      simpa only [line_re,line_im] using hSub))
  rw [line_re,line_re,line_im,line_im] at he
  have he' : (∫ x in -R..R, V R (ExtremalKerr.line a x)) -
      (∫ x in -R..R, V R (ExtremalKerr.line b x)) +
      I*(∫ y in a..b, V R (ExtremalKerr.line y R)) -
      I*(∫ y in a..b, V R (ExtremalKerr.line y (-R))) = 0 := by
    simpa only [line,ofReal_neg,smul_eq_mul] using he
  linear_combination -he'

end
end ExtremalKerr
