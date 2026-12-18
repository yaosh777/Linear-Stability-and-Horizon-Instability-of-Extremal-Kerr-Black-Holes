import ExtremalKerr.KerrPointwiseBound
import ExtremalKerr.KerrDyadicSourceMoments

/-! Quantitative estimates for the actual Cauchy solution from its switched source. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set AngularSpectral Radial.Entire Chart
open scoped Real Topology
attribute [local instance] positivePeriod

set_option maxHeartbeats 900000 in
/-- The integrated real-frequency estimate transfers to uniform-in-time bounds for
the switched Cauchy solution, both mode by mode and summed over azimuth. -/
theorem CauchyEstimates.switchedAzimuthPolar_dyadic_uniform_summable {M : ℝ}
    (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R₀ v γ R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E)
        (_hF : FrameSmooth M F) (_hR : 1 ≤ R) (_hSupport : R₀+v*2 ≤ M+R)
        {budget : ℤ → ℝ} {N : ℝ}, SquareBudget budget N →
      h.RealDyadicSourceBudget R budget →
      ∃ W : ℤ → ℝ, Summable W ∧ (∑' m, W m) ≤ C*N ∧
        (∀ m, 0 ≤ W m ∧ W m ≤ C*late m*budget m) ∧
        ∀ (m : ℤ) (t r : ℝ), M < r →
          r*‖timeCutoff t • azimuthPolar h.cont m (t,r)‖ ≤ W m := by
  obtain ⟨Cr,_,hCr,_,hProfile⟩ := CauchyEstimates.realDyadicProfile_integrable_summable hM
  obtain ⟨Cw,hCw,hWeight⟩ := realDyadicFrequencyWeight_integral hM
  let k := (2*π:ℝ)⁻¹
  let D := k*Cr*Cw
  let C := D*(1+l2size late)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hk hCr) hCw
  have hL : 0 ≤ l2size late := Real.sqrt_nonneg _
  have hDC : D ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg hD hL]
  refine ⟨C,hD.trans hDC,?_⟩
  intro R₀ v γ R F G H J E h hF hR hSupport budget N hN hBudget
  obtain ⟨P,hP,hFreq,_,_⟩ := hProfile h hF hR hSupport hN hBudget
  obtain ⟨_,_,U,_,_,hDom,_,_,hLim,hInv⟩ :=
    h.spatialCauchySignal_real_profile_inversion_both_ends_with_cutoff hM hF
  let w := fun m ω => (Cr*budget m)*realDyadicFrequencyWeight M m ω
  have hActual (m : ℤ) (ω y : ℝ) :
      (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U m ω y)‖ ≤ w m ω := by
    rw [tendsto_nhds_unique (hLim m ω y) (hP m ω y)]
    exact hFreq m y ω
  have hI (m : ℤ) : Integrable (w m) := ((hWeight m).1.const_mul _)
  have hTime := h.switchedAzimuthPolar_bound_of_real_profile hM hDom hInv hI hActual
  let W := fun m => D*late m*budget m
  have hW_eq : W = fun m => D*(late m*budget m) := funext fun m => mul_assoc _ _ _
  obtain ⟨hSum,hTotal⟩ := weighted_sum late_nonneg late_sq_summable hN
  have hW : Summable W := hW_eq.symm ▸ hSum.mul_left D
  refine ⟨W,hW,?_,?_,?_⟩
  · rw [hW_eq,tsum_mul_left]
    calc
      _ ≤ D*(l2size late*N) := mul_le_mul_of_nonneg_left hTotal hD
      _ ≤ C*N := by
        dsimp only [C]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD) hN.1
  · intro m
    exact ⟨mul_nonneg (mul_nonneg hD (late_nonneg m)) (hN.2.1 m),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (late_nonneg m)) (hN.2.1 m)⟩
  · intro m t r hr
    apply (hTime m t r hr).trans
    change k*(∫ ω, (Cr*budget m)*realDyadicFrequencyWeight M m ω) ≤ W m
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWeight m).2
      (mul_nonneg hCr (hN.2.1 m))) hk).trans_eq (by dsimp only [W,D]; ring)

set_option maxHeartbeats 650000 in
/-- Combining the short-time mode estimates and the quantitative switched
estimate gives the closed-exterior bound for the full Cauchy field. -/
theorem CauchyEstimates.closed_weighted_dyadic_bound {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R₀ v γ R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E)
        (_hF : FrameSmooth M F) (_hR : 1 ≤ R) (_hSupport : R₀+v*2 ≤ M+R)
        {budget : ℤ → ℝ} {N : ℝ}, SquareBudget budget N →
      h.RealDyadicSourceBudget R budget →
      ∀ {S : ℤ → ℝ} {Nₛ : ℝ}, Summable S → (∑' m, S m) ≤ Nₛ →
      (∀ m (x : Point M), x.r*‖shortPart F timeCutoff m x‖ ≤ S m) →
      AbsoluteBound M F (Nₛ+C*N) ∧ ∀ m, modeSup M F m ≤ S m+C*late m*budget m := by
  obtain ⟨C,hC,hTime⟩ := CauchyEstimates.switchedAzimuthPolar_dyadic_uniform_summable hM
  refine ⟨C,hC,?_⟩
  intro R₀ v γ R F G H J E h hF hR hSupport budget N hN hBudget S Nₛ hS hSsum hEarly
  obtain ⟨W,hW,hWsum,hMode,hLate⟩ := hTime h hF hR hSupport hN hBudget
  have hTotal : (∑' m, (W m+S m)) ≤ Nₛ+C*N := by
    rw [Summable.tsum_add hW hS,add_comm Nₛ]
    exact add_le_add hWsum hSsum
  obtain ⟨hb,hMode'⟩ := h.closed_weighted_bound_of_mode_estimates hM hW hS hTotal hLate hEarly
  exact ⟨hb,fun m => (hMode' m).trans ((add_le_add (hMode m).2 le_rfl).trans_eq (add_comm _ _))⟩

/-- The closed-exterior estimate in terms of the short-time estimate and
the low-order spacetime norm of the actual switched source. -/
theorem CauchyEstimates.closed_weighted_sourceL2_bound {M R : ℝ} (hM : 0 < M) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (_hF : FrameSmooth M F)
        (_hSupport : R₀+v*2 < M+R),
      ∀ {S : ℤ → ℝ} {Nₛ : ℝ}, Summable S → (∑' m, S m) ≤ Nₛ →
      (∀ m (x : Point M), x.r*‖shortPart F timeCutoff m x‖ ≤ S m) →
      AbsoluteBound M F (Nₛ+C*dyadicSourceL2 M R J) := by
  obtain ⟨C₁,hC₁,hSource⟩ := CauchyEstimates.realDyadicSourceBudget_of_L2 hM hR
  obtain ⟨C₂,hC₂,hTime⟩ := CauchyEstimates.closed_weighted_dyadic_bound hM
  refine ⟨C₂*C₁,mul_nonneg hC₂ hC₁,?_⟩
  intro R₀ v γ F G H J E h hF hSupport S Nₛ hS hTotal hEarly
  obtain ⟨budget,hBudget,hSourceBudget⟩ := hSource h hF hSupport
  have hb := (hTime h hF hR hSupport.le hBudget hSourceBudget hS hTotal hEarly).1
  simpa only [mul_assoc] using hb

end
end ExtremalKerr