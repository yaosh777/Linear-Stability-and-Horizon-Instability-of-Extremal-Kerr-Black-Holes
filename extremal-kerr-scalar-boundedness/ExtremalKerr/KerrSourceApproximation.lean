import ExtremalKerr.KerrSourceWeight

/-! Horizon cutoffs converge in the weight of the transformed equation. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory Chart AngularSpectral Radial.Entire
open scoped Topology

/-- A cutoff equal to one on increasingly large compact radial intervals. -/
def sourceHorizonCutoff (n : ℕ) (y : ℝ) : ℝ :=
  min 1 (max 0 (y+n))

theorem sourceHorizonCutoff_bounds (n : ℕ) (y : ℝ) :
    0 ≤ sourceHorizonCutoff n y ∧ sourceHorizonCutoff n y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

/-- For a continuous source with finite weighted square norm, cutting off the
horizon gives convergence in that norm. A source vanishing past an outer radius
has compact support after each cutoff. -/
theorem weightedSource_horizonApproximation {M s : ℝ} {L : ℝ → AngularCoefficients}
    (hL : Continuous L) (hI : Integrable (fun y => ‖(kerrAxisWeight M s y:ℂ) • L y‖^2))
    {Y : ℝ} (hY : ∀ y, Y < y → L y = 0) :
    let Lₙ := fun (n : ℕ) y => (sourceHorizonCutoff n y:ℂ) • L y
    (∀ n, Continuous (Lₙ n) ∧ ∀ y ∉ Icc (-(n:ℝ)) Y, Lₙ n y = 0) ∧
      Tendsto (fun n => ∫ y, ‖(kerrAxisWeight M s y:ℂ) • (Lₙ n y-L y)‖^2) atTop (𝓝 0) := by
  let w := kerrAxisWeight M s
  let Lₙ := fun (n : ℕ) y => (sourceHorizonCutoff n y:ℂ) • L y
  let E := fun (n : ℕ) y => ‖(w y:ℂ) • (Lₙ n y-L y)‖^2
  have hLc (n : ℕ) : Continuous (Lₙ n) := by
    unfold Lₙ sourceHorizonCutoff
    fun_prop
  constructor
  · refine fun n => ⟨hLc n,?_⟩
    intro y hy
    by_cases hleft : y < -(n:ℝ)
    · have h0 : y+(n:ℝ) ≤ 0 := by linarith
      simp [sourceHorizonCutoff,max_eq_left h0]
    · have hright : Y < y := lt_of_not_ge fun h' => hy ⟨le_of_not_gt hleft,h'⟩
      simp [hY y hright]
  · have hw : Continuous w := by unfold w kerrAxisWeight; fun_prop
    have hEc (n : ℕ) : Continuous (E n) :=
      ((continuous_ofReal.comp hw).smul ((hLc n).sub hL)).norm.pow 2
    have hB (n : ℕ) (y : ℝ) : ‖E n y‖ ≤ ‖(w y:ℂ) • L y‖^2 := by
      obtain ⟨hn₀,hn₁⟩ := sourceHorizonCutoff_bounds n y
      have hn : ‖(sourceHorizonCutoff n y:ℂ)-1‖ ≤ 1 := by
        rw [← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hn₁)]
        linarith
      have hDiff : Lₙ n y-L y = ((sourceHorizonCutoff n y:ℂ)-1) • L y := by
        simp only [Lₙ,sub_smul,one_smul]
      dsimp only [E]
      rw [Real.norm_of_nonneg (sq_nonneg _),hDiff,smul_comm (w y:ℂ),norm_smul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hn) 2
    have hPt (y : ℝ) : Tendsto (fun n => E n y) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1-y)] with n hn
      have hn' : 1 ≤ y+(n:ℝ) := by linarith
      have h0 : 0 ≤ y+(n:ℝ) := zero_le_one.trans hn'
      have hCut : sourceHorizonCutoff n y = 1 := by
        rw [sourceHorizonCutoff,max_eq_right h0,min_eq_left hn']
      simp only [E,Lₙ,hCut,Complex.ofReal_one,one_smul,sub_self,smul_zero,norm_zero,
        zero_pow (by decide : (2:ℕ) ≠ 0)]
    have h := tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => ‖(w y:ℂ) • L y‖^2)
      (Filter.Eventually.of_forall fun n => (hEc n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall (hB n))
      hI (Filter.Eventually.of_forall hPt)
    simpa only [integral_zero] using h

/-- The actual Cauchy cutoff source admits compact radial approximations up to
the horizon, with the correct radial weight in the convergence statement. -/
theorem CauchyEstimates.logarithmicSource_horizonApproximation
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (s : ℝ) (m : ℤ) :
    let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
    let Lₙ := fun (n : ℕ) y => (sourceHorizonCutoff n y:ℂ) • L y
    ∃ Y : ℝ, (∀ n, Continuous (Lₙ n) ∧ ∀ y ∉ Icc (-(n:ℝ)) Y, Lₙ n y = 0) ∧
      Tendsto (fun n => ∫ y, ‖(kerrAxisWeight M s y:ℂ) • (Lₙ n y-L y)‖^2) atTop (𝓝 0) := by
  let X := max 1 (R₀+v*b-M+1)
  have hX : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Real.log X,weightedSource_horizonApproximation
    (logarithmicSourceCoefficients_continuous M b s (h.components.continuous 0) m)
    (h.logarithmicSource_weighted hM s m) ?_⟩
  intro y hy
  have hE := Real.exp_lt_exp.mpr hy
  rw [Real.exp_log hX] at hE
  exact h.logarithmicSource_exterior_zero s m y (by linarith [le_max_right 1 (R₀+v*b-M+1)])

end
end ExtremalKerr
