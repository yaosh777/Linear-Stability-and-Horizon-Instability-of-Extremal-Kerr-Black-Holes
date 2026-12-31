import ExtremalKerr.BoundedConvolutionL2Approximation
import ExtremalKerr.StationaryMollifiedJetBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Squared integral approximation in every spatial derivative order. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff BoundedContinuousFunction

variable {E B I ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype B] [Fintype I] [Fintype ι]

/-- A basis among the chosen directions controls the norm of the full
spatial derivative in terms of the same directional-derivative family. -/
theorem fderiv_iterDirectional_sq_le_spatialJetSquares
    (d : B → E) (b : Module.Basis I ℝ E) (e : I → B) (he : ∀ a, d (e a) = b a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (w : BoundedWords B m) (u : E → ι → ℝ) (i : ι) (x : E),
      ‖fderiv ℝ (iterDirectional d w.1 (fun y => u y i)) x‖^2 ≤
        C*spatialJetSquares d (m+1) u x := by
  let K (j : I) : E →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
  let C := ∑ j, ‖K j‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro m w u i x
  let r := √(spatialJetSquares d (m+1) u x)
  let D := fderiv ℝ (iterDirectional d w.1 (fun y => u y i)) x
  have hDir (j : I) : ‖D (b j)‖ ≤ r := by
    rw [← he j,Real.norm_eq_abs]
    exact abs_derivative_le_jet d (w := e j :: w.1) (by simpa using Nat.succ_le_succ w.2) u x i
  have hL : ‖D‖ ≤ C*r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (Real.sqrt_nonneg _))
    intro v
    have hrepr : D v = ∑ j, (b.repr v j) • D (b j) := by
      calc
        _ = D (∑ j, b.repr v j • b j) := congrArg D (b.sum_repr v).symm
        _ = _ := by simp only [_root_.map_sum,map_smul]
    rw [hrepr]
    apply (norm_sum_le _ _).trans
    unfold C
    rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul,mul_right_comm]
    have hK : ‖b.repr v j‖ ≤ ‖K j‖*‖v‖ := (K j).le_opNorm v
    exact mul_le_mul hK (hDir j) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hPos : 0 ≤ spatialJetSquares d (m+1) u x := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hPow := pow_le_pow_left₀ (norm_nonneg _) hL 2
  rwa [mul_pow,show r^2 = spatialJetSquares d (m+1) u x from Real.sq_sqrt hPos] at hPow

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]

/-- Smoothing error in the squared integral of the spatial jet
through order `n`, controlled by the derivatives through order `n+1`. -/
theorem integral_spatialJetSquares_boundedConvolution_sub_le
    (d : B → E) (b : Module.Basis I ℝ E) (e : I → B) (he : ∀ a, d (e a) = b a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k),
        (∀ y, 0 ≤ k y) → (∫ y, k y ∂μ) = 1 →
        ∀ {ε : ℝ}, 0 ≤ ε → tsupport k ⊆ Metric.closedBall 0 ε →
        ∀ (u : ι → E →ᵇ ℝ), (∀ i, ContDiff ℝ ∞ (u i : E → ℝ)) →
          (∀ i, HasCompactSupport (u i : E → ℝ)) →
          (∫ x, spatialJetSquares d n (fun y i => boundedConvolution μ hk.continuous hkc (u i) y - u i y) x ∂μ) ≤
            C*ε^2 * ∫ x, spatialJetSquares d (n+1) (fun y i => u i y) x ∂μ := by
  obtain ⟨C,hC,hB⟩ := fderiv_iterDirectional_sq_le_spatialJetSquares (ι := ι) d b e he
  let total : ℝ := ∑ _w : BoundedWords B n, ∑ _i : ι, C
  refine ⟨total,Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC,?_⟩
  intro k hk hkc hk₀ hk₁ ε hε hkr u hu huc
  let U (x : E) (i : ι) := u i x
  let V (x : E) (i : ι) := boundedConvolution μ hk.continuous hkc (u i) x - u i x
  let M := ∫ x, spatialJetSquares d (n+1) U x ∂μ
  have hM := integrable_spatialJetSquares μ d (n+1) U hu huc
  have hv (i : ι) : ContDiff ℝ ∞ (fun x => V x i) := (boundedConvolution_smooth μ hk hkc (u i)).sub (hu i)
  have hvc (i : ι) : HasCompactSupport (fun x => V x i) :=
    (boundedConvolution_hasCompactSupport μ hk.continuous hkc (u i) (huc i)).sub (huc i)
  have hI (w : BoundedWords B n) (i : ι) :
      Integrable (fun x => (iterDirectional d w.1 (fun y => V y i) x)^2) μ :=
    ((iterDirectional_smooth d w.1 (hv i)).continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two,Pi.mul_apply] using (iterDirectional_hasCompactSupport d w.1 (hvc i)).mul_right
        (f' := iterDirectional d w.1 (fun y => V y i)))
  have h (w : BoundedWords B n) (i : ι) :
      (∫ x, (iterDirectional d w.1 (fun y => V y i) x)^2 ∂μ) ≤ C*ε^2*M := by
    let v := boundedSpatialJet d w.1 (u i) (hu i) (huc i)
    have hvs : ContDiff ℝ ∞ (v : E → ℝ) := iterDirectional_smooth d w.1 (hu i)
    have hvcs : HasCompactSupport (v : E → ℝ) := iterDirectional_hasCompactSupport d w.1 (huc i)
    have hvd : HasCompactSupport (fderiv ℝ (v : E → ℝ)) := hvcs.fderiv ℝ
    have hD : Integrable (fun x => ‖fderiv ℝ (v : E → ℝ) x‖^2) μ :=
      ((hvs.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport (by
        simpa only [pow_two,Pi.mul_apply] using hvd.norm.mul_right
          (f' := fun x => ‖fderiv ℝ (v : E → ℝ) x‖))
    have hD' : (∫ x, ‖fderiv ℝ (v : E → ℝ) x‖^2 ∂μ) ≤ C*M := by
      rw [← integral_const_mul C]
      exact integral_mono hD (hM.const_mul C) (hB n w U i)
    change (∫ x, (iterDirectional d w.1
      (fun y => boundedConvolution μ hk.continuous hkc (u i) y - u i y) x)^2 ∂μ) ≤ _
    rw [iterDirectional_sub d w.1 (boundedConvolution_smooth μ hk hkc (u i)) (hu i)]
    simp_rw [iterDirectional_boundedConvolution_input μ hk hkc d w.1 (u i) (hu i) (huc i)]
    have hApprox :=
      boundedConvolution_integral_sq_sub_le μ hk.continuous hkc hk₀ hk₁ hε hkr v (hvs.of_le (by simp)) hvcs
    exact hApprox.trans ((mul_le_mul_of_nonneg_left hD' (sq_nonneg _)).trans_eq (by ring))
  change (∫ x, spatialJetSquares d n V x ∂μ) ≤ total*ε^2*M
  unfold spatialJetSquares
  rw [integral_finsetSum _ (fun w _ => integrable_finsetSum _ fun i _ => hI w i)]
  unfold total
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [integral_finsetSum _ (fun i _ => hI w i)]
  exact Finset.sum_le_sum fun i _ => h w i

end
end ExtremalKerr.StationarySymmetricSystem
