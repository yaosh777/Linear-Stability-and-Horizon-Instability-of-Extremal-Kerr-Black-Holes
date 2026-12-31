import ExtremalKerr.StationaryMollifiedTimeEnergy

/-! Stability in the zeroth-order mass energy for forced regularized
equations. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- Uniform forced energy estimate for the regularized equation on
a finite time interval. The force here is the right-hand side in the
equation with the original time matrix. -/
theorem ConstantOutside.mollifiedEvolution_forcedEnergy
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k),
        (∀ x, k (-x) = k x) → (∫ x, ‖k x‖ ∂μ) ≤ 1 →
        ∀ {T : ℝ}, 0 ≤ T → ∀ {u du : ℝ → ι → E →ᵇ ℝ},
          (∀ t, HasDerivAt u (du t) t) → Continuous du →
          ∀ {Q : Set E}, IsCompact Q → (∀ s x, x ∉ Q → ∀ i, u s i x = 0) →
          ∀ {F : ℝ → E → ι → ℝ} {R : ℝ}, 0 ≤ R →
            (∀ s ∈ Icc 0 T, ∀ x, c.mass x *ᵥ (fun i => du s i x) =
              c.mass x *ᵥ (fun i => c.mollifiedGenerator μ hk hkc hS hc (u s) i x)+F s x) →
            (∀ s ∈ Icc 0 T, Integrable (fun x => ∑ i, (F s x i)^2) μ ∧
              (∫ x, ∑ i, (F s x i)^2 ∂μ) ≤ R) →
            ∀ t ∈ Icc 0 T,
              (∫ x, c.massDensity (fun y i => u t i y) x ∂μ) ≤
                Real.exp (A*t)*((∫ x, c.massDensity (fun y i => u 0 i y) x ∂μ)+R*t) := by
  obtain ⟨A,hA,hSpace⟩ := hc.mollifiedSpatialEnergy μ c hS
  obtain ⟨D,hD,hMass⟩ := hc.uniform_mass c hS
  have hAD : 0 ≤ 2*A+D := by linarith
  refine ⟨2*A+D,hAD,?_⟩
  intro k hk hkc he hn T hT u du huv hdu Q hQ hQ₀ F R hR hEq hSource t ht
  let G := c.mollifiedGenerator μ hk hkc hS hc
  obtain ⟨hAC,hDer⟩ := c.compactMassEnergy_timeData μ hQ huv hdu hQ₀ hT
  let en (s : ℝ) := ∫ x, c.massDensity (fun y i => u s i y) x ∂μ
  have hRate (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ x, 2*matrixPair (c.mass x) (fun i => u s i x) (fun i => du s i x) ∂μ) ≤
        (2*A+D)*en s+R := by
    let V (x : E) (i : ι) := u s i x
    let p (x : E) := 2*matrixPair (c.mass x) (V x) (fun i => du s i x)
    let g (x : E) := 2*matrixPair (c.mass x) (V x) (fun i => G (u s) i x)
    let f (x : E) := ∑ i, (F s x i)^2
    have hVc (i : ι) : HasCompactSupport (u s i : E → ℝ) :=
      hQ.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by_contra fun hn => hx (hQ₀ s x hn i)) hQ.isClosed)
    have hi {v : ι → E →ᵇ ℝ} :
        Integrable (fun x => matrixPair (c.mass x) (V x) (fun i => v i x)) μ := by
      unfold matrixPair
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (((u s i).continuous.mul (c.mass_smooth i j).continuous).mul (v j).continuous).integrable_of_hasCompactSupport
          (hVc i).mul_right.mul_right
    have hiP : Integrable p μ := hi.const_mul 2
    have hiG : Integrable g μ := hi.const_mul 2
    have hiV : Integrable (c.massDensity V) μ := hi
    have hiF : Integrable f μ := (hSource s hs).1
    have hPt (x : E) : p x ≤ g x + D*c.massDensity V x + f x := by
      have h (z : ι → ℝ) :
          matrixPair (c.mass x) (V x) z = ∑ i, V x i*(c.mass x *ᵥ z) i := by
        simp only [matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
      have hE : p x = g x + ∑ i, 2*V x i*(F s x i) := by
        simp only [p,g,G,h,hEq s hs x,Pi.add_apply,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
      have h0 : (∑ i, (V x i)^2) ≤ D*c.massDensity V x := by
        have hB := hMass x (WithLp.toLp 2 (V x) : EuclideanSpace ℝ ι)
        rw [PiLp.norm_sq_eq_of_L2] at hB
        simpa only [Real.norm_eq_abs,sq_abs,WithLp.ofLp_toLp,massDensity] using hB
      have hY : (∑ i, 2*V x i*F s x i) ≤ (∑ i, (V x i)^2)+f x := by
        unfold f
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (V x i-F s x i)]
      linarith only [hE,hY,h0]
    have hInt := integral_mono hiP ((hiG.add (hiV.const_mul D)).add hiF) hPt
    have hAdd : (∫ x, g x+D*c.massDensity V x+f x ∂μ) =
        (∫ x, g x ∂μ)+D*en s+∫ x, f x ∂μ := by
      calc
        _ = (∫ x, g x+D*c.massDensity V x ∂μ) + ∫ x, f x ∂μ :=
          integral_add (hiG.add (hiV.const_mul D)) hiF
        _ = _ := by
          have h' : (∫ x, g x+D*c.massDensity V x ∂μ) =
              (∫ x, g x ∂μ)+∫ x, D*c.massDensity V x ∂μ := integral_add hiG (hiV.const_mul D)
          rw [h',integral_const_mul D]
    change (∫ x, p x ∂μ) ≤ ∫ x, g x+D*c.massDensity V x+f x ∂μ at hInt
    rw [hAdd] at hInt
    have hG : (∫ x, g x ∂μ) ≤ 2*A*en s := by
      unfold g en
      rw [integral_const_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hSpace hk hkc he hn (u s) hVc) (by norm_num)
    linarith only [hInt,hG,(hSource s hs).2]
  have hFinal := energy_le_exp_integral_of_ae_deriv_le (C := 2*A+D) hT hAD hAC
    (intervalIntegrable_const (c := R)) (by
      filter_upwards [hDer] with s hds hs
      refine ⟨hR,?_⟩
      rw [(hds hs).deriv]
      exact hRate s hs) ht
  simpa only [en,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t R] using hFinal

end
end ExtremalKerr.StationarySymmetricSystem
