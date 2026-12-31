import ExtremalKerr.StationaryConvolutionJetApproximation

/-! Quantitative consistency of the regularized spatial operator. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction

variable {E B I ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype B] [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
private theorem spatialJetSquares_add_le (d : B → E) (n : ℕ) {u v : E → ι → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (fun y => u y i)) (hv : ∀ i, ContDiff ℝ ∞ (fun y => v y i)) (x : E) :
    spatialJetSquares d n (fun y i => u y i+v y i) x ≤
      2*(spatialJetSquares d n u x+spatialJetSquares d n v x) := by
  unfold spatialJetSquares
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [iterDirectional_add d w.1 (hu i) (hv i)]
  nlinarith only [sq_nonneg (iterDirectional d w.1 (fun y => u y i) x -
    iterDirectional d w.1 (fun y => v y i) x)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem unregularizedSpatial_smooth (c : StationarySymmetricSystem E ι J)
    {u : E → ι → ℝ} (hu : ∀ j, ContDiff ℝ ∞ (fun y => u y j)) (i : ι) :
    ContDiff ℝ ∞ (fun y => c.unitMassSystem.normalizedSpatialAction u y i) := by
  simp only [unitMassSystem_normalizedSpatialAction]
  exact (ContDiff.sum fun j _ => (c.lower_smooth i j).mul (hu j)).sub
    (ContDiff.sum fun a _ => ContDiff.sum fun j _ => (c.flux_smooth a i j).mul
      (directional_smooth (hu j) (c.direction a)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem unregularizedSpatial_compact (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (u : E → ι → ℝ) (i : ι) :
    HasCompactSupport (fun x => c.unitMassSystem.normalizedSpatialAction u x i) :=
  hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun x hx => by_contra fun hn => hx (by
      simp [unitMassSystem_normalizedSpatialAction,hc.lower_eq_zero x hn,hc.flux_eq_zero _ x hn])) hS.isClosed)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem unregularizedSpatial_sub (c : StationarySymmetricSystem E ι J)
    {u v : E → ι → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (fun y => u y i))
    (hv : ∀ i, ContDiff ℝ ∞ (fun y => v y i)) :
    c.unitMassSystem.normalizedSpatialAction (fun y i => u y i-v y i) =
      fun y i => c.unitMassSystem.normalizedSpatialAction u y i -
        c.unitMassSystem.normalizedSpatialAction v y i := by
  funext x i
  have h (a : J) (j : ι) :
      directional (c.direction a) (fun y => u y j-v y j) x =
        directional (c.direction a) (fun y => u y j) x-directional (c.direction a) (fun y => v y j) x := by
    change fderiv ℝ ((fun y => u y j)-(fun y => v y j)) x (c.direction a) = _
    rw [fderiv_sub ((hu j).differentiable (by simp) x) ((hv j).differentiable (by simp) x)]
    rfl
  simp_rw [unitMassSystem_normalizedSpatialAction,h,mul_sub,Finset.sum_sub_distrib]
  ring

/-- The mass-weighted regularized generator approximates the original
spatial operator at order `ε` in the norm of the spatial jet through
order `n`, with two extra derivatives of the input on the right. -/
theorem ConstantOutside.mollifiedGenerator_massConsistency
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (b : Module.Basis I ℝ E) (e : I → B) (he : ∀ a, d (e a) = b a)
    (a : J → B) (ha : ∀ j, d (a j) = c.direction j) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k),
      (∀ y, 0 ≤ k y) → (∫ y, k y ∂μ) = 1 →
      ∀ {ε : ℝ}, 0 ≤ ε → tsupport k ⊆ Metric.closedBall 0 ε →
      ∀ (u : ι → E →ᵇ ℝ), (∀ i, ContDiff ℝ ∞ (u i : E → ℝ)) →
        (∀ i, HasCompactSupport (u i : E → ℝ)) →
        (∫ x, spatialJetSquares d n (fun y i =>
          (c.mass y *ᵥ (fun j => c.mollifiedGenerator μ hk hkc hS hc u j y)) i -
            c.unitMassSystem.normalizedSpatialAction (fun z j => u j z) y i) x ∂μ) ≤
          C*ε^2*(∫ x, spatialJetSquares d (n+2) (fun y j => u j y) x ∂μ) := by
  obtain ⟨A,hA,hApprox⟩ := integral_spatialJetSquares_boundedConvolution_sub_le (ι := ι) μ d b e he n
  obtain ⟨B₀,hB₀,hApprox'⟩ := integral_spatialJetSquares_boundedConvolution_sub_le (ι := ι) μ d b e he (n+1)
  obtain ⟨D,hD,hSpace⟩ := (hc.unitMassSystem c).normalizedSpatialAction_jetSquares_le _ hS d a ha n
  obtain ⟨D₁,hD₁,hSpace'⟩ := (hc.unitMassSystem c).normalizedSpatialAction_jetSquares_le _ hS d a ha (n+1)
  refine ⟨2*(A*D₁+D*B₀),by positivity,?_⟩
  intro k hk hkc hk₀ hk₁ ε hε hkr u hu huc
  let J₀ := boundedConvolution μ hk.continuous hkc
  let U (x : E) (i : ι) := u i x
  let V (x : E) (i : ι) := J₀ (u i) x
  let W (x : E) (i : ι) := V x i-U x i
  let g := c.mollifiedSpatialOperator μ hk hkc hS hc u
  let s₁ (x : E) (i : ι) := J₀ (g i) x-g i x
  let s₂ := c.unitMassSystem.normalizedSpatialAction W
  let M := ∫ x, spatialJetSquares d (n+2) U x ∂μ
  have hnorm : (∫ x, ‖k x‖ ∂μ) ≤ 1 := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hk₀ _)] using hk₁.le
  have hV (i : ι) := boundedConvolution_smooth μ hk hkc (u i)
  have hVc (i : ι) := boundedConvolution_hasCompactSupport μ hk.continuous hkc (u i) (huc i)
  have hW (i : ι) : ContDiff ℝ ∞ (fun y => W y i) := (hV i).sub (hu i)
  have hWc (i : ι) : HasCompactSupport (fun y => W y i) := (hVc i).sub (huc i)
  have hg (i : ι) := c.mollifiedSpatialOperator_smooth μ hk hkc hS hc u i
  have hgc (i : ι) := c.mollifiedSpatialOperator_compactSupport μ hk hkc hS hc u i
  have h1 (i : ι) : ContDiff ℝ ∞ (fun y => s₁ y i) :=
    (boundedConvolution_smooth μ hk hkc (g i)).sub (hg i)
  have h1c (i : ι) : HasCompactSupport (fun y => s₁ y i) :=
    (boundedConvolution_hasCompactSupport μ hk.continuous hkc (g i) (hgc i)).sub (hgc i)
  have h2 (i : ι) := c.unregularizedSpatial_smooth hW i
  have h2c (i : ι) := c.unregularizedSpatial_compact hS hc W i
  have hP (y : E) (i : ι) : g i y = c.unitMassSystem.normalizedSpatialAction V y i :=
    (c.mollifiedSpatialOperator_apply μ hk hkc hS hc u y i).trans
      (c.unitMassSystem_normalizedSpatialAction V y i).symm
  have hEq (y : E) (i : ι) :
      (c.mass y *ᵥ (fun j => c.mollifiedGenerator μ hk hkc hS hc u j y)) i -
        c.unitMassSystem.normalizedSpatialAction U y i = s₁ y i+s₂ y i := by
    rw [c.mass_mul_mollifiedGenerator μ hk hkc hS hc u y]
    unfold s₁ s₂ W
    rw [c.unregularizedSpatial_sub hV hu]
    change J₀ (g i) y - _ = (J₀ (g i) y-g i y)+_
    rw [hP]
    ring
  have hIntg := integrable_spatialJetSquares μ d (n+1) (fun y i => g i y) hg hgc
  have hIntV := integrable_spatialJetSquares μ d (n+2) V hV hVc
  have hIntW := integrable_spatialJetSquares μ d (n+1) W hW hWc
  have hInt₁ := integrable_spatialJetSquares μ d n s₁ h1 h1c
  have hInt₂ := integrable_spatialJetSquares μ d n s₂ h2 h2c
  have hGint : (∫ x, spatialJetSquares d (n+1) (fun y i => g i y) x ∂μ) ≤
      D₁*(∫ x, spatialJetSquares d (n+2) V x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono hIntg (hIntV.const_mul D₁)
    intro x
    simpa only [hP] using hSpace' V hV x
  have h1B : (∫ x, spatialJetSquares d n s₁ x ∂μ) ≤ A*D₁*ε^2*M := by
    have h := (hApprox hk hkc hk₀ hk₁ hε hkr g hg hgc).trans
      (mul_le_mul_of_nonneg_left (hGint.trans (mul_le_mul_of_nonneg_left
        (integral_spatialJetSquares_boundedConvolution_le μ hk hkc hnorm d (n+2) u hu huc) hD₁))
        (mul_nonneg hA (sq_nonneg _)))
    exact h.trans_eq (by ring)
  have h2B : (∫ x, spatialJetSquares d n s₂ x ∂μ) ≤ D*B₀*ε^2*M := by
    have h := integral_mono hInt₂ (hIntW.const_mul D) (hSpace W hW)
    change (∫ x, spatialJetSquares d n s₂ x ∂μ) ≤ ∫ x, D*spatialJetSquares d (n+1) W x ∂μ at h
    rw [integral_const_mul D] at h
    have hh := mul_le_mul_of_nonneg_left (hApprox' hk hkc hk₀ hk₁ hε hkr u hu huc) hD
    exact (h.trans hh).trans_eq (by ring)
  have hEq' :
      (fun y i => (c.mass y *ᵥ (fun j => c.mollifiedGenerator μ hk hkc hS hc u j y)) i -
        c.unitMassSystem.normalizedSpatialAction U y i) = fun y i => s₁ y i+s₂ y i :=
    funext fun y => funext (hEq y)
  rw [hEq']
  have hInt := integrable_spatialJetSquares μ d n (fun y i => s₁ y i+s₂ y i)
    (fun i => (h1 i).add (h2 i)) (fun i => (h1c i).add (h2c i))
  have h := integral_mono hInt ((hInt₁.add hInt₂).const_mul 2) (spatialJetSquares_add_le d n h1 h2)
  change (∫ x, spatialJetSquares d n (fun y i => s₁ y i+s₂ y i) x ∂μ) ≤
    ∫ x, 2*(spatialJetSquares d n s₁ x+spatialJetSquares d n s₂ x) ∂μ at h
  rw [integral_const_mul 2] at h
  have hAdd : (∫ x, spatialJetSquares d n s₁ x+spatialJetSquares d n s₂ x ∂μ) =
      (∫ x, spatialJetSquares d n s₁ x ∂μ)+(∫ x, spatialJetSquares d n s₂ x ∂μ) :=
    integral_add hInt₁ hInt₂
  rw [hAdd] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (add_le_add h1B h2B) (by norm_num))).trans_eq (by ring)

end
end ExtremalKerr.StationarySymmetricSystem
