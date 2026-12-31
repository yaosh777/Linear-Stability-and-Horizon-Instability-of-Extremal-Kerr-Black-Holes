import ExtremalKerr.StationaryMollifiedComparison
import ExtremalKerr.StationarySpatialInterpolation

/-! Uniform squared-integral convergence of the differentiated regularized states. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff BoundedContinuousFunction

variable {E B ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype J] in
private theorem integrable_massDensity_of_compact (c : StationarySymmetricSystem E ι J)
    {v : E → ι → ℝ} (hv : ∀ i, Continuous (fun x => v x i))
    (hvc : ∀ i, HasCompactSupport (fun x => v x i)) :
    Integrable (c.massDensity v) μ := by
  unfold massDensity matrixPair
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (((hv i).mul (c.mass_smooth i j).continuous).mul (hv j)).integrable_of_hasCompactSupport
      (hvc i).mul_right.mul_right

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] [Fintype J] in
private theorem massDensity_nonnegative (c : StationarySymmetricSystem E ι J)
    (v : E → ι → ℝ) (x : E) : 0 ≤ c.massDensity v x := by
  by_cases hz : v x = 0
  · simp [massDensity,matrixPair,hz]
  · exact (c.mass_pos x (v x) hz).le

omit [FiniteDimensional ℝ E] [Fintype J] in
/-- The mass energy at a fixed order controls the squared integral
of each directional derivative through that order. -/
theorem ConstantOutside.integral_sq_spatialDerivative_le (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (d : B → E) (n : ℕ) (w : BoundedWords B n)
      (u : E → ι → ℝ), (∀ i, ContDiff ℝ ∞ (fun y => u y i)) →
      (∀ i, HasCompactSupport (fun y => u y i)) → ∀ i,
        (∫ x, (iterDirectional d w.1 (fun y => u y i) x)^2 ∂μ) ≤ D*c.spatialJetMass μ d n u := by
  obtain ⟨D,hD,h⟩ := hc.spatialJetSquares_le_mass (B := B) c hS
  refine ⟨D,hD,?_⟩
  intro d n w u hu huc i
  have hi : Integrable (fun x => (iterDirectional d w.1 (fun y => u y i) x)^2) μ :=
    ((iterDirectional_smooth d w.1 (hu i)).continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two,Pi.mul_apply] using
        (iterDirectional_hasCompactSupport d w.1 (huc i)).mul_right
          (f' := iterDirectional d w.1 (fun y => u y i)))
  have hE (q : BoundedWords B n) :
      Integrable (c.massDensity (fun y j => iterDirectional d q.1 (fun z => u z j) y)) μ :=
    integrable_massDensity_of_compact μ c (fun j => (iterDirectional_smooth d q.1 (hu j)).continuous)
      (fun j => iterDirectional_hasCompactSupport d q.1 (huc j))
  have hi' := integrable_spatialJetSquares μ d n u hu huc
  have h₁ (x : E) : (iterDirectional d w.1 (fun y => u y i) x)^2 ≤ spatialJetSquares d n u x := by
    have hp : 0 ≤ spatialJetSquares d n u x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_derivative_le_jet d w.2 u x i) 2
    rwa [sq_abs,Real.sq_sqrt hp] at hh
  have h₂ := integral_mono hi' ((integrable_finsetSum _ fun q _ => hE q).const_mul D) (h d n u)
  rw [integral_const_mul D,integral_finsetSum _ (fun q _ => hE q)] at h₂
  exact (integral_mono hi hi' h₁).trans h₂

/-- On a finite slab, the regularized trajectories are uniformly
Cauchy in squared integral norm for each directional derivative. -/
theorem ConstantOutside.mollifiedSequence_directionalCauchy
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (a : J → B) (ha : ∀ j, d (a j) = c.direction j)
    {k : ℕ → E → ℝ} (hk : ∀ n, ContDiff ℝ ∞ (k n)) (hkc : ∀ n, HasCompactSupport (k n))
    (he : ∀ n x, k n (-x) = k n x) (hn : ∀ n, (∫ x, ‖k n x‖ ∂μ) ≤ 1)
    {u : ℕ → ℝ → ι → E →ᵇ ℝ} {u₀ : ι → E →ᵇ ℝ} (hInit : ∀ n, u n 0 = u₀)
    (hu : ∀ n t, HasDerivAt (u n) (c.mollifiedGenerator μ (hk n) (hkc n) hS hc (u n t)) t)
    (hSmooth : ∀ n t i, ContDiff ℝ ∞ (u n t i : E → ℝ))
    {Q : Set E} (hQ : IsCompact Q) (hQ₀ : ∀ n t x, x ∉ Q → ∀ i, u n t i x = 0)
    {T : ℝ}
    (hCauchy : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ∀ t ∈ Icc 0 T,
      (∫ x, c.massDensity (fun y i => u m t i y-u n t i y) x ∂μ) ≤ δ) (w : List B) (i : ι) :
    ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ∀ t ∈ Icc 0 T,
      (∫ x, (iterDirectional d w (fun y => u m t i y-u n t i y) x)^2 ∂μ) ≤ δ := by
  have huc (n : ℕ) (t : ℝ) (j : ι) : HasCompactSupport (u n t j : E → ℝ) :=
    hQ.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun hn => hx (hQ₀ n t x hn j)) hQ.isClosed)
  obtain ⟨D,hD,hDerBound⟩ := hc.integral_sq_spatialDerivative_le (B := B) μ c hS
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hBound (q : List B) : ∃ A : ℝ, 0 ≤ A ∧ ∀ m n t, t ∈ Icc 0 T →
      (∫ x, (iterDirectional d q (fun y => u m t i y-u n t i y) x)^2 ∂μ) ≤ A := by
    obtain ⟨A,hA,hE⟩ := hc.mollifiedEvolution_jetEnergy μ c hS d a ha q.length
    let M := c.spatialJetMass μ d q.length (fun y j => u₀ j y)
    let R := D*Real.exp (A*T)*M
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => integral_nonneg (c.massDensity_nonnegative _)
    have hR : 0 ≤ R := by positivity
    refine ⟨4*R,by positivity,?_⟩
    intro m n t ht
    let V (m : ℕ) (x : E) := iterDirectional d q (u m t i : E → ℝ) x
    have hVi (m : ℕ) : Integrable (fun x => (V m x)^2) μ :=
      ((iterDirectional_smooth d q (hSmooth m t i)).continuous.pow 2).integrable_of_hasCompactSupport (by
        simpa only [pow_two,Pi.mul_apply] using
          (iterDirectional_hasCompactSupport d q (huc m t i)).mul_right (f' := V m))
    have hV (m : ℕ) : (∫ x, (V m x)^2 ∂μ) ≤ R := by
      have h := hDerBound d q.length ⟨q,le_rfl⟩ (fun x j => u m t j x) (hSmooth m t) (huc m t) i
      have huM := hE (hk m) (hkc m) (he m) (hn m) (hu m) (hSmooth m) hQ (hQ₀ m) t ht.1
      rw [hInit m] at huM
      have hExp : Real.exp (A*t) ≤ Real.exp (A*T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA)
      have h' := mul_le_mul_of_nonneg_left
        (huM.trans (mul_le_mul_of_nonneg_right hExp hM)) hD'.le
      exact h.trans (h'.trans_eq (by unfold R; ring))
    have hdiff : HasCompactSupport (fun x => V m x-V n x) :=
      (iterDirectional_hasCompactSupport d q (huc m t i)).sub
        (iterDirectional_hasCompactSupport d q (huc n t i))
    have hdiffc : Continuous (fun x => V m x-V n x) :=
      (iterDirectional_smooth d q (hSmooth m t i)).continuous.sub
        (iterDirectional_smooth d q (hSmooth n t i)).continuous
    have hdi := (hdiffc.pow 2).integrable_of_hasCompactSupport (μ := μ) (by
      simpa only [pow_two,Pi.mul_apply] using hdiff.mul_right (f' := fun x => V m x-V n x))
    simp_rw [iterDirectional_sub d q (hSmooth m t i) (hSmooth n t i)]
    change (∫ x, (V m x-V n x)^2 ∂μ) ≤ _
    have h := integral_mono hdi (((hVi m).add (hVi n)).const_mul 2) (fun x => by
      change (V m x-V n x)^2 ≤ 2*((V m x)^2+(V n x)^2)
      nlinarith only [sq_nonneg (V m x+V n x)])
    change (∫ x, (V m x-V n x)^2 ∂μ) ≤ ∫ x, 2*((V m x)^2+(V n x)^2) ∂μ at h
    rw [integral_const_mul 2,integral_add (hVi m) (hVi n)] at h
    linarith only [h,hV m,hV n]
  have h₀ (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ∀ t ∈ Icc 0 T,
      (∫ x, (u m t i x-u n t i x)^2 ∂μ) ≤ δ := by
    obtain ⟨N,hN⟩ := hCauchy (δ/D) (div_pos hδ hD')
    refine ⟨N,fun m n hm hn t ht => ?_⟩
    let V (x : E) (j : ι) := u m t j x-u n t j x
    have hv (j : ι) : ContDiff ℝ ∞ (fun x => V x j) := (hSmooth m t j).sub (hSmooth n t j)
    have hvc (j : ι) : HasCompactSupport (fun x => V x j) := (huc m t j).sub (huc n t j)
    have h := hDerBound d 0 (⟨[],le_rfl⟩ : BoundedWords B 0) V hv hvc i
    have hE : c.spatialJetMass μ d 0 V = ∫ x, c.massDensity V x ∂μ := by
      let w₀ : BoundedWords B 0 := ⟨[],le_rfl⟩
      have huniv : (Finset.univ : Finset (BoundedWords B 0)) = {w₀} := by
        ext q
        simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
        exact Subtype.ext (List.length_eq_zero_iff.mp (Nat.le_zero.mp q.2))
      simp only [spatialJetMass,huniv,Finset.sum_singleton,w₀,iterDirectional]
    rw [hE] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hN m n hm hn t ht) hD'.le).trans_eq
      (by field_simp))
  exact uniformDirectionalCauchy_of_valueCauchy μ d (fun m t y => u m t i y)
    (fun m t => hSmooth m t i) (fun m t => huc m t i) hBound h₀ w

end
end ExtremalKerr.StationarySymmetricSystem
