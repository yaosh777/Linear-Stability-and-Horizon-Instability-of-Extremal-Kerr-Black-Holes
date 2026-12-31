import ExtremalKerr.StationaryMollifiedJetEquation
import ExtremalKerr.BoundedConvolutionEnergy

/-! Uniform bounds for the sources from the regularized spatial operator. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction

variable {E B ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]
  {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_square_of_compact {f : E → ℝ} (h : Continuous f)
    (hc : HasCompactSupport f) : Integrable (fun x => (f x)^2) μ :=
  (h.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two,Pi.mul_apply] using hc.mul_right (f' := f))

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem integrable_spatialJetSquares (d : B → E) (n : ℕ) (u : E → ι → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (fun y => u y i)) (huc : ∀ i, HasCompactSupport (fun y => u y i)) :
    Integrable (spatialJetSquares d n u) μ :=
  integrable_finsetSum _ fun (w : BoundedWords B n) _ => integrable_finsetSum _ fun i _ =>
    integrable_square_of_compact μ (iterDirectional_smooth d w.1 (hu i)).continuous
      (iterDirectional_hasCompactSupport d w.1 (huc i))

omit [DecidableEq ι] in
/-- Convolution by a kernel with integral norm at most one does not
increase the integrated sum of squares of the spatial derivatives. -/
theorem integral_spatialJetSquares_boundedConvolution_le
    (hn : (∫ x, ‖k x‖ ∂μ) ≤ 1) (d : B → E) (n : ℕ)
    (u : ι → E →ᵇ ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i : E → ℝ))
    (huc : ∀ i, HasCompactSupport (u i : E → ℝ)) :
    (∫ x, spatialJetSquares d n (fun y i => boundedConvolution μ hk.continuous hkc (u i) y) x ∂μ) ≤
      ∫ x, spatialJetSquares d n (fun y i => u i y) x ∂μ := by
  let v (i : ι) := boundedConvolution μ hk.continuous hkc (u i)
  have hv (i : ι) := boundedConvolution_smooth μ hk hkc (u i)
  have hvc (i : ι) := boundedConvolution_hasCompactSupport μ hk.continuous hkc (u i) (huc i)
  have hI {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (w : BoundedWords B n) :
      Integrable (fun y => (iterDirectional d w.1 f y)^2) μ :=
    integrable_square_of_compact μ (iterDirectional_smooth d w.1 hf).continuous
      (iterDirectional_hasCompactSupport d w.1 hfc)
  have hS {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
      (hfc : ∀ i, HasCompactSupport (f i)) :
      (∫ x, spatialJetSquares d n (fun y i => f i y) x ∂μ) =
        ∑ w : BoundedWords B n, ∑ i, ∫ x, (iterDirectional d w.1 (f i) x)^2 ∂μ := by
    unfold spatialJetSquares
    rw [integral_finsetSum _ (fun w _ => integrable_finsetSum _ fun i _ => hI (hf i) (hfc i) w)]
    exact Finset.sum_congr rfl fun w _ => integral_finsetSum _ fun i _ => hI (hf i) (hfc i) w
  rw [hS hv hvc,hS hu huc]
  refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => ?_
  let u₁ := boundedSpatialJet d w.1 (u i) (hu i) (huc i)
  have hu₁ : HasCompactSupport (u₁ : E → ℝ) := iterDirectional_hasCompactSupport d w.1 (huc i)
  have hSq : (∫ x, ‖k x‖ ∂μ)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hn 2
  have hb := (boundedConvolution_integral_sq_le μ hk.continuous hkc u₁ hu₁).trans
    (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hSq)
  simp_rw [iterDirectional_boundedConvolution_input μ hk hkc d w.1 (u i) (hu i) (huc i)]
  exact hb

/-- The spatial commutator in the twice-smoothed equation is controlled
in squared integral norm by derivatives of the input through the same
order. The constant is uniform in the smoothing kernel. -/
theorem ConstantOutside.mollifiedSpatialCommutator_integral_sq_le
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (a : J → B) (ha : ∀ j, d (a j) = c.direction j) (w : List B) (i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k), (∫ x, ‖k x‖ ∂μ) ≤ 1 →
        ∀ (u : ι → E →ᵇ ℝ) (hu : ∀ j, ContDiff ℝ ∞ (u j : E → ℝ))
          (huc : ∀ j, HasCompactSupport (u j : E → ℝ)),
          (∫ x, (boundedConvolution μ hk.continuous hkc
            (c.mollifiedSpatialCommutator μ hk hkc hS hc d w u hu huc i) x)^2 ∂μ) ≤
            C * ∫ x, spatialJetSquares d w.length (fun y j => u j y) x ∂μ := by
  obtain ⟨C,hC,h⟩ := (hc.unitMassSystem c).normalizedSpatialCommutator_bound _ hS d a ha w i
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro k hk hkc hN u hu huc
  let z := c.mollifiedSpatialCommutator μ hk hkc hS hc d w u hu huc i
  have hz : HasCompactSupport (z : E → ℝ) :=
    (iterDirectional_hasCompactSupport d w (c.mollifiedSpatialOperator_compactSupport μ hk hkc hS hc u i)).sub
      (c.mollifiedSpatialOperator_compactSupport μ hk hkc hS hc _ i)
  let v (y : E) (j : ι) := boundedConvolution μ hk.continuous hkc (u j) y
  have hv (j : ι) : ContDiff ℝ ∞ (fun y => v y j) := boundedConvolution_smooth μ hk hkc (u j)
  have hvc (j : ι) : HasCompactSupport (fun y => v y j) :=
    boundedConvolution_hasCompactSupport μ hk.continuous hkc (u j) (huc j)
  have hPos (x : E) : 0 ≤ spatialJetSquares d w.length v x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ (x : E) : (z x)^2 ≤ C^2*spatialJetSquares d w.length v x := by
    have hb : |z x| ≤ C*√(spatialJetSquares d w.length v x) := by
      unfold z
      rw [c.mollifiedSpatialCommutator_eq μ hk hkc hS hc d w u hu huc i x]
      exact h v hv x
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt (hPos x)] at hSq
  have h1 : (∫ x, (z x)^2 ∂μ) ≤ C^2*(∫ x, spatialJetSquares d w.length v x ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_square_of_compact μ z.continuous hz)
      ((integrable_spatialJetSquares μ d _ v hv hvc).const_mul _) hZ
  have h2 : (∫ x, spatialJetSquares d w.length v x ∂μ) ≤
      ∫ x, spatialJetSquares d w.length (fun y j => u j y) x ∂μ :=
    integral_spatialJetSquares_boundedConvolution_le μ hk hkc hN d w.length u hu huc
  have hNormSq : (∫ x, ‖k x‖ ∂μ)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hN 2
  calc
    _ ≤ (∫ x, ‖k x‖ ∂μ)^2 * ∫ x, (z x)^2 ∂μ := boundedConvolution_integral_sq_le μ hk.continuous hkc z hz
    _ ≤ ∫ x, (z x)^2 ∂μ := mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hNormSq
    _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

private theorem abs_list_sum_le_of_le {A : Type*} (l : List A) {f g : A → ℝ}
    (h : ∀ a ∈ l, |f a| ≤ g a) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
        (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype J] in
/-- The commutator with the time matrix costs one fewer spatial
derivative of the time derivative than the order of the commuted equation. -/
theorem ConstantOutside.massCommutator_le_lowerJet (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (w : List B) (i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ι → ℝ) (x : E),
      |c.massCommutator d w u x i| ≤ C*√(spatialJetSquares d (w.length-1) u x) := by
  have hC (j : ι) (v : List B) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iterDirectional d v (fun y => c.mass y i j) x| ≤ C := by
    have h := iterDirectional_constantOutside d v (f := fun y => c.mass y i j) hS.isClosed
      ⟨(1 : Matrix ι ι ℝ) i j,fun x hx => by rw [hc.mass_eq_one x hx]⟩
    let f := boundedCoefficient hS (iterDirectional_smooth d v (c.mass_smooth i j)).continuous h.choose_spec
    exact ⟨‖f‖,norm_nonneg _,fun x => f.norm_coe_le_norm x⟩
  choose D hD hb using hC
  let C (j : ι) := ((leibnizSplits w).map fun p => D j p.1).sum
  have hPos (j : ι) : 0 ≤ C j := List.sum_nonneg fun a ha => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact hD j p.1
  refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => hPos j,fun u x => ?_⟩
  unfold massCommutator
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  unfold C
  rw [← List.sum_map_mul_right]
  apply abs_list_sum_le_of_le
  intro p hp
  obtain ⟨h₁,h₂⟩ := leibnizSplits_length (w := w) (v := p.1) (s := p.2) (by simpa using hp)
  have hsmall : p.2.length ≤ w.length-1 := by omega
  rw [abs_mul]
  exact mul_le_mul (hb j p.1 x) (abs_derivative_le_jet d hsmall u x j) (abs_nonneg _) (hD j p.1)

private theorem abs_finset_sum_le_mul {A : Type*} (s : Finset A) {f C : A → ℝ} {r : ℝ}
    (h : ∀ a ∈ s, |f a| ≤ C a*r) : |∑ a ∈ s, f a| ≤ (∑ a ∈ s, C a)*r := by
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem spatialJetSquares_le_of_components (d : B → E) {m n : ℕ}
    {u v : E → ι → ℝ} (x : E) (C : BoundedWords B m → ι → ℝ)
    (h : ∀ w i, |iterDirectional d w.1 (fun y => u y i) x| ≤ C w i*√(spatialJetSquares d n v x)) :
    spatialJetSquares d m u x ≤ (∑ w, ∑ i, (C w i)^2)*spatialJetSquares d n v x := by
  have hPos : 0 ≤ spatialJetSquares d n v x := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold spatialJetSquares at ⊢
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => ?_
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h w i) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hPos] at hi
  exact hi

omit [Fintype J] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Multiplication by the time matrix controls the same number of
spatial derivatives, with constants determined by the coefficients. -/
theorem ConstantOutside.mass_mulVec_jetSquares_le (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (d : B → E) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ι → ℝ), (∀ i, ContDiff ℝ ∞ (fun y => u y i)) → ∀ x,
      spatialJetSquares d n (fun y => c.mass y *ᵥ u y) x ≤ C * spatialJetSquares d n u x := by
  choose C hC hB using fun (w : BoundedWords B n) (i : ι) =>
    hc.massCommutator_le_lowerJet c hS d w.1 i
  let b (i j : ι) : E →ᵇ ℝ := boundedCoefficient hS (c.mass_smooth i j).continuous
    (b := (1 : Matrix ι ι ℝ) i j) (fun x hx => by rw [hc.mass_eq_one x hx])
  let M (w : BoundedWords B n) (i : ι) := (∑ j, ‖b i j‖)+C w i
  refine ⟨∑ w, ∑ i, (M w i)^2,Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  intro u hu x
  apply spatialJetSquares_le_of_components d x M
  intro w i
  let r := √(spatialJetSquares d n u x)
  have hAbs (j : ι) : |c.mass x i j * iterDirectional d w.1 (fun y => u y j) x| ≤ ‖b i j‖*r := by
    rw [abs_mul]
    exact mul_le_mul (b i j |>.norm_coe_le_norm x) (abs_derivative_le_jet d w.2 u x j)
      (abs_nonneg _) (norm_nonneg _)
  have hLow : w.1.length-1 ≤ n := (Nat.sub_le ..).trans w.2
  have hComm : |c.massCommutator d w.1 u x i| ≤ C w i*r :=
    (hB w i u x).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (spatialJetSquares_mono d hLow u x)) (hC w i))
  rw [c.iterDirectional_mass_mulVec d w.1 hu x i]
  apply (abs_add_le _ _).trans
  unfold M
  rw [add_mul]
  exact add_le_add (abs_finset_sum_le_mul Finset.univ fun j _ => hAbs j) hComm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The spatial operator controls derivatives of its output through
order `n` using derivatives of its input through order `n+1`. -/
theorem ConstantOutside.normalizedSpatialAction_jetSquares_le
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (a : J → B) (ha : ∀ j, d (a j) = c.direction j) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ι → ℝ), (∀ i, ContDiff ℝ ∞ (fun y => u y i)) → ∀ x,
      spatialJetSquares d n (c.normalizedSpatialAction u) x ≤ C*spatialJetSquares d (n+1) u x := by
  choose C hC hB using fun (w : BoundedWords B n) (i : ι) =>
    hc.normalizedSpatialCommutator_bound c hS d a ha w.1 i
  let b (i j : ι) : E →ᵇ ℝ := boundedCoefficient hS (c.normalizedLower_smooth i j).continuous
    (b := 0) (fun x hx => by simp [normalizedLower,hc.lower_eq_zero x hx,hc.flux_eq_zero _ x hx])
  let f (a : J) (i j : ι) : E →ᵇ ℝ := boundedCoefficient hS (c.normalizedFlux_smooth a i j).continuous
    (b := 0) (fun x hx => by simp [normalizedFlux,hc.flux_eq_zero a x hx])
  let D (i : ι) := (∑ j, ‖b i j‖)+(∑ a, ∑ j, ‖f a i j‖)
  let M (w : BoundedWords B n) (i : ι) := D i+C w i
  refine ⟨∑ w, ∑ i, (M w i)^2,Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  intro u hu x
  apply spatialJetSquares_le_of_components d x M
  intro w i
  let r := √(spatialJetSquares d (n+1) u x)
  let U (y : E) (j : ι) := iterDirectional d w.1 (fun z => u z j) y
  have hU (j : ι) : |U x j| ≤ r :=
    abs_derivative_le_jet d (w.2.trans (Nat.le_succ _)) u x j
  have hDir (j : J) (i : ι) : |directional (c.direction j) (fun y => U y i) x| ≤ r := by
    rw [← ha j]
    exact abs_derivative_le_jet d (w := a j::w.1) (by simpa using Nat.succ_le_succ w.2) u x i
  have hPrincipal : |c.normalizedSpatialAction U x i| ≤ D i*r := by
    unfold normalizedSpatialAction D
    rw [add_mul]
    apply (abs_sub _ _).trans
    refine add_le_add (abs_finset_sum_le_mul Finset.univ fun j _ => ?_)
      (abs_finset_sum_le_mul Finset.univ fun a _ => abs_finset_sum_le_mul Finset.univ fun j _ => ?_)
    · rw [abs_mul]
      exact mul_le_mul (b i j |>.norm_coe_le_norm x) (hU j) (abs_nonneg _) (norm_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul (f a i j |>.norm_coe_le_norm x) (hDir a j) (abs_nonneg _) (norm_nonneg _)
  have hComm : |iterDirectional d w.1 (fun y => c.normalizedSpatialAction u y i) x -
      c.normalizedSpatialAction U x i| ≤ C w i*r :=
    (hB w i u hu x).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (spatialJetSquares_mono d (w.2.trans (Nat.le_succ _)) u x)) (hC w i))
  calc
    _ = |c.normalizedSpatialAction U x i +
        (iterDirectional d w.1 (fun y => c.normalizedSpatialAction u y i) x -
          c.normalizedSpatialAction U x i)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by unfold M; rw [add_mul]; exact add_le_add hPrincipal hComm)

/-- Uniformly in the kernel, the time derivative through order `n`
is controlled in squared integral norm by the input through order `n+1`. -/
theorem ConstantOutside.mollifiedGenerator_jetIntegral_le
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (a : J → B) (ha : ∀ j, d (a j) = c.direction j) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k), (∫ x, ‖k x‖ ∂μ) ≤ 1 →
        ∀ (u : ι → E →ᵇ ℝ), (∀ j, ContDiff ℝ ∞ (u j : E → ℝ)) →
          (∀ j, HasCompactSupport (u j : E → ℝ)) →
          (∫ x, spatialJetSquares d n (fun y j => c.mollifiedGenerator μ hk hkc hS hc u j y) x ∂μ) ≤
            C * ∫ x, spatialJetSquares d (n+1) (fun y j => u j y) x ∂μ := by
  obtain ⟨C,hC,hP⟩ := (hc.unitMassSystem c).normalizedSpatialAction_jetSquares_le _ hS d a ha n
  obtain ⟨D,hD,hM⟩ := (hc.normalizedSymmetricSystem c).mass_mulVec_jetSquares_le _ hS d n
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro k hk hkc hN u hu huc
  let J₀ := boundedConvolution μ hk.continuous hkc
  let P := c.mollifiedSpatialOperator μ hk hkc hS hc u
  let G := c.mollifiedGenerator μ hk hkc hS hc u
  let V (y : E) (i : ι) := (J₀ (u i)) y
  let W (y : E) (i : ι) := (J₀ (P i)) y
  have hPs (i : ι) := c.mollifiedSpatialOperator_smooth μ hk hkc hS hc u i
  have hPc (i : ι) := c.mollifiedSpatialOperator_compactSupport μ hk hkc hS hc u i
  have hGs (i : ι) := c.mollifiedGenerator_smooth μ hk hkc hS hc u i
  have hGc (i : ι) : HasCompactSupport (G i : E → ℝ) :=
    (hS.add hkc).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun hn =>
        hx (c.mollifiedGenerator_zero_outside μ hk hkc hS hc u x hn i)) (hS.add hkc).isClosed)
  have hPointP : (fun y i => P i y) = c.unitMassSystem.normalizedSpatialAction V := by
    funext y i
    exact (c.mollifiedSpatialOperator_apply μ hk hkc hS hc u y i).trans
      (c.unitMassSystem_normalizedSpatialAction V y i).symm
  have hPointG : (fun y i => G i y) = fun y => c.normalizedSymmetricSystem.mass y *ᵥ W y :=
    funext (c.mollifiedGenerator_apply μ hk hkc hS hc u)
  have hIntG := integrable_spatialJetSquares μ d n (fun y i => G i y) hGs hGc
  have hIntP := integrable_spatialJetSquares μ d n (fun y i => P i y) hPs hPc
  have hVs (i : ι) := boundedConvolution_smooth μ hk hkc (u i)
  have hVc (i : ι) := boundedConvolution_hasCompactSupport μ hk.continuous hkc (u i) (huc i)
  have hWs (i : ι) := boundedConvolution_smooth μ hk hkc (P i)
  have hWc (i : ι) := boundedConvolution_hasCompactSupport μ hk.continuous hkc (P i) (hPc i)
  have hIntV := integrable_spatialJetSquares μ d (n+1) V hVs hVc
  have hIntW := integrable_spatialJetSquares μ d n W hWs hWc
  have hG : (∫ y, spatialJetSquares d n (fun z i => G i z) y ∂μ) ≤
      D*(∫ y, spatialJetSquares d n W y ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono hIntG (hIntW.const_mul D) (fun y => by rw [hPointG]; exact hM W hWs y)
  have hP' : (∫ y, spatialJetSquares d n (fun z i => P i z) y ∂μ) ≤
      C*(∫ y, spatialJetSquares d (n+1) V y ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono hIntP (hIntV.const_mul C) (fun y => by rw [hPointP]; exact hP V hVs y)
  have hJ_P := integral_spatialJetSquares_boundedConvolution_le μ hk hkc hN d n P hPs hPc
  have hJ_u := integral_spatialJetSquares_boundedConvolution_le μ hk hkc hN d (n+1) u hu huc
  rw [mul_assoc]
  exact hG.trans (mul_le_mul_of_nonneg_left
    (hJ_P.trans (hP'.trans (mul_le_mul_of_nonneg_left hJ_u hC))) hD)

/-- The time-matrix commutator has a squared integral bound uniform
in the kernel, in terms of the input jet through the order of commutation. -/
theorem ConstantOutside.mollifiedMassCommutator_integral_sq_le
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (a : J → B) (ha : ∀ j, d (a j) = c.direction j) (w : List B) (i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k), (∫ x, ‖k x‖ ∂μ) ≤ 1 →
        ∀ (u : ι → E →ᵇ ℝ), (∀ j, ContDiff ℝ ∞ (u j : E → ℝ)) →
          (∀ j, HasCompactSupport (u j : E → ℝ)) →
          (∫ x, (c.massCommutator d w (fun y j => c.mollifiedGenerator μ hk hkc hS hc u j y) x i)^2 ∂μ) ≤
            C * ∫ x, spatialJetSquares d w.length (fun y j => u j y) x ∂μ := by
  by_cases hNil : w = []
  · subst w
    refine ⟨0,le_rfl,fun _ _ _ _ _ _ => ?_⟩
    simp [massCommutator,leibnizSplits]
  have hlen : 0 < w.length := by
    cases w with
    | nil => exact (hNil rfl).elim
    | cons _ _ => simp
  have hEq : w.length-1+1 = w.length := by omega
  obtain ⟨C,hC,hmass⟩ := hc.massCommutator_le_lowerJet c hS d w i
  obtain ⟨D,hD,hgen⟩ := hc.mollifiedGenerator_jetIntegral_le μ c hS d a ha (w.length-1)
  refine ⟨C^2*D,mul_nonneg (sq_nonneg _) hD,?_⟩
  intro k hk hkc hN u hu huc
  let W (y : E) (j : ι) := c.mollifiedGenerator μ hk hkc hS hc u j y
  have hWs (j : ι) : ContDiff ℝ ∞ (fun y => W y j) :=
    c.mollifiedGenerator_smooth μ hk hkc hS hc u j
  have hWc (j : ι) : HasCompactSupport (fun y => W y j) :=
    (hS.add hkc).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun hn =>
        hx (c.mollifiedGenerator_zero_outside μ hk hkc hS hc u x hn j)) (hS.add hkc).isClosed)
  have hInt := (integrable_spatialJetSquares μ d (w.length-1) W hWs hWc).const_mul (C^2)
  have hmassCont : Continuous (fun x => c.massCommutator d w W x i) := by
    have h1 : ContDiff ℝ ∞ (fun x => (c.mass x *ᵥ W x) i) :=
      ContDiff.sum fun j _ => (c.mass_smooth i j).mul (hWs j)
    have h2 : Continuous (fun x => (c.mass x *ᵥ (fun j => iterDirectional d w (fun y => W y j) x)) i) :=
      continuous_finsetSum _ fun j _ => (c.mass_smooth i j).continuous.mul
        (iterDirectional_smooth d w (hWs j)).continuous
    have h (x : E) : c.massCommutator d w W x i =
        iterDirectional d w (fun y => (c.mass y *ᵥ W y) i) x -
          (c.mass x *ᵥ (fun j => iterDirectional d w (fun y => W y j) x)) i :=
      by linarith only [c.iterDirectional_mass_mulVec d w hWs x i]
    simp_rw [h]
    exact (iterDirectional_smooth d w h1).continuous.sub h2
  have hPoint (x : E) : (c.massCommutator d w W x i)^2 ≤ C^2*spatialJetSquares d (w.length-1) W x := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hmass W x) 2
    have hPos : 0 ≤ spatialJetSquares d (w.length-1) W x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rwa [sq_abs,mul_pow,Real.sq_sqrt hPos] at hh
  have hp : Integrable (fun x => (c.massCommutator d w W x i)^2) μ :=
    hInt.mono' (hmassCont.pow 2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hPoint x)
  have hB := integral_mono hp hInt hPoint
  rw [integral_const_mul] at hB
  have hg := hgen hk hkc hN u hu huc
  rw [hEq] at hg
  rw [mul_assoc]
  exact hB.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg _))

end
end ExtremalKerr.StationarySymmetricSystem
