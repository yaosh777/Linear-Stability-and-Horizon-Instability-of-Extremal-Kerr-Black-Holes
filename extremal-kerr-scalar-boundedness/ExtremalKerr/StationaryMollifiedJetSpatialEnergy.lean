import ExtremalKerr.StationaryMollifiedJetBounds
import ExtremalKerr.StationaryMollifiedEnergy

/-! Summed spatial power estimates for the regularized derivatives. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction Pointwise

variable {E B ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype J] in
private theorem integrable_matrixPair_of_compact (c : StationarySymmetricSystem E ι J)
    {v q : E → ι → ℝ} (hv : ∀ i, Continuous (fun x => v x i))
    (hq : ∀ i, Continuous (fun x => q x i)) (hvc : ∀ i, HasCompactSupport (fun x => v x i)) :
    Integrable (fun x => matrixPair (c.mass x) (v x) (q x)) μ := by
  unfold matrixPair
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (((hv i).mul (c.mass_smooth i j).continuous).mul (hq j)).integrable_of_hasCompactSupport
      (hvc i).mul_right.mul_right

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_squares_of_compact {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x => (f x)^2) μ :=
  (hf.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two,Pi.mul_apply] using hfc.mul_right (f' := f))

omit [FiniteDimensional ℝ E] [Fintype J] in
private theorem ConstantOutside.integrable_massCommutator_sq
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (w : List B) (i : ι) (u : E → ι → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (fun y => u y j)) (huc : ∀ j, HasCompactSupport (fun y => u y j)) :
    Integrable (fun x => (c.massCommutator d w u x i)^2) μ := by
  obtain ⟨C,_,hC⟩ := hc.massCommutator_le_lowerJet c hS d w i
  have hi := (integrable_spatialJetSquares μ d (w.length-1) u hu huc).const_mul (C^2)
  have hs : ContDiff ℝ ∞ (fun x => (c.mass x *ᵥ u x) i) :=
    ContDiff.sum fun j _ => (c.mass_smooth i j).mul (hu j)
  have hv : Continuous (fun x => (c.mass x *ᵥ (fun j => iterDirectional d w (fun y => u y j) x)) i) :=
    continuous_finsetSum _ fun j _ => (c.mass_smooth i j).continuous.mul
      (iterDirectional_smooth d w (hu j)).continuous
  have he (x : E) : c.massCommutator d w u x i =
      iterDirectional d w (fun y => (c.mass y *ᵥ u y) i) x -
        (c.mass x *ᵥ (fun j => iterDirectional d w (fun y => u y j) x)) i := by
    linarith only [c.iterDirectional_mass_mulVec d w hu x i]
  have hc' : Continuous (fun x => c.massCommutator d w u x i) := by
    simp_rw [he]
    exact (iterDirectional_smooth d w hs).continuous.sub hv
  apply hi.mono' (hc'.pow 2).aestronglyMeasurable
  refine .of_forall fun x => ?_
  have hPos : 0 ≤ spatialJetSquares d (w.length-1) u x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change |(c.massCommutator d w u x i)^2| ≤ C^2*spatialJetSquares d (w.length-1) u x
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs,mul_pow,Real.sq_sqrt hPos] using
    pow_le_pow_left₀ (abs_nonneg _) (hC u x) 2

/-- Sum of the slice mass energies of all spatial derivatives through
the given order. -/
def spatialJetMass (c : StationarySymmetricSystem E ι J) (d : B → E) (n : ℕ)
    (u : E → ι → ℝ) : ℝ :=
  ∑ w : BoundedWords B n, ∫ x, c.massDensity (fun y i => iterDirectional d w.1 (fun z => u z i) y) x ∂μ

/-- The spatially integrated power of the commuted regularized equations
is bounded by their summed mass energy. The constant is independent
of the even kernel of integral norm at most one. -/
theorem ConstantOutside.mollifiedJetSpatialEnergy
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (a : J → B) (ha : ∀ j, d (a j) = c.direction j) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k),
        (∀ x, k (-x) = k x) → (∫ x, ‖k x‖ ∂μ) ≤ 1 →
        ∀ (u : ι → E →ᵇ ℝ), (∀ j, ContDiff ℝ ∞ (u j : E → ℝ)) →
          (∀ j, HasCompactSupport (u j : E → ℝ)) →
          (∑ w : BoundedWords B n, ∫ x, 2*matrixPair (c.mass x)
            (fun i => iterDirectional d w.1 (u i : E → ℝ) x)
            (fun i => iterDirectional d w.1 (fun y => c.mollifiedGenerator μ hk hkc hS hc u i y) x) ∂μ) ≤
            A*c.spatialJetMass μ d n (fun y i => u i y) := by
  obtain ⟨A₀,hA₀,hSpatial⟩ := hc.mollifiedSpatialEnergy μ c hS
  obtain ⟨D,hD,hMass⟩ := hc.spatialJetSquares_le_mass (B := B) c hS
  obtain ⟨D₀,hD₀,hMass₀⟩ := hc.uniform_mass c hS
  choose C hC hCS using fun (w : BoundedWords B n) (i : ι) =>
    hc.mollifiedSpatialCommutator_integral_sq_le μ c hS d a ha w.1 i
  choose P hP hPS using fun (w : BoundedWords B n) (i : ι) =>
    hc.mollifiedMassCommutator_integral_sq_le μ c hS d a ha w.1 i
  let K (w : BoundedWords B n) := ∑ i, (C w i+P w i)
  have hK (w : BoundedWords B n) : 0 ≤ K w := Finset.sum_nonneg fun i _ => add_nonneg (hC w i) (hP w i)
  let M := ∑ w, K w
  have hM : 0 ≤ M := Finset.sum_nonneg fun w _ => hK w
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hD₀' : 0 ≤ D₀ := zero_le_one.trans hD₀
  refine ⟨2*A₀+2*D₀+D*M,by positivity,?_⟩
  intro k hk hkc he hn u hu huc
  let G := c.mollifiedGenerator μ hk hkc hS hc
  let W (x : E) (i : ι) := G u i x
  let V (w : BoundedWords B n) (i : ι) := boundedSpatialJet d w.1 (u i) (hu i) (huc i)
  let ev (w : BoundedWords B n) := ∫ x, c.massDensity (fun y i => V w i y) x ∂μ
  let et (x : E) := spatialJetSquares d n (fun y i => u i y) x
  let R (w : BoundedWords B n) (i : ι) :=
    c.mollifiedSpatialCommutator μ hk hkc hS hc d w.1 u hu huc i
  let F (w : BoundedWords B n) (x : E) (i : ι) := boundedConvolution μ hk.continuous hkc (R w i) x
  let H (w : BoundedWords B n) (x : E) (i : ι) := c.massCommutator d w.1 W x i
  let pow (w : BoundedWords B n) (x : E) :=
    2*matrixPair (c.mass x) (fun i => V w i x) (fun i => iterDirectional d w.1 (fun y => W y i) x)
  let base (w : BoundedWords B n) (x : E) :=
    2*matrixPair (c.mass x) (fun i => V w i x) (fun i => G (V w) i x)
  have hv (w : BoundedWords B n) (i : ι) : HasCompactSupport (V w i : E → ℝ) :=
    iterDirectional_hasCompactSupport d w.1 (huc i)
  have hW (i : ι) : ContDiff ℝ ∞ (fun y => W y i) :=
    c.mollifiedGenerator_smooth μ hk hkc hS hc u i
  have hWc (i : ι) : HasCompactSupport (fun y => W y i) :=
    (hS.add hkc).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun hn =>
        hx (c.mollifiedGenerator_zero_outside μ hk hkc hS hc u x hn i)) (hS.add hkc).isClosed)
  have hRc (w : BoundedWords B n) (i : ι) : HasCompactSupport (R w i : E → ℝ) :=
    (iterDirectional_hasCompactSupport d w.1 (c.mollifiedSpatialOperator_compactSupport μ hk hkc hS hc u i)).sub
      (c.mollifiedSpatialOperator_compactSupport μ hk hkc hS hc _ i)
  have hFi (w : BoundedWords B n) (i : ι) : Integrable (fun x => (F w x i)^2) μ :=
    integrable_squares_of_compact μ (boundedConvolution μ hk.continuous hkc (R w i)).continuous
      (boundedConvolution_hasCompactSupport μ hk.continuous hkc (R w i) (hRc w i))
  have hHi (w : BoundedWords B n) (i : ι) : Integrable (fun x => (H w x i)^2) μ :=
    hc.integrable_massCommutator_sq μ c hS d w.1 i W hW hWc
  have hEn (w : BoundedWords B n) : Integrable (c.massDensity (fun y i => V w i y)) μ :=
    integrable_matrixPair_of_compact μ c (fun i => (V w i).continuous) (fun i => (V w i).continuous) (hv w)
  have hEt : Integrable et μ := integrable_spatialJetSquares μ d n _ hu huc
  have hCoer : (∫ x, et x ∂μ) ≤ D*(∑ w, ev w) := by
    have hs : Integrable (fun x => ∑ w, c.massDensity (fun y i => V w i y) x) μ :=
      integrable_finsetSum _ fun w _ => hEn w
    have h := integral_mono hEt (hs.const_mul D) (hMass d n (fun y i => u i y))
    rwa [integral_const_mul D,integral_finsetSum _ (fun w _ => hEn w)] at h
  have hmono (w : BoundedWords B n) :
      (∫ x, spatialJetSquares d w.1.length (fun y i => u i y) x ∂μ) ≤ ∫ x, et x ∂μ :=
    integral_mono (integrable_spatialJetSquares μ d _ _ hu huc) hEt
      (spatialJetSquares_mono d w.2 (fun y i => u i y))
  have h0 (w : BoundedWords B n) : (∫ x, base w x ∂μ) ≤ 2*A₀*ev w := by
    unfold base ev
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSpatial hk hkc he hn (V w) (hv w)) (by norm_num)
  have hVBound (w : BoundedWords B n) (x : E) : (∑ i, (V w i x)^2) ≤ D₀*c.massDensity (fun y i => V w i y) x := by
    have h' := hMass₀ x (WithLp.toLp 2 (fun i => V w i x) : EuclideanSpace ℝ ι)
    rw [PiLp.norm_sq_eq_of_L2] at h'
    simpa only [Real.norm_eq_abs,sq_abs,WithLp.ofLp_toLp,massDensity] using h'
  have hPair (w : BoundedWords B n) (x : E) :
      pow w x = base w x + ∑ i, 2*V w i x*(F w x i-H w x i) := by
    have h (i : ι) := c.mollifiedGenerator_jetEquation μ hk hkc hS hc d w.1 u hu huc x i
    have hp {r : ι → ℝ} :
        matrixPair (c.mass x) (fun i => V w i x) r =
          ∑ i, V w i x*(c.mass x *ᵥ r) i := by
      simp only [matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
    simp only [pow,base,hp,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change 2*(V w i x * (c.mass x *ᵥ (fun j => iterDirectional d w.1 (fun y => W y j) x)) i) = _
    rw [h i]
    change 2*(V w i x*(_+F w x i-H w x i)) = _
    ring
  have hPer (w : BoundedWords B n) :
      (∫ x, pow w x ∂μ) ≤ (2*A₀+2*D₀)*ev w+K w*(∫ x, et x ∂μ) := by
    let src (x : E) := ∑ i, ((F w x i)^2+(H w x i)^2)
    have hb : Integrable (base w) μ := (integrable_matrixPair_of_compact μ c
      (fun i => (V w i).continuous) (fun i => (G (V w) i).continuous) (hv w)).const_mul 2
    have hp : Integrable (pow w) μ := (integrable_matrixPair_of_compact μ c
      (fun i => (V w i).continuous) (fun i => (iterDirectional_smooth d w.1 (hW i)).continuous) (hv w)).const_mul 2
    have hsrc : Integrable src μ := integrable_finsetSum _ fun i _ => (hFi w i).add (hHi w i)
    have hEnergyInt := (hEn w).const_mul (2*D₀)
    have hPt (x : E) : pow w x ≤ base w x + 2*D₀*c.massDensity (fun y i => V w i y) x + src x := by
      rw [hPair w x]
      have hs : (∑ i, 2*V w i x*(F w x i-H w x i)) ≤
          (∑ i, 2*(V w i x)^2)+src x := by
        unfold src
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by
          nlinarith only [sq_nonneg (V w i x-F w x i),sq_nonneg (V w i x+H w x i)]
      rw [← Finset.mul_sum] at hs
      linarith only [hs,mul_le_mul_of_nonneg_left (hVBound w x) (by norm_num : 0 ≤ (2 : ℝ))]
    have h := integral_mono hp ((hb.add hEnergyInt).add hsrc) hPt
    change (∫ x, pow w x ∂μ) ≤ ∫ x, (base w x + 2*D₀*c.massDensity (fun y i => V w i y) x + src x) ∂μ at h
    have hAdd : (∫ x, base w x + 2*D₀*c.massDensity (fun y i => V w i y) x + src x ∂μ) =
        (∫ x, base w x ∂μ) + (2*D₀)*ev w + ∫ x, src x ∂μ := by
      calc
        _ = (∫ x, base w x + 2*D₀*c.massDensity (fun y i => V w i y) x ∂μ) + ∫ x, src x ∂μ :=
          integral_add (hb.add hEnergyInt) hsrc
        _ = _ := by
          have hr : (∫ x, base w x + 2*D₀*c.massDensity (fun y i => V w i y) x ∂μ) =
                (∫ x, base w x ∂μ) + ∫ x, 2*D₀*c.massDensity (fun y i => V w i y) x ∂μ :=
            integral_add hb hEnergyInt
          rw [hr,integral_const_mul (2*D₀)]
    rw [hAdd] at h
    have hS : (∫ x, src x ∂μ) ≤ K w*(∫ x, et x ∂μ) := by
      have hSrcSum : (∫ x, src x ∂μ) = ∑ i, ∫ x, ((F w x i)^2 + (H w x i)^2) ∂μ :=
        integral_finsetSum Finset.univ fun i _ => (hFi w i).add (hHi w i)
      rw [hSrcSum]
      unfold K
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hSplit : (∫ x, ((F w x i)^2 + (H w x i)^2) ∂μ) =
          (∫ x, (F w x i)^2 ∂μ) + ∫ x, (H w x i)^2 ∂μ :=
        integral_add (hFi w i) (hHi w i)
      rw [hSplit,add_mul]
      exact add_le_add ((hCS w i hk hkc hn u hu huc).trans
        (mul_le_mul_of_nonneg_left (hmono w) (hC w i)))
        ((hPS w i hk hkc hn u hu huc).trans (mul_le_mul_of_nonneg_left (hmono w) (hP w i)))
    linarith only [h,h0 w,hS]
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun w _ => hPer w
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hSum
  change (∑ w, ∫ x, pow w x ∂μ) ≤ (2*A₀+2*D₀+D*M)*(∑ w, ev w)
  refine hSum.trans ?_
  change (2*A₀+2*D₀)*(∑ w, ev w)+M*(∫ x, et x ∂μ) ≤ _
  have hMul := mul_le_mul_of_nonneg_left hCoer hM
  calc
    _ ≤ (2*A₀+2*D₀)*(∑ w, ev w)+M*(D*(∑ w, ev w)) := add_le_add le_rfl hMul
    _ = _ := by ring

end
end ExtremalKerr.StationarySymmetricSystem
