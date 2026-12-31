import ExtremalKerr.BoundedConvolution
import ExtremalKerr.StationarySystemNormalization
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The fixed-kernel regularized evolution, obtained from a bounded
operator on a Banach space of spatial functions. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction Pointwise

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_bound_of_constant_outside {S : Set E} (hS : IsCompact S)
    {f : E → ℝ} (hf : Continuous f) {b : ℝ} (h : ∀ x ∉ S, f x = b) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (hS.image hf.norm).bddAbove
  refine ⟨max ‖b‖ C,fun x => ?_⟩
  by_cases hx : x ∈ S
  · exact (hC ⟨x,hx,rfl⟩).trans (le_max_right ..)
  · rw [h x hx]
    exact le_max_left ..

/-- A continuous coefficient that is constant off a compact set, as a bounded function. -/
def boundedCoefficient {S : Set E} (hS : IsCompact S)
    {f : E → ℝ} (hf : Continuous f) {b : ℝ} (h : ∀ x ∉ S, f x = b) : E →ᵇ ℝ :=
  let hB := exists_bound_of_constant_outside hS hf h
  BoundedContinuousFunction.ofNormedAddCommGroup f hf hB.choose hB.choose_spec

private def componentwise (A : (E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ)) :
    (ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ) :=
  ContinuousLinearMap.pi fun i => A.comp (ContinuousLinearMap.proj i)

/-- Pointwise application of a bounded matrix to bounded continuous component functions. -/
def coefficientProduct (A : ι → ι → E →ᵇ ℝ) :
    (ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, (ContinuousLinearMap.mul ℝ (E →ᵇ ℝ) (A i j)).comp (ContinuousLinearMap.proj j)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bounded_finset_sum_apply {A : Type*} (s : Finset A) (v : A → E →ᵇ ℝ) (x : E) :
    (∑ a ∈ s, v a) x = ∑ a ∈ s, v a x :=
  map_sum (BoundedContinuousFunction.evalCLM ℝ x) v s

omit [DecidableEq ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coefficientProduct_apply (A : ι → ι → E →ᵇ ℝ) (u : ι → E →ᵇ ℝ) (x : E) (i : ι) :
    coefficientProduct A u i x = ∑ j, A i j x*u j x := by
  simp only [coefficientProduct,ContinuousLinearMap.pi_apply,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ContinuousLinearMap.mul_apply',
    bounded_finset_sum_apply,BoundedContinuousFunction.mul_apply]

variable {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)

/-- Multiplication by the inverse time matrix on bounded continuous states. -/
def inverseMassProduct (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) :
    (ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ) :=
  coefficientProduct fun i j => boundedCoefficient hS (c.inverseMass_smooth i j).continuous
    (b := (1 : Matrix ι ι ℝ) i j) (fun x hx => by simp [inverseMass,hc.mass_eq_one x hx])

/-- Apply the spatial system to a spatially regularized state.
All differentiations act on the convolution kernel, so this is bounded
on the space of bounded continuous functions. -/
def mollifiedSpatialOperator (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) :
    (ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ) :=
  (coefficientProduct fun i j => boundedCoefficient hS (c.lower_smooth i j).continuous
    (b := 0) (fun x hx => by rw [hc.lower_eq_zero x hx]; rfl)).comp
      (componentwise (boundedConvolution μ hk.continuous hkc)) -
    ∑ a, (coefficientProduct fun i j => boundedCoefficient hS (c.flux_smooth a i j).continuous
      (b := 0) (fun x hx => by rw [hc.flux_eq_zero a x hx]; rfl)).comp
        (componentwise (boundedConvolution μ (directional_continuous hk (c.direction a))
          (hkc.fderiv_apply ℝ (c.direction a))))

theorem mollifiedSpatialOperator_apply (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (u : ι → E →ᵇ ℝ) (x : E) (i : ι) :
    let v (x : E) (j : ι) := boundedConvolution μ hk.continuous hkc (u j) x
    c.mollifiedSpatialOperator μ hk hkc hS hc u i x =
      (∑ j, c.lower x i j*v x j) -
        ∑ a, ∑ j, c.flux a x i j*directional (c.direction a) (fun y => v y j) x := by
  simp only [mollifiedSpatialOperator,_root_.sub_apply,_root_.sum_apply,
    Pi.sub_apply,BoundedContinuousFunction.sub_apply,Finset.sum_apply,bounded_finset_sum_apply,
    ContinuousLinearMap.comp_apply,coefficientProduct_apply,componentwise,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  have hd (a : J) (j : ι) :
      boundedConvolution μ (directional_continuous hk (c.direction a))
        (hkc.fderiv_apply ℝ (c.direction a)) (u j) x =
        directional (c.direction a) (fun y => boundedConvolution μ hk.continuous hkc (u j) y) x := by
    change (∫ y, u j y * fderiv ℝ k (x-y) (c.direction a) ∂μ) = _
    exact (fderiv_boundedConvolution μ (hk.of_le (by simp)) hkc (u j) (c.direction a) x).symm
  simp_rw [hd]
  rfl

/-- The spatial output vanishes where the spatial coefficients vanish. -/
theorem mollifiedSpatialOperator_zero_outside (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (u : ι → E →ᵇ ℝ) (x : E) (hx : x ∉ S) (i : ι) :
    c.mollifiedSpatialOperator μ hk hkc hS hc u i x = 0 := by
  rw [mollifiedSpatialOperator_apply]
  simp [hc.lower_eq_zero x hx,hc.flux_eq_zero _ x hx]

/-- The bounded generator obtained by smoothing on both sides of the
spatial differential operator and then inverting the time matrix. -/
def mollifiedGenerator (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) :
    (ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ) :=
  (c.inverseMassProduct hS hc).comp
    ((componentwise (boundedConvolution μ hk.continuous hkc)).comp
      (c.mollifiedSpatialOperator μ hk hkc hS hc))

theorem mollifiedGenerator_apply (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (u : ι → E →ᵇ ℝ) (x : E) :
    (fun i => c.mollifiedGenerator μ hk hkc hS hc u i x) =
      c.inverseMass x *ᵥ (fun i =>
        boundedConvolution μ hk.continuous hkc (c.mollifiedSpatialOperator μ hk hkc hS hc u i) x) := by
  funext i
  simp only [mollifiedGenerator,inverseMassProduct,ContinuousLinearMap.comp_apply,
    coefficientProduct_apply,componentwise,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply,Matrix.mulVec,dotProduct]
  rfl

theorem mass_mul_mollifiedGenerator (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (u : ι → E →ᵇ ℝ) (x : E) :
    c.mass x *ᵥ (fun i => c.mollifiedGenerator μ hk hkc hS hc u i x) =
      fun i => boundedConvolution μ hk.continuous hkc
        (c.mollifiedSpatialOperator μ hk hkc hS hc u i) x := by
  rw [c.mollifiedGenerator_apply μ hk hkc hS hc,Matrix.mulVec_mulVec,
    c.mass_mul_inverseMass,Matrix.one_mulVec]

/-- Every fixed kernel yields a regularized solution for all real times
with the prescribed initial data in the Banach space of bounded
continuous states. -/
theorem exists_mollifiedEvolution (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (u₀ : ι → E →ᵇ ℝ) :
    ∃ u : ℝ → ι → E →ᵇ ℝ, u 0 = u₀ ∧
      ∀ t, HasDerivAt u (c.mollifiedGenerator μ hk hkc hS hc (u t)) t := by
  let : NormedRing ((ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ)) :=
    ContinuousLinearMap.toNormedRing
  let : IsTopologicalRing ((ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ)) :=
    NonUnitalSeminormedRing.toIsTopologicalRing
  let A := c.mollifiedGenerator μ hk hkc hS hc
  let u (t : ℝ) := NormedSpace.exp (t • A) u₀
  refine ⟨u,by simp [u],?_⟩
  intro t
  simpa only [u,A,mul_apply_eq_comp,map_zero,add_zero] using
    (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t u₀)

/-- The regularized generator is zero outside the sum of the spatial
coefficient support and the kernel support. -/
theorem mollifiedGenerator_zero_outside (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (u : ι → E →ᵇ ℝ) (x : E) (hx : x ∉ S + tsupport k) (i : ι) :
    c.mollifiedGenerator μ hk hkc hS hc u i x = 0 := by
  rw [show c.mollifiedGenerator μ hk hkc hS hc u i x =
    (c.inverseMass x *ᵥ (fun j =>
      boundedConvolution μ hk.continuous hkc (c.mollifiedSpatialOperator μ hk hkc hS hc u j) x)) i
    from congrFun (c.mollifiedGenerator_apply μ hk hkc hS hc u x) i]
  have hz (j : ι) :
      boundedConvolution μ hk.continuous hkc (c.mollifiedSpatialOperator μ hk hkc hS hc u j) x = 0 := by
    rw [boundedConvolution_apply]
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    change c.mollifiedSpatialOperator μ hk hkc hS hc u j y*k (x-y) = 0
    by_cases hy : y ∈ S
    · have hk₀ : k (x-y) = 0 := image_eq_zero_of_notMem_tsupport fun hxy =>
        hx ⟨y,hy,x-y,hxy,by change y + (x-y) = x; rw [add_comm,sub_add_cancel]⟩
      rw [hk₀,mul_zero]
    · rw [c.mollifiedSpatialOperator_zero_outside μ hk hkc hS hc u y hy j,zero_mul]
  simp only [Matrix.mulVec,dotProduct,hz,mul_zero,Finset.sum_const_zero]

/-- Smooth, compactly supported data give spatially smooth approximations
with one common spatial support on all time slices. -/
theorem mollifiedEvolution_smooth_support (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    {u : ℝ → ι → E →ᵇ ℝ} (hu : ∀ t, HasDerivAt u (c.mollifiedGenerator μ hk hkc hS hc (u t)) t)
    {K : Set E} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u 0 i x = 0)
    (h0 : ∀ i, ContDiff ℝ ∞ (fun x => u 0 i x)) :
    ∃ Q : Set E, IsCompact Q ∧
      (∀ t i, ContDiff ℝ ∞ (fun x => u t i x)) ∧
      ∀ t x, x ∉ Q → ∀ i, u t i x = 0 := by
  let P := c.mollifiedSpatialOperator μ hk hkc hS hc
  let B := (c.inverseMassProduct hS hc).comp
    (componentwise (boundedConvolution μ hk.continuous hkc))
  have hcont : Continuous u := (show Differentiable ℝ u from fun t => (hu t).differentiableAt).continuous
  have hI t : IntervalIntegrable (fun s => P (u s)) volume 0 t :=
    (P.continuous.comp hcont).intervalIntegrable 0 t
  have hrepr (t : ℝ) : u t = B (∫ s in 0..t, P (u s))+u 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu s)
      ((B.continuous.comp (P.continuous.comp hcont)).intervalIntegrable 0 t)
    change (∫ s in 0..t, B (P (u s))) = u t-u 0 at hi
    rw [B.intervalIntegral_comp_comm (hI t)] at hi
    exact sub_eq_iff_eq_add.mp hi.symm
  refine ⟨K ∪ (S + tsupport k),hK.union (hS.add hkc),?_,?_⟩
  · intro t i
    rw [hrepr]
    let v := ∫ s in 0..t, P (u s)
    change ContDiff ℝ ∞ (fun x => B v i x+u 0 i x)
    have hB (x : E) : B v i x =
        ∑ j, c.inverseMass x i j * boundedConvolution μ hk.continuous hkc (v j) x := by
      simp only [B,ContinuousLinearMap.comp_apply,inverseMassProduct,coefficientProduct_apply,
        componentwise,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply]
      rfl
    simp_rw [hB]
    exact (ContDiff.sum fun j _ => (c.inverseMass_smooth i j).mul
      (boundedConvolution_smooth μ hk hkc (v j))).add (h0 i)
  · intro t x hx i
    have hOut : x ∉ S + tsupport k := fun h => hx (Or.inr h)
    have hInit : u 0 i x = 0 := hK₀ x (fun h => hx (Or.inl h)) i
    let ev := (BoundedContinuousFunction.evalCLM ℝ x).comp
      (ContinuousLinearMap.proj i : (ι → E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ))
    have h (s : ℝ) : HasDerivAt (fun t => u t i x) 0 s := by
      have he := ev.hasFDerivAt.comp_hasDerivAt s (hu s)
      change HasDerivAt (fun t => u t i x) (c.mollifiedGenerator μ hk hkc hS hc (u s) i x) s at he
      rwa [c.mollifiedGenerator_zero_outside μ hk hkc hS hc (u s) x hOut i] at he
    exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0).trans hInit

end
end ExtremalKerr.StationarySymmetricSystem
