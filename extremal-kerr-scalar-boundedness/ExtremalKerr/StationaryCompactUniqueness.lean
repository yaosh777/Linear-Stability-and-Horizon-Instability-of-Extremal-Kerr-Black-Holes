import ExtremalKerr.StationarySpacetimeDifferential
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Energy uniqueness of classical stationary evolutions supported in a fixed compact region. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction Topology InnerProductSpace

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι] [Fintype J] (μ : Measure E) [IsAddHaarMeasure μ]

private def restrictedMassPair (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) {Q : Set E} (hQ : IsCompact Q)
    (f g : ι → E →ᵇ ℝ) : ℝ :=
  let L := lp2Cutoff μ hQ.measurableSet hQ.measure_lt_top.ne
  ∑ i, ⟪L (f i),L (c.massBCF hS hc g i)⟫_ℝ

omit [FiniteDimensional ℝ E] [Fintype J] in
private theorem restrictedMassPair_integral (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) {Q : Set E} (hQ : IsCompact Q)
    (f g : ι → E →ᵇ ℝ) :
    restrictedMassPair μ c hS hc hQ f g =
      ∫ x in Q, matrixPair (c.mass x) (fun i => f i x) (fun i => g i x) ∂μ := by
  let L := lp2Cutoff μ hQ.measurableSet hQ.measure_lt_top.ne
  let M := c.massBCF hS hc g
  have hOne (i : ι) : ⟪L (f i),L (M i)⟫_ℝ = ∫ x in Q, f i x*M i x ∂μ := by
    rw [L2.inner_def,← integral_indicator hQ.measurableSet]
    apply integral_congr_ae
    filter_upwards [lp2Cutoff_coeFn μ hQ.measurableSet hQ.measure_lt_top.ne (f i),
      lp2Cutoff_coeFn μ hQ.measurableSet hQ.measure_lt_top.ne (M i)] with x h₁ h₂
    change ⟪(L (f i)) x,(L (M i)) x⟫_ℝ = Q.indicator (fun y => f i y*M i y) x
    rw [h₁,h₂,Real.inner_apply]
    by_cases hx : x ∈ Q <;> simp [hx]
  have hInt (i : ι) : IntegrableOn (fun x => f i x * M i x) Q μ :=
    ((f i).continuous.mul (M i).continuous).continuousOn.integrableOn_compact hQ
  change (∑ i, ⟪L (f i),L (M i)⟫_ℝ) = _
  simp_rw [hOne]
  rw [← integral_finsetSum _ (fun i _ => hInt i)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [M,massBCF_apply,matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

omit [FiniteDimensional ℝ E] [Fintype J] in
private theorem restrictedMassPair_symm (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) {Q : Set E} (hQ : IsCompact Q)
    (f g : ι → E →ᵇ ℝ) :
    restrictedMassPair μ c hS hc hQ f g = restrictedMassPair μ c hS hc hQ g f := by
  simp only [restrictedMassPair_integral]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact matrixPair_symm (c.mass_symm x) _ _

omit [FiniteDimensional ℝ E] [Fintype J] in
private theorem hasDerivWithinAt_restrictedMass (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) {Q : Set E} (hQ : IsCompact Q)
    {u : ℝ → ι → E →ᵇ ℝ} {du : ι → E →ᵇ ℝ} {t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt u du s t) :
    HasDerivWithinAt (fun t => restrictedMassPair μ c hS hc hQ (u t) (u t))
      (2*restrictedMassPair μ c hS hc hQ (u t) du) s t := by
  let L := lp2Cutoff μ hQ.measurableSet hQ.measure_lt_top.ne
  let M := c.massBCF hS hc
  have h₁ (i : ι) := (L.comp (ContinuousLinearMap.proj i)).hasFDerivAt.comp_hasDerivWithinAt t h
  have h₂ (i : ι) := ((L.comp (ContinuousLinearMap.proj i)).comp M).hasFDerivAt.comp_hasDerivWithinAt t h
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (h₁ i).inner ℝ (h₂ i))
  have hD : HasDerivWithinAt (fun t => restrictedMassPair μ c hS hc hQ (u t) (u t))
      (restrictedMassPair μ c hS hc hQ (u t) du + restrictedMassPair μ c hS hc hQ du (u t)) s t := by
    change HasDerivWithinAt
      (fun q => ∑ i, ⟪L (u q i),L (M (u q) i)⟫_ℝ)
      (∑ i, (⟪L (u t i),L (M du i)⟫_ℝ + ⟪L (du i),L (M (u t) i)⟫_ℝ)) s t at hd
    rw [Finset.sum_add_distrib] at hd
    exact hd
  rw [restrictedMassPair_symm μ c hS hc hQ du (u t),← two_mul] at hD
  exact hD

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem matrixPair_time_eq_spatialPair (c : StationarySymmetricSystem E ι J)
    {u : E → ι → ℝ} {v : ι → ℝ} {x : E}
    (h : c.mass x *ᵥ v = c.unitMassSystem.normalizedSpatialAction u x) :
    matrixPair (c.mass x) (u x) v = c.spatialPair u u x := by
  calc
    _ = ∑ i, u x i*(c.mass x *ᵥ v) i := by
      simp only [matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
    _ = c.spatialPair u u x := by
      simp only [h,unitMassSystem_normalizedSpatialAction,spatialPair,matrixPair,mul_sub,
        Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
      congr 1
      exact Finset.sum_comm

include μ

/-- A compactly supported trajectory with zero initial data vanishes if the
integrated energy production is bounded above by the homogeneous spatial energy
production. This allows a force whose energy contribution is nonpositive. -/
theorem ConstantOutside.zero_of_compactEvolution_of_power_le (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) {Q : Set E} (hQ : IsCompact Q)
    {T : ℝ} (hT : 0 ≤ T) {u du : ℝ → ι → E →ᵇ ℝ} (hInit : u 0 = 0)
    (hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (du t) (Icc 0 T) t)
    (hSmooth : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ ∞ (u t i : E → ℝ))
    (hQ₀ : ∀ t ∈ Icc 0 T, ∀ x ∉ Q, ∀ i, u t i x = 0)
    (hPower : ∀ t ∈ Icc 0 T,
      (∫ x, matrixPair (c.mass x) (fun i => u t i x) (fun i => du t i x) ∂μ) ≤
        ∫ x, c.spatialPair (fun y i => u t i y) (fun y i => u t i y) x ∂μ) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  let en (t : ℝ) := restrictedMassPair μ c hS hc hQ (u t) (u t)
  let rate (t : ℝ) := 2*restrictedMassPair μ c hS hc hQ (u t) (du t)
  let U (t : ℝ) (x : E) (i : ι) := u t i x
  have hEnergy (t : ℝ) (ht : t ∈ Icc 0 T) :
      en t = ∫ x, c.massDensity (U t) x ∂μ := by
    dsimp only [en]
    rw [restrictedMassPair_integral]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [matrixPair,hQ₀ t ht x hx])
  have hRate (t : ℝ) (ht : t ∈ Icc 0 T) :
      rate t ≤ 2*(∫ x, c.spatialPair (U t) (U t) x ∂μ) := by
    dsimp only [rate]
    rw [restrictedMassPair_integral,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [matrixPair,hQ₀ t ht x hx])]
    exact mul_le_mul_of_nonneg_left (hPower t ht) (by norm_num)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt en (rate t) (Icc 0 T) t :=
    hasDerivWithinAt_restrictedMass μ c hS hc hQ (hD t ht)
  obtain ⟨A,hA,hBound⟩ := c.integral_spatialPair_le_massDensity μ hQ
  have hDiff (t : ℝ) (ht : t ∈ Icc 0 T) : rate t ≤ (2*A)*en t := by
    rw [hEnergy t ht,mul_assoc]
    exact (hRate t ht).trans (mul_le_mul_of_nonneg_left
      (hBound (hSmooth t ht) (fun x hx => funext (hQ₀ t ht x hx))) (by norm_num))
  let G (t : ℝ) := Real.exp (-(2*A)*t)*en t
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt G (Real.exp (-(2*A)*t)*(rate t-(2*A)*en t)) (Icc 0 T) t := by
    have hExp := ((hasDerivAt_id t).const_mul (-(2*A))).exp
    have h := hExp.hasDerivWithinAt.mul (he t ht)
    convert h using 1
    · rfl
    · simp only [id_eq]
      ring
  have hMono : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hG t ht).continuousWithinAt)
    · exact fun t ht => (hG t (interior_subset ht)).mono interior_subset
    · exact fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hDiff t (interior_subset ht)))
  have hStart : G 0 = 0 := by
    dsimp only [G]
    rw [hEnergy 0 ⟨le_rfl,hT⟩]
    simp [massDensity,matrixPair,U,hInit]
  intro t ht
  have hN (x : E) : 0 ≤ c.massDensity (U t) x := by
    by_cases hx : U t x = 0
    · simp [massDensity,matrixPair,hx]
    · exact (c.mass_pos x (U t x) hx).le
  have hLe := hMono ⟨le_rfl,hT⟩ ht ht.1
  rw [hStart] at hLe
  change Real.exp (-(2*A)*t)*en t ≤ 0 at hLe
  have hn := nonpos_of_mul_nonpos_right hLe (Real.exp_pos (-(2*A)*t))
  rw [hEnergy t ht] at hn
  have hz := le_antisymm hn (integral_nonneg hN)
  have hSupport (i : ι) : HasCompactSupport (u t i : E → ℝ) :=
    hQ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by_contra fun h => hx (hQ₀ t ht x h i)) hQ.isClosed)
  have hInt := c.massDensity_integrable μ (hSmooth t ht) hSupport
  have hae := (integral_eq_zero_iff_of_nonneg hN hInt).mp hz
  have hCont : Continuous (c.massDensity (U t)) := matrixPair_continuous
    (fun i j => (c.mass_smooth i j).continuous) (fun i => (u t i).continuous) (fun i => (u t i).continuous)
  have hZ := (hCont.ae_eq_iff_eq μ continuous_const).mp hae
  funext i
  ext x
  have hx : U t x = 0 := by
    by_contra hnz
    exact (c.mass_pos x (U t x) hnz).ne' (congrFun hZ x)
  exact congrFun hx i

/-- A classical solution of the homogeneous system with zero data and common
compact spatial support vanishes on a closed time slab. -/
theorem ConstantOutside.zero_of_compactEvolution (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) {Q : Set E} (hQ : IsCompact Q)
    {T : ℝ} (hT : 0 ≤ T) {u du : ℝ → ι → E →ᵇ ℝ} (hInit : u 0 = 0)
    (hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (du t) (Icc 0 T) t)
    (hSmooth : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ ∞ (u t i : E → ℝ))
    (hQ₀ : ∀ t ∈ Icc 0 T, ∀ x ∉ Q, ∀ i, u t i x = 0)
    (hEq : ∀ t ∈ Icc 0 T, ∀ x, c.mass x *ᵥ (fun i => du t i x) =
      c.unitMassSystem.normalizedSpatialAction (fun y i => u t i y) x) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  refine hc.zero_of_compactEvolution_of_power_le μ c hS hQ hT hInit hD hSmooth hQ₀ (fun t ht => ?_)
  have hPair (x : E) := matrixPair_time_eq_spatialPair c (hEq t ht x)
  simp_rw [hPair]
  exact le_rfl

/-- Two classical compactly supported evolutions on a common slab with the
same initial values are equal throughout that slab. -/
theorem ConstantOutside.compactEvolution_unique (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) {Q : Set E} (hQ : IsCompact Q)
    {T : ℝ} (hT : 0 ≤ T) {u v du dv : ℝ → ι → E →ᵇ ℝ} (hInit : u 0 = v 0)
    (hDu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (du t) (Icc 0 T) t)
    (hDv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (dv t) (Icc 0 T) t)
    (hu : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ ∞ (u t i : E → ℝ))
    (hv : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ ∞ (v t i : E → ℝ))
    (hQ₀ : ∀ t ∈ Icc 0 T, ∀ x ∉ Q, ∀ i, u t i x = 0 ∧ v t i x = 0)
    (hU : ∀ t ∈ Icc 0 T, ∀ x, c.mass x *ᵥ (fun i => du t i x) =
      c.unitMassSystem.normalizedSpatialAction (fun y i => u t i y) x)
    (hV : ∀ t ∈ Icc 0 T, ∀ x, c.mass x *ᵥ (fun i => dv t i x) =
      c.unitMassSystem.normalizedSpatialAction (fun y i => v t i y) x) :
    ∀ t ∈ Icc 0 T, u t = v t := by
  have hSpatial (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
      c.mass x *ᵥ ((fun i => du t i x) - (fun i => dv t i x)) =
        c.unitMassSystem.normalizedSpatialAction (fun y i => u t i y-v t i y) x := by
    rw [Matrix.mulVec_sub,hU t ht x,hV t ht x]
    funext i
    have he (a : J) (j : ι) :
        directional (c.direction a) (fun y => u t j y-v t j y) x =
          directional (c.direction a) (u t j : E → ℝ) x -
            directional (c.direction a) (v t j : E → ℝ) x := by
      change fderiv ℝ ((u t j : E → ℝ) - (v t j : E → ℝ)) x (c.direction a) = _
      rw [fderiv_sub ((hu t ht j).differentiable (by simp) x) ((hv t ht j).differentiable (by simp) x)]
      rfl
    simp only [unitMassSystem_normalizedSpatialAction,Pi.sub_apply,he,mul_sub,Finset.sum_sub_distrib]
    ring
  have h0 := hc.zero_of_compactEvolution μ c hS hQ hT
    (u := fun t => u t-v t) (du := fun t => du t-dv t) (sub_eq_zero.mpr hInit)
    (fun t ht => (hDu t ht).sub (hDv t ht))
    (fun t ht i => (hu t ht i).sub (hv t ht i))
    (fun t ht x hx i => by simp [(hQ₀ t ht x hx i).1,(hQ₀ t ht x hx i).2])
    hSpatial
  exact fun t ht => sub_eq_zero.mp (h0 t ht)

end
end ExtremalKerr.StationarySymmetricSystem
