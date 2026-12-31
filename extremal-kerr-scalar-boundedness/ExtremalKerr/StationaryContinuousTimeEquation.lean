import ExtremalKerr.StationaryCoordinateEvolution

/-! The square-integrable evolution of compactly supported continuous states
lifts to a classical time equation in the supremum norm. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction Topology Pointwise Interval

/-- A continuous integrand gives a time derivative on each future slab,
including the derivative relative to the slab at its endpoints. -/
theorem hasDerivWithinAt_of_futureIntegral {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {f g : ℝ → Y}
    (hg : ∀ T ≥ 0, ContinuousOn g (Icc 0 T))
    (hf : ∀ t ≥ 0, f t - f 0 = ∫ s in 0..t, g s)
    (T t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt f (g t) (Icc 0 T) t := by
  have hCon := hg T (ht.1.trans ht.2)
  have hInt : IntervalIntegrable g volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hCon.mono (Icc_subset_Icc_right ht.2)
  let : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right hInt
    (s := Icc 0 T) (t := Icc 0 T) (hCon.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hCon t ht)
  have hEq (s : ℝ) (hs : s ∈ Icc 0 T) : f s = f 0 + ∫ x in 0..s, g x := by
    exact (sub_eq_iff_eq_add.mp (hf s hs.1)).trans (add_comm _ _)
  exact (hd.const_add (f 0)).congr hEq (hEq t ht)

/-- The integral equation in `L²` determines the same integral equation
in the space of bounded continuous states with a common finite-measure support. -/
theorem futureIntegral_of_lp2Cutoff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure]
    {Q : Set E} (hQ : MeasurableSet Q) (hQμ : μ Q ≠ ⊤)
    {f g : ℝ → E →ᵇ ℝ} (hf₀ : ∀ t ≥ 0, ∀ x ∉ Q, f t x = 0)
    (hg₀ : ∀ t ≥ 0, ∀ x ∉ Q, g t x = 0)
    (hg : ∀ T ≥ 0, ContinuousOn g (Icc 0 T))
    (h : ∀ t ≥ 0, lp2Cutoff μ hQ hQμ (f t) - lp2Cutoff μ hQ hQμ (f 0) =
      ∫ s in 0..t, lp2Cutoff μ hQ hQμ (g s)) :
    ∀ t ≥ 0, f t - f 0 = ∫ s in 0..t, g s := by
  let L := lp2Cutoff μ hQ hQμ
  intro t ht
  have hInt : IntervalIntegrable g volume 0 t :=
    (by simpa only [uIcc_of_le ht] using hg t ht : ContinuousOn g (uIcc 0 t)).intervalIntegrable
  have hEq : L (f t - f 0) = L (∫ s in 0..t, g s) := by
    rw [map_sub,← L.intervalIntegral_comp_comm hInt]
    exact h t ht
  have hLeft (x : E) (hx : x ∉ Q) : (f t - f 0) x = 0 := by
    rw [BoundedContinuousFunction.sub_apply,hf₀ t ht x hx,hf₀ 0 le_rfl x hx,sub_zero]
  have hRight (x : E) (hx : x ∉ Q) : (∫ s in 0..t, g s) x = 0 := by
    let ev : (E →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    change ev (∫ s in 0..t, g s) = 0
    rw [← ev.intervalIntegral_comp_comm hInt]
    have h0 : (∫ s in 0..t, ev (g s)) = ∫ s in 0..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs
        exact hg₀ s hs.1 x hx
    simpa only [intervalIntegral.integral_zero] using h0
  have hAe : ⇑(L (f t - f 0)) =ᵐ[μ] ⇑(L (∫ s in 0..t, g s)) := by rw [hEq]
  have hae := (lp2Cutoff_coeFn_of_zero_outside μ hQ hQμ _ hLeft).symm.trans
    (hAe.trans (lp2Cutoff_coeFn_of_zero_outside μ hQ hQμ _ hRight))
  exact BoundedContinuousFunction.ext fun x =>
    congrFun (((f t - f 0).continuous.ae_eq_iff_eq μ (∫ s in 0..t, g s).continuous).mp hae) x

variable {E B ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι] [Fintype J]

omit [NormedSpace ℝ E] [DecidableEq ι] in
private theorem lp2Cutoff_coefficientProduct (μ : Measure E)
    {Q : Set E} (hQ : MeasurableSet Q) (hQμ : μ Q ≠ ⊤)
    (A : ι → ι → E →ᵇ ℝ) (u : ι → E →ᵇ ℝ) (v : ι → Lp ℝ 2 μ)
    (h₀ : ∀ x ∉ Q, ∀ i, u i x = 0) (hRep : ∀ i, ⇑(v i) =ᵐ[μ] u i) (i : ι) :
    lp2Cutoff μ hQ hQμ (coefficientProduct A u i) = lp2Matrix μ A v i := by
  apply Lp.ext
  have h : ∀ x ∉ Q, coefficientProduct A u i x = 0 := by
    intro x hx
    simp [coefficientProduct_apply,h₀ x hx]
  refine (lp2Cutoff_coeFn_of_zero_outside μ hQ hQμ _ h).trans ?_
  filter_upwards [lp2Matrix_coeFn μ A v i,ae_all_iff.mpr hRep] with x h₁ h₂
  simp only [coefficientProduct_apply,h₁,h₂]

/-- The original mass matrix acting on bounded continuous data. -/
def massBCF (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) :=
  coefficientProduct fun i j => boundedCoefficient hS (c.mass_smooth i j).continuous
    (b := (1 : Matrix ι ι ℝ) i j) (fun x hx => by rw [hc.mass_eq_one x hx])

private def lowerBCF (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) :=
  coefficientProduct fun i j => boundedCoefficient hS (c.lower_smooth i j).continuous
    (b := 0) (fun x hx => by rw [hc.lower_eq_zero x hx]; rfl)

private def fluxBCF (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (j : J) :=
  coefficientProduct fun i l => boundedCoefficient hS (c.flux_smooth j i l).continuous
    (b := 0) (fun x hx => by rw [hc.flux_eq_zero j x hx]; rfl)

/-- Apply the spatial right-hand side to bounded continuous zeroth and first spatial jets. -/
def spatialActionBCF (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (a : J → B) (p : List B → ι → E →ᵇ ℝ) :
    ι → E →ᵇ ℝ :=
  c.lowerBCF hS hc (p []) - ∑ j, c.fluxBCF hS hc j (p [a j])

omit [MeasurableSpace E] [BorelSpace E] [Fintype J] in
theorem massBCF_apply (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (u : ι → E →ᵇ ℝ) (x : E) (i : ι) :
    c.massBCF hS hc u i x = (c.mass x *ᵥ fun j => u j x) i :=
  coefficientProduct_apply _ _ _ _

omit [MeasurableSpace E] [BorelSpace E] in
theorem spatialActionBCF_apply (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (a : J → B) (p : List B → ι → E →ᵇ ℝ)
    (x : E) (i : ι) :
    c.spatialActionBCF hS hc a p i x =
      (c.lower x *ᵥ fun j => p [] j x) i - ∑ j, (c.flux j x *ᵥ fun l => p [a j] l x) i := by
  simp only [spatialActionBCF,Pi.sub_apply,Finset.sum_apply,BoundedContinuousFunction.sub_apply]
  rw [show (∑ j, c.fluxBCF hS hc j (p [a j]) i) x = ∑ j, c.fluxBCF hS hc j (p [a j]) i x from
    map_sum (BoundedContinuousFunction.evalCLM ℝ x) _ _]
  simp only [lowerBCF,fluxBCF,coefficientProduct_apply,Matrix.mulVec,dotProduct]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem inverseMassProduct_apply (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (u : ι → E →ᵇ ℝ) (x : E) (i : ι) :
    c.inverseMassProduct hS hc u i x = (c.inverseMass x *ᵥ fun j => u j x) i :=
  coefficientProduct_apply _ _ _ _

theorem inverseMassProduct_massBCF (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (u : ι → E →ᵇ ℝ) :
    c.inverseMassProduct hS hc (c.massBCF hS hc u) = u := by
  funext i
  ext x
  simp only [inverseMassProduct_apply,massBCF_apply,Matrix.mulVec_mulVec,
    c.inverseMass_mul_mass,Matrix.one_mulVec]

/-- For compactly supported bounded continuous representatives, the mass-weighted
Hilbert integral equation implies the original classical time equation on every slab. -/
theorem ConstantOutside.continuousTimeEquation_of_Lp2
    (μ : Measure E) [μ.IsOpenPosMeasure]
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → B) (p : List B → ι → ℝ → E →ᵇ ℝ) (v : List B → ι → ℝ → Lp ℝ 2 μ)
    {Q : Set E} (hQ : MeasurableSet Q) (hQμ : μ Q ≠ ⊤)
    (h₀ : ∀ w i t, 0 ≤ t → ∀ x ∉ Q, p w i t x = 0)
    (hCont : ∀ w i T, 0 ≤ T → ContinuousOn (p w i) (Icc 0 T))
    (hRep : ∀ w i t, 0 ≤ t → ⇑(v w i t) =ᵐ[μ] p w i t)
    (hIntegral : ∀ i t, 0 ≤ t →
      c.massLp2 μ hS hc (fun j => v [] j t) i - c.massLp2 μ hS hc (fun j => v [] j 0) i =
        ∫ s in 0..t, c.spatialActionLp2 μ hS hc a (fun w j => v w j s) i) :
    let U (t : ℝ) := fun i => p [] i t
    let F (t : ℝ) := c.spatialActionBCF hS hc a (fun w j => p w j t)
    let G (t : ℝ) := c.inverseMassProduct hS hc (F t)
    (∀ T t, t ∈ Icc 0 T → HasDerivWithinAt U (G t) (Icc 0 T) t) ∧
    (∀ T ≥ 0, ContinuousOn G (Icc 0 T)) ∧
    ∀ t ≥ 0, U t - U 0 = ∫ s in 0..t, G s := by
  let U (t : ℝ) := fun i => p [] i t
  let V (t : ℝ) := c.massBCF hS hc (U t)
  let F (t : ℝ) := c.spatialActionBCF hS hc a (fun w j => p w j t)
  let G (t : ℝ) := c.inverseMassProduct hS hc (F t)
  let L := lp2Cutoff μ hQ hQμ
  have hFcont (T : ℝ) (hT : 0 ≤ T) : ContinuousOn F (Icc 0 T) := by
    unfold F spatialActionBCF
    exact (c.lowerBCF hS hc).continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => hCont [] i T hT) |>.sub
        (continuousOn_finsetSum _ fun j _ =>
          (c.fluxBCF hS hc j).continuous.comp_continuousOn
            (continuousOn_pi.mpr fun i => hCont [a j] i T hT))
  have hVar (i : ι) (T : ℝ) (hT : 0 ≤ T) : ContinuousOn (fun t => F t i) (Icc 0 T) :=
    (continuous_apply i).comp_continuousOn (hFcont T hT)
  have hV0 (i : ι) (t : ℝ) (ht : 0 ≤ t) (x : E) (hx : x ∉ Q) : V t i x = 0 := by
    simp [V,U,massBCF_apply,Matrix.mulVec,dotProduct,h₀ [] _ t ht x hx]
  have hF0 (i : ι) (t : ℝ) (ht : 0 ≤ t) (x : E) (hx : x ∉ Q) : F t i x = 0 := by
    simp [F,spatialActionBCF_apply,Matrix.mulVec,dotProduct,h₀ _ _ t ht x hx]
  have hVe (i : ι) (t : ℝ) (ht : 0 ≤ t) :
      L (V t i) = c.massLp2 μ hS hc (fun j => v [] j t) i :=
    lp2Cutoff_coefficientProduct μ hQ hQμ _ _ _ (fun x hx j => h₀ [] j t ht x hx) (fun j => hRep [] j t ht) i
  have hFe (i : ι) (t : ℝ) (ht : 0 ≤ t) :
      L (F t i) = c.spatialActionLp2 μ hS hc a (fun w j => v w j t) i := by
    have hL (w : List B) {A : ι → ι → E →ᵇ ℝ} :
        L (coefficientProduct A (fun j => p w j t) i) = lp2Matrix μ A (fun j => v w j t) i :=
      lp2Cutoff_coefficientProduct μ hQ hQμ _ _ _ (fun x hx j => h₀ w j t ht x hx) (fun j => hRep w j t ht) i
    simp only [F,spatialActionBCF,spatialActionLp2,Pi.sub_apply,Finset.sum_apply,map_sub,_root_.map_sum,
      lowerBCF,fluxBCF,lowerLp2,fluxLp2,hL]
  have hVIntegral (i : ι) (t : ℝ) (ht : 0 ≤ t) : V t i - V 0 i = ∫ s in 0..t, F s i := by
    refine futureIntegral_of_lp2Cutoff μ hQ hQμ (hV0 i) (hF0 i) (hVar i) (fun s hs => ?_) t ht
    change L (V s i) - L (V 0 i) = ∫ y in 0..s, L (F y i)
    rw [hVe i s hs,hVe i 0 le_rfl,hIntegral i s hs]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hs] at hy
    exact (hFe i y hy.1).symm
  have hVe' (t : ℝ) (ht : 0 ≤ t) : V t - V 0 = ∫ s in 0..t, F s := by
    have hInt : IntervalIntegrable F volume 0 t :=
      (by simpa only [uIcc_of_le ht] using hFcont t ht : ContinuousOn F (uIcc 0 t)).intervalIntegrable
    funext i
    let ev : (ι → E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ) := ContinuousLinearMap.proj i
    exact (hVIntegral i t ht).trans (ev.intervalIntegral_comp_comm hInt)
  have hContG (T : ℝ) (hT : 0 ≤ T) : ContinuousOn G (Icc 0 T) :=
    (c.inverseMassProduct hS hc).continuous.comp_continuousOn (hFcont T hT)
  have hUG (t : ℝ) (ht : 0 ≤ t) : U t - U 0 = ∫ s in 0..t, G s := by
    let Lm := c.inverseMassProduct hS hc
    have hInt : IntervalIntegrable F volume 0 t :=
      (by simpa only [uIcc_of_le ht] using hFcont t ht : ContinuousOn F (uIcc 0 t)).intervalIntegrable
    have h := congrArg Lm (hVe' t ht)
    rw [map_sub,← Lm.intervalIntegral_comp_comm hInt] at h
    simpa only [Lm,V,inverseMassProduct_massBCF] using h
  exact ⟨hasDerivWithinAt_of_futureIntegral hContG hUG,hContG,hUG⟩

/-- Compact smooth data produce a spatially smooth evolution whose ordinary spatial
derivatives satisfy the cutoff system with a classical time derivative. -/
theorem ConstantOutside.exists_classicalCoordinateEvolution
    {n : ℕ} (c : StationarySymmetricSystem (Fin n → ℝ) ι J)
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → Fin n) (ha : ∀ j, coordinateDirection (a j) = c.direction j)
    (u₀ : ι → (Fin n → ℝ) →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : (Fin n → ℝ) → ℝ))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    let Q := K ∪ (S + Metric.closedBall 0 1)
    ∃ p : List (Fin n) → ι → ℝ → ((Fin n → ℝ) →ᵇ ℝ),
      let U (t : ℝ) := fun i => p [] i t
      let G (t : ℝ) := c.inverseMassProduct hS hc (c.spatialActionBCF hS hc a (fun w j => p w j t))
      (U 0 = u₀) ∧
      (∀ w i t x, 0 ≤ t → x ∉ Q → p w i t x = 0) ∧
      (∀ w i T, 0 ≤ T → ContinuousOn (p w i) (Icc 0 T)) ∧
      (∀ w i t, 0 ≤ t → ContDiff ℝ ∞ (p w i t : (Fin n → ℝ) → ℝ)) ∧
      (∀ w i t, 0 ≤ t → (p w i t : (Fin n → ℝ) → ℝ) =
        iterDirectional coordinateDirection w (U t i : (Fin n → ℝ) → ℝ)) ∧
      (∀ T t, t ∈ Icc 0 T → HasDerivWithinAt U (G t) (Icc 0 T) t) ∧
      (∀ t, 0 < t → HasDerivAt U (G t) t) ∧
      (∀ T ≥ 0, ContinuousOn G (Icc 0 T)) ∧
      (∀ t ≥ 0, U t - U 0 = ∫ s in 0..t, G s) ∧
      ∀ t ≥ 0, ∀ x, c.mass x *ᵥ (fun i => G t i x) =
        c.unitMassSystem.normalizedSpatialAction (fun y i => U t i y) x := by
  obtain ⟨p,v,hInit,hSup,hCont,hSmooth,hSpatial,hRep,_,_,hInt⟩ :=
    hc.exists_coordinateEvolution c hS a ha u₀ hu₀ hK hK₀
  let Q := K ∪ (S + Metric.closedBall 0 1)
  have hQ : IsCompact Q := hK.union (hS.add (isCompact_closedBall _ _))
  obtain ⟨hD,hCG,hIntG⟩ := hc.continuousTimeEquation_of_Lp2 volume c hS a p v
    hQ.measurableSet hQ.measure_lt_top.ne (fun w i t ht x hx => hSup w i t x ht hx) hCont hRep hInt
  refine ⟨p,funext hInit,hSup,hCont,hSmooth,hSpatial,hD,?_,hCG,hIntG,?_⟩
  · intro t ht
    have hT : t < t+1 := lt_add_of_pos_right t zero_lt_one
    exact (hD (t+1) t ⟨ht.le,hT.le⟩).hasDerivAt (Icc_mem_nhds ht hT)
  · intro t ht x
    let F := c.spatialActionBCF hS hc a (fun w j => p w j t)
    have hG : (fun i => c.inverseMassProduct hS hc F i x) = c.inverseMass x *ᵥ (fun i => F i x) :=
      funext fun i => c.inverseMassProduct_apply hS hc F x i
    change c.mass x *ᵥ (fun i => c.inverseMassProduct hS hc F i x) = _
    rw [hG,Matrix.mulVec_mulVec,c.mass_mul_inverseMass,Matrix.one_mulVec]
    funext i
    have hDir (j : J) (l : ι) : p [a j] l t x =
        directional (c.direction j) (fun y => p [] l t y) x := by
      simpa only [iterDirectional,ha] using congrFun (hSpatial [a j] l t ht) x
    simp only [F,spatialActionBCF_apply,unitMassSystem_normalizedSpatialAction,Matrix.mulVec,dotProduct,hDir]

end
end ExtremalKerr.StationarySymmetricSystem
