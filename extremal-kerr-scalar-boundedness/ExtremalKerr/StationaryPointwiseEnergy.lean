import ExtremalKerr.StationaryCompactUniqueness

/-! The compact energy argument also applies to states with jointly continuous
pointwise time derivatives, as furnished by spacetime localization. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff Topology

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι] [Fintype J] (μ : Measure E) [IsAddHaarMeasure μ]

include μ in
/-- A compactly supported state with zero initial trace vanishes if its power
is bounded by the spatial energy production. Time differentiability is only
required pointwise on the interior of the slab. -/
theorem zero_of_pointwise_power_le (c : StationarySymmetricSystem E ι J)
    {Q : Set E} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T)
    {u du : ℝ × E → ι → ℝ} (hInit : ∀ x, u (0,x) = 0)
    (hU : ∀ i, ContinuousOn (fun z => u z i) (Icc 0 T ×ˢ univ))
    (hDu : ∀ i, ContinuousOn (fun z => du z i) (Icc 0 T ×ˢ univ))
    (hD : ∀ t ∈ Ioo 0 T, ∀ x i, HasDerivAt (fun s => u (s,x) i) (du (t,x) i) t)
    (hSmooth : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ ∞ (fun x => u (t,x) i))
    (hSupp : ∀ t ∈ Icc 0 T, ∀ x ∉ Q, u (t,x) = 0)
    (hPower : ∀ t ∈ Icc 0 T,
      (∫ x, matrixPair (c.mass x) (u (t,x)) (du (t,x)) ∂μ) ≤
        ∫ x, c.spatialPair (fun y => u (t,y)) (fun y => u (t,y)) x ∂μ) :
    ∀ t ∈ Icc 0 T, ∀ x, u (t,x) = 0 := by
  let D := Icc (0 : ℝ) T ×ˢ (univ : Set E)
  let e (z : ℝ × E) := matrixPair (c.mass z.2) (u z) (u z)
  let p (z : ℝ × E) := 2*matrixPair (c.mass z.2) (u z) (du z)
  let en (t : ℝ) := ∫ x, e (t,x) ∂μ
  let rate (t : ℝ) := ∫ x, p (t,x) ∂μ
  have hMass (i j : ι) : ContinuousOn (fun z : ℝ × E => c.mass z.2 i j) D :=
    ((c.mass_smooth i j).continuous.comp continuous_snd).continuousOn
  have hPair {g : ℝ × E → ι → ℝ} (hg : ∀ i, ContinuousOn (fun z => g z i) D) :
      ContinuousOn (fun z => matrixPair (c.mass z.2) (u z) (g z)) D := by
    unfold matrixPair
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hU i).mul (hMass i j)).mul (hg j)
  have hE : ContinuousOn e D := hPair hU
  have hP : ContinuousOn p D := (hPair hDu).const_mul 2
  have hPair0 (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) (hx : x ∉ Q) :
      p (t,x) = 0 := by simp [p,hSupp t ht x hx,matrixPair]
  have hpCompact : IntegrableOn p (Icc 0 T ×ˢ Q) (volume.prod μ) :=
    (hP.mono (Set.prod_mono Subset.rfl (subset_univ _))).integrableOn_compact (isCompact_Icc.prod hQ)
  have hp : Integrable p ((volume.restrict (Ioc 0 T)).prod μ) := by
    have hEq := hpCompact.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    change Integrable p ((volume.prod μ).restrict (Ioc 0 T ×ˢ Q)) at hEq
    rw [← Measure.prod_restrict] at hEq
    have hEq' : Integrable ((univ ×ˢ Q).indicator p) ((volume.restrict (Ioc 0 T)).prod μ) := by
      apply (integrable_indicator_iff (MeasurableSet.univ.prod hQ.measurableSet)).mpr
      rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ]
      exact hEq
    refine hEq'.congr ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    change ∀ᵐ z ∂(volume.prod μ).restrict (Ioc 0 T ×ˢ univ), (univ ×ˢ Q).indicator p z = p z
    apply (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).2
    exact Eventually.of_forall fun z hz => by
      by_cases hx : z.2 ∈ Q
      · exact Set.indicator_of_mem (show z ∈ (univ : Set ℝ) ×ˢ Q from ⟨mem_univ z.1,hx⟩) p
      · rw [Set.indicator_of_notMem (by exact fun hs => hx hs.2),hPair0 z.1 (Ioc_subset_Icc_self hz.1) z.2 hx]
  have he₀ : Integrable (fun x => e (0,x)) μ := by simp [e,hInit,matrixPair]
  have hRate (s : ℝ) (hs : s ∈ Ioo 0 T) (x : E) :
      HasDerivAt (fun t => e (t,x)) (p (s,x)) s := by
    have hM : (c.mass x).IsSymm := by
      ext i j
      exact c.mass_symm x j i
    simpa only [e,p,massMatrixEnergy,matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
      using hasDerivAt_massMatrixEnergy hM (hasDerivAt_pi.mpr (hD s hs x))
  have hPoint (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ x ∂μ, e (t,x) = e (0,x) + ∫ s in 0..t, p (s,x) := by
    refine Eventually.of_forall fun x => ?_
    have hmap : MapsTo (fun s : ℝ => (s,x)) (Icc 0 t) D :=
      fun s hs => ⟨⟨hs.1,hs.2.trans ht.2⟩,mem_univ _⟩
    have hE' := hE.comp (continuous_id.prodMk continuous_const).continuousOn hmap
    have hP' := hP.comp (continuous_id.prodMk continuous_const).continuousOn hmap
    change ContinuousOn (fun s => e (s,x)) (Icc 0 t) at hE'
    change ContinuousOn (fun s => p (s,x)) (Icc 0 t) at hP'
    have hInt : IntervalIntegrable (fun s => p (s,x)) volume 0 t :=
      (by simpa only [uIcc_of_le ht.1] using hP' :
        ContinuousOn (fun s => p (s,x)) (uIcc 0 t)).intervalIntegrable
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hE'
      (fun s hs => hRate s ⟨hs.1,hs.2.trans_le ht.2⟩ x) hInt
    linarith only [hh]
  obtain ⟨hInt,hAC,hDer⟩ := spatialIntegral_timePrimitive μ hT he₀ hp hPoint
  obtain ⟨A,hA,hBound⟩ := c.integral_spatialPair_le_massDensity μ hQ
  have hRateLe (t : ℝ) (ht : t ∈ Icc 0 T) : rate t ≤ (2*A)*en t := by
    change (∫ x, 2*matrixPair (c.mass x) (u (t,x)) (du (t,x)) ∂μ) ≤
      (2*A)*(∫ x, c.massDensity (fun y => u (t,y)) x ∂μ)
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hPower t ht).trans (hBound (hSmooth t ht) (hSupp t ht))) (by norm_num)
  intro t ht
  have hEst := energy_le_exp_integral_of_ae_deriv_le (C := 2*A) hT (by positivity) hAC
    (intervalIntegrable_const (c := (0 : ℝ))) (by
      filter_upwards [hDer] with s hs hs'
      rw [(hs hs').deriv,add_zero]
      exact ⟨le_rfl,hRateLe s hs'⟩) ht
  change en t ≤ Real.exp (2*A*t)*(en 0 + ∫ s in 0..t, (0 : ℝ)) at hEst
  have h0 : en 0 = 0 := by simp [en,e,hInit,matrixPair]
  have hNonneg (x : E) : 0 ≤ e (t,x) := by
    by_cases hx : u (t,x) = 0
    · simp [e,hx,matrixPair]
    · exact (c.mass_pos x (u (t,x)) hx).le
  have hz : en t = 0 := le_antisymm (by simpa only [h0,intervalIntegral.integral_zero,add_zero,mul_zero]
    using hEst) (integral_nonneg hNonneg)
  have hae := (integral_eq_zero_iff_of_nonneg hNonneg (hInt t ht)).mp hz
  have hCont : Continuous (fun x => e (t,x)) :=
    continuousOn_univ.mp (hE.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  have hZ := (hCont.ae_eq_iff_eq μ continuous_const).mp hae
  intro x
  by_contra hne
  exact (c.mass_pos x (u (t,x)) hne).ne' (congrFun hZ x)

end
end ExtremalKerr.StationarySymmetricSystem
