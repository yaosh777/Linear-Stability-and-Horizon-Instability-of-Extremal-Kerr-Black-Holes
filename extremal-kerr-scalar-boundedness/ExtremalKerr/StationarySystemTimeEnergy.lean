import ExtremalKerr.StationarySystemForcedEnergy
import ExtremalKerr.FiniteMassEvolution

/-! Integrated energy bounds for spatially smooth representatives
with absolutely continuous time dependence. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped ContDiff Topology

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Finite sums preserve absolute continuity on a closed interval. -/
theorem ac_finset_sum {A : Type*} (s : Finset A) {g : A → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ i ∈ s, AbsolutelyContinuousOnInterval (g i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, g i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
          (a := a) (b := b)
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hg i (Finset.mem_insert_self ..)).add (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

omit [Fintype J] in
private theorem energyDensity_timePrimitive (c : StationarySymmetricSystem E ι J) (x : E)
    {T : ℝ} (hT : 0 ≤ T) {u du : ℝ → ι → ℝ}
    (hu : ∀ i, AbsolutelyContinuousOnInterval (fun t => u t i) 0 T)
    (hD : ∀ᵐ s, s ∈ Icc 0 T → ∀ i, HasDerivAt (fun t => u t i) (du s i) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    matrixPair (c.mass x) (u t) (u t) =
      matrixPair (c.mass x) (u 0) (u 0) +
        ∫ s in 0..t, 2*matrixPair (c.mass x) (u s) (du s) := by
  let M := c.mass x
  let e (s : ℝ) := matrixPair M (u s) (u s)
  have hE : AbsolutelyContinuousOnInterval e 0 T := by
    unfold e matrixPair
    apply ac_finset_sum
    intro i _
    apply ac_finset_sum
    intro j _
    have hC : AbsolutelyContinuousOnInterval (fun _ => M i j) 0 T :=
      (LipschitzWith.const (M i j)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact ((hu i).fun_mul hC).fun_mul (hu j)
  have hE' := hE.mono (by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2)
  have hM : M.IsSymm := by
    ext i j
    exact c.mass_symm x j i
  have hpair (v w : ι → ℝ) : matrixPair M v w = v ⬝ᵥ (M *ᵥ w) := by
    simp only [matrixPair,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]
  have hder : ∀ᵐ s, s ∈ uIoc 0 t → deriv e s = 2*matrixPair M (u s) (du s) := by
    filter_upwards [hD] with s hs hs'
    have hs'' : s ∈ Icc 0 T := by
      rw [uIoc_of_le ht.1] at hs'
      exact ⟨hs'.1.le,hs'.2.trans ht.2⟩
    have hd := hasDerivAt_massMatrixEnergy hM (hasDerivAt_pi.mpr (hs hs''))
    change HasDerivAt (fun s => u s ⬝ᵥ (M *ᵥ u s))
      (2*(u s ⬝ᵥ (M *ᵥ du s))) s at hd
    simp_rw [← hpair] at hd
    exact hd.deriv
  have hI := hE'.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder] at hI
  change e t = e 0 + _
  linarith only [hI]

section Haar

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- Time and spatial integrability data for one forced equation on a slab. -/
structure ForcedTimeState (c : StationarySymmetricSystem E ι J) (T : ℝ) where
  u : ℝ × E → ι → ℝ
  du : ℝ × E → ι → ℝ
  F : ℝ × E → ι → ℝ
  absolutelyContinuous : ∀ x i, AbsolutelyContinuousOnInterval (fun t => u (t,x) i) 0 T
  derivative : ∀ x, ∀ᵐ s, s ∈ Icc 0 T →
    ∀ i, HasDerivAt (fun t => u (t,x) i) (du (s,x) i) s
  initial : Integrable (c.massDensity (fun x => u (0,x))) μ
  power : Integrable (fun z => 2*matrixPair (c.mass z.2) (u z) (du z))
    ((volume.restrict (Ioc 0 T)).prod μ)
  source : Integrable (fun z => ‖(WithLp.toLp 2 (F z) : EuclideanSpace ℝ ι)‖^2)
    ((volume.restrict (Ioc 0 T)).prod μ)
  equation : ∀ᵐ s, s ∈ Icc 0 T →
    (∀ i, ContDiff ℝ ∞ (fun x => u (s,x) i)) ∧
    AEStronglyMeasurable (fun x => (WithLp.toLp 2 (F (s,x)) : EuclideanSpace ℝ ι)) μ ∧
    ∀ᵐ x ∂μ, matrixPair (c.mass x) (u (s,x)) (du (s,x)) =
      c.spatialPair (fun y => u (s,y)) (fun y => u (s,y)) x+∑ i, u (s,x) i*F (s,x) i

/-- The differential form of the energy inequality, with integrability of
the energy on each slice and the source on almost every slice. -/
theorem ConstantOutside.forcedTimeEnergy_differential (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T : ℝ}, 0 ≤ T → ∀ V : ForcedTimeState μ c T,
      let e (s : ℝ) (x : E) := c.massDensity (fun y => V.u (s,y)) x
      let f (s : ℝ) (x : E) := ‖(WithLp.toLp 2 (V.F (s,x)) : EuclideanSpace ℝ ι)‖^2
      let en (s : ℝ) := ∫ x, e s x ∂μ
      (∀ s ∈ Icc 0 T, Integrable (e s) μ) ∧ AbsolutelyContinuousOnInterval en 0 T ∧
        (∀ᵐ s, s ∈ Icc 0 T → Integrable (f s) μ ∧
          ∃ p : ℝ, HasDerivAt en p s ∧ p ≤ A*en s+∫ x, f s x ∂μ) := by
  obtain ⟨A,hA,hspatial⟩ := hc.forced_spatial_energy μ c hS
  refine ⟨A,hA,?_⟩
  intro T hT V
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 T) : ∀ᵐ x ∂μ,
      c.massDensity (fun y => V.u (s,y)) x =
        c.massDensity (fun y => V.u (0,y)) x +
          ∫ q in 0..s, 2*matrixPair (c.mass x) (V.u (q,x)) (V.du (q,x)) :=
    .of_forall fun x => c.energyDensity_timePrimitive x hT (V.absolutelyContinuous x) (V.derivative x) hs
  obtain ⟨hEI,hEA,hED⟩ := spatialIntegral_timePrimitive μ hT
    (e := fun z : ℝ × E => matrixPair (c.mass z.2) (V.u z) (V.u z)) V.initial V.power hpoint
  refine ⟨hEI,hEA,?_⟩
  have hSi := (ae_restrict_iff' measurableSet_Ioc).mp V.source.prod_right_ae
  have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff,measure_singleton]
  filter_upwards [hED,V.equation,hSi,h0] with s hDer hSys hFI hs₀ hs
  have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs₀)
  have hFI' := hFI ⟨hpos,hs.2⟩
  obtain ⟨hSmooth,hMeas,hPoint⟩ := hSys hs
  exact ⟨hFI',_,hDer hs,hspatial hSmooth (hEI s hs) hMeas hFI' hPoint⟩

/-- Forced energy estimate for a spatially smooth state that is
absolutely continuous in time on each component. The spatial
support of the state is unrestricted. -/
theorem ConstantOutside.forcedTimeEnergy (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T : ℝ}, 0 ≤ T →
      ∀ {u du F : ℝ × E → ι → ℝ},
        (∀ x i, AbsolutelyContinuousOnInterval (fun t => u (t,x) i) 0 T) →
        (∀ x, ∀ᵐ s, s ∈ Icc 0 T →
          ∀ i, HasDerivAt (fun t => u (t,x) i) (du (s,x) i) s) →
        Integrable (c.massDensity (fun x => u (0,x))) μ →
        Integrable (fun z => 2*matrixPair (c.mass z.2) (u z) (du z))
          ((volume.restrict (Ioc 0 T)).prod μ) →
        Integrable (fun z => ‖(WithLp.toLp 2 (F z) : EuclideanSpace ℝ ι)‖^2)
          ((volume.restrict (Ioc 0 T)).prod μ) →
        (∀ᵐ s, s ∈ Icc 0 T →
          (∀ i, ContDiff ℝ ∞ (fun x => u (s,x) i)) ∧
          AEStronglyMeasurable (fun x => (WithLp.toLp 2 (F (s,x)) : EuclideanSpace ℝ ι)) μ ∧
          ∀ᵐ x ∂μ, matrixPair (c.mass x) (u (s,x)) (du (s,x)) =
            c.spatialPair (fun y => u (s,y)) (fun y => u (s,y)) x+∑ i, u (s,x) i*F (s,x) i) →
        ∀ t ∈ Icc 0 T,
          (∫ x, c.massDensity (fun y => u (t,y)) x ∂μ) ≤ Real.exp (A*t)*
            ((∫ x, c.massDensity (fun y => u (0,y)) x ∂μ) +
              ∫ s in 0..t, ∫ x, ‖(WithLp.toLp 2 (F (s,x)) : EuclideanSpace ℝ ι)‖^2 ∂μ) := by
  obtain ⟨A,hA,hbound⟩ := hc.forcedTimeEnergy_differential μ c hS
  refine ⟨A,hA,?_⟩
  intro T hT u du F hu hD hInitial hCross hSource hEq t ht
  let V : ForcedTimeState μ c T := ⟨u,du,F,hu,hD,hInitial,hCross,hSource,hEq⟩
  obtain ⟨_,hAC,hDer⟩ := hbound hT V
  let src (s : ℝ) := ∫ x, ‖(WithLp.toLp 2 (F (s,x)) : EuclideanSpace ℝ ι)‖^2 ∂μ
  have hSi : IntervalIntegrable src volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hSource.integral_prod_left
  apply energy_le_exp_integral_of_ae_deriv_le hT hA hAC hSi _ ht
  filter_upwards [hDer] with s h hs
  obtain ⟨_,p,hp,hpB⟩ := h hs
  simpa only [hp.deriv] using ⟨integral_nonneg fun _ => sq_nonneg _,hpB⟩

/-- Finite families of forced equations satisfy one energy estimate
if the sum of the squared forces is controlled by their total energy
density and an integrable remainder. -/
theorem ConstantOutside.coupledTimeEnergy {K : Type*} [Fintype K]
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T : ℝ}, 0 ≤ T → ∀ V : K → ForcedTimeState μ c T,
      ∀ {g : ℝ × E → ℝ}, Integrable g ((volume.restrict (Ioc 0 T)).prod μ) →
      (∀ z, 0 ≤ g z) →
      (∀ᵐ s, s ∈ Icc 0 T → ∀ᵐ x ∂μ,
        (∑ k, ‖(WithLp.toLp 2 ((V k).F (s,x)) : EuclideanSpace ℝ ι)‖^2) ≤
          R*(∑ k, c.massDensity (fun y => (V k).u (s,y)) x)+g (s,x)) →
      ∀ t ∈ Icc 0 T,
        (∑ k, ∫ x, c.massDensity (fun y => (V k).u (t,y)) x ∂μ) ≤ Real.exp (A*t) *
          ((∑ k, ∫ x, c.massDensity (fun y => (V k).u (0,y)) x ∂μ) +
            ∫ s in 0..t, ∫ x, g (s,x) ∂μ) := by
  obtain ⟨A,hA,hOne⟩ := hc.forcedTimeEnergy_differential μ c hS
  refine ⟨A+R,add_nonneg hA hR,?_⟩
  intro T hT V g hg hg₀ hcpl t ht
  let e (k : K) (s : ℝ) (x : E) := c.massDensity (fun y => (V k).u (s,y)) x
  let f (k : K) (s : ℝ) (x : E) := ‖(WithLp.toLp 2 ((V k).F (s,x)) : EuclideanSpace ℝ ι)‖^2
  let en (k : K) (s : ℝ) := ∫ x, e k s x ∂μ
  have hEi (k : K) (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (e k s) μ :=
    (hOne hT (V k)).1 s hs
  have hAC : AbsolutelyContinuousOnInterval (fun s => ∑ k, en k s) 0 T :=
    ac_finset_sum Finset.univ fun k _ => (hOne hT (V k)).2.1
  have hData := ae_all_iff.mpr (fun k : K => (hOne hT (V k)).2.2)
  have hgi := (ae_restrict_iff' measurableSet_Ioc).mp hg.prod_right_ae
  have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff,measure_singleton]
  have hG : IntervalIntegrable (fun s => ∫ x, g (s,x) ∂μ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hg.integral_prod_left
  apply energy_le_exp_integral_of_ae_deriv_le hT (add_nonneg hA hR) hAC hG _ ht
  filter_upwards [hData,hgi,h0,hcpl] with s hD hG' hs₀ hC hs
  have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs₀)
  have hFi (k : K) : Integrable (f k s) μ := (hD k hs).1
  choose p hd hb using fun k : K => (hD k hs).2
  have hds : HasDerivAt (fun s => ∑ k, en k s) (∑ k, p k) s :=
    HasDerivAt.fun_sum (fun k _ => hd k)
  have hSource : (∑ k, ∫ x, f k s x ∂μ) ≤ R*(∑ k, en k s)+∫ x, g (s,x) ∂μ := by
    have hEall : Integrable (fun x => ∑ k, e k s x) μ := integrable_finsetSum _ fun k _ => hEi k s hs
    have hFall : Integrable (fun x => ∑ k, f k s x) μ := integrable_finsetSum _ fun k _ => hFi k
    have hi := integral_mono_ae hFall ((hEall.const_mul R).add (hG' ⟨hpos,hs.2⟩)) (hC hs)
    change (∫ x, ∑ k, f k s x ∂μ) ≤ ∫ x, (R*(∑ k, e k s x)+g (s,x)) ∂μ at hi
    rwa [integral_add (hEall.const_mul R) (hG' ⟨hpos,hs.2⟩),integral_const_mul R,
      integral_finsetSum _ (fun k _ => hFi k),integral_finsetSum _ (fun k _ => hEi k s hs)] at hi
  refine ⟨integral_nonneg fun x => hg₀ (s,x),?_⟩
  rw [hds.deriv]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset K)) fun k _ => hb k
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  change (∑ k, p k) ≤ (A+R)*(∑ k, en k s)+∫ x, g (s,x) ∂μ
  linarith only [hsum,hSource]

end Haar
end
end ExtremalKerr.StationarySymmetricSystem
