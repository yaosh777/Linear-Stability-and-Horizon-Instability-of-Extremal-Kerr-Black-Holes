import ExtremalKerr.StationaryCoordinateJetLimit
import ExtremalKerr.StationaryCoordinateJetRegularity
import ExtremalKerr.StationaryMollifiedTimeLimit

/-! The cutoff evolution has spatially smooth representatives that are continuous in time
in every spatial jet norm. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff BoundedContinuousFunction Topology Pointwise

variable {n : ℕ} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The cutoff system on Cartesian space has an all-future square-integrable evolution
whose states have smooth spatial representatives. The representatives and their spatial
derivatives vary continuously in time in the supremum norm. -/
theorem ConstantOutside.exists_coordinateEvolution
    (c : StationarySymmetricSystem (Fin n → ℝ) ι J)
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → Fin n) (ha : ∀ j, coordinateDirection (a j) = c.direction j)
    (u₀ : ι → (Fin n → ℝ) →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : (Fin n → ℝ) → ℝ))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    let Q := K ∪ (S + Metric.closedBall 0 1)
    ∃ (p : List (Fin n) → ι → ℝ → ((Fin n → ℝ) →ᵇ ℝ))
      (v : List (Fin n) → ι → ℝ → Lp ℝ 2 (volume : Measure (Fin n → ℝ))),
      let V (t : ℝ) (i : ι) := c.massLp2 volume hS hc (fun j => v [] j t) i
      let P (t : ℝ) (i : ι) := c.spatialActionLp2 volume hS hc a (fun w j => v w j t) i
      (∀ i, p [] i 0 = u₀ i) ∧
      (∀ w i t x, 0 ≤ t → x ∉ Q → p w i t x = 0) ∧
      (∀ w i T, 0 ≤ T → ContinuousOn (p w i) (Icc 0 T)) ∧
      (∀ w i t, 0 ≤ t → ContDiff ℝ ∞ (p w i t : (Fin n → ℝ) → ℝ)) ∧
      (∀ w i t, 0 ≤ t → (p w i t : (Fin n → ℝ) → ℝ) =
        iterDirectional coordinateDirection w (p [] i t : (Fin n → ℝ) → ℝ)) ∧
      (∀ w i t, 0 ≤ t → ⇑(v w i t) =ᵐ[volume] p w i t) ∧
      (∀ i t, 0 < t → HasDerivAt (fun s => V s i) (P t i) t) ∧
      (∀ i T, 0 ≤ T → ContinuousOn (fun t => P t i) (Icc 0 T)) ∧
      ∀ i t, 0 ≤ t → V t i - V 0 i = ∫ s in 0..t, P s i := by
  let b := Pi.basisFun ℝ (Fin n)
  have he (i : Fin n) : coordinateDirection i = b i := by
    simp [b,coordinateDirection,Pi.basisFun_apply]
  obtain ⟨k,hk,hkc,u,hu,huc,v,hKernel,hU,hQ,hQ₀,hv,_,_⟩ :=
    hc.exists_mollifiedSequence_jetLp2_limit volume c hS coordinateDirection b id he a ha u₀ hu₀ hK hK₀
  let r (k : ℕ) := ((k : ℝ)+1)⁻¹
  have hr : Tendsto r atTop (𝓝 (0 : ℝ)) := by
    have h' : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp h'
  have hTime := hc.mollifiedSequence_Lp2_timeEquation volume c hS coordinateDirection b id he a ha
    (r := r) (fun k => by unfold r; positivity) hr hk hkc
    (fun k => (hKernel k).1.le) (fun k => (hKernel k).2.1)
    (fun k => (hKernel k).2.2.1) (fun k => (hKernel k).2.2.2) u₀ (fun k => (hU k).1)
    (fun k => (hU k).2) hu huc hQ hQ₀ v hv
  choose q hq hq₀ hqRep using fun i => exists_coordinateJetBCF_limit
    (fun k t => hu k t i) (fun k t => huc k t i) hQ (fun k t x hx => hQ₀ k t x hx i)
    (fun w => v w i) (fun w => hv w i)
  let p (w : List (Fin n)) (i : ι) := q i w
  have hInit (i : ι) : p [] i 0 = u₀ i := by
    have h := (hq i [] 0 le_rfl).tendsto_at (by simp : (0 : ℝ) ∈ Icc 0 0)
    have hEq (k : ℕ) : coordinateJetBCF (hu k 0 i) hQ (fun x hx => hQ₀ k 0 x hx i) [] = u₀ i := by
      ext x
      change u k 0 i x = u₀ i x
      rw [(hU k).1]
    simp_rw [hEq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hCont (w : List (Fin n)) (i : ι) (T : ℝ) (hT : 0 ≤ T) : ContinuousOn (p w i) (Icc 0 T) := by
    apply (hq i w T hT).continuousOn
    apply Eventually.frequently
    apply Eventually.of_forall
    intro k
    obtain ⟨z,dz,hdz,hz,_⟩ := c.exists_mollifiedEvolution_jet volume (hk k) (hkc k) hS hc
      coordinateDirection w (hU k).2 (hu k 0) (huc k 0)
    have hzCont := (continuous_apply i).comp
      (continuous_iff_continuousAt.mpr fun t => (hdz t).continuousAt)
    have hEq (t : ℝ) : z t i = coordinateJetBCF (hu k t i) hQ (fun x hx => hQ₀ k t x hx i) w := by
      ext x
      exact hz t i x
    change Continuous (fun t => z t i) at hzCont
    simp_rw [hEq] at hzCont
    exact hzCont.continuousOn
  have hSmooth (i : ι) (t : ℝ) (ht : 0 ≤ t) :=
    coordinateJet_contDiff_of_uniformLimits (fun k => hu k t i) (fun w => p w i t) fun w =>
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
        ((hq i w t ht).tendsto_at (right_mem_Icc.mpr ht))
  exact ⟨p,v,hInit,fun w i => hq₀ i w,hCont,fun w i t ht => (hSmooth i t ht).1 w,
    fun w i t ht => (hSmooth i t ht).2 w,fun w i => hqRep i w,hTime⟩

end
end ExtremalKerr.StationarySymmetricSystem
