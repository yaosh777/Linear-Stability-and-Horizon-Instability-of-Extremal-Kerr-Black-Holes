import ExtremalKerr.KerrRealCutoffCompatibility
import ExtremalKerr.KerrRealAngularSum

/-! Removal of the angular cutoff on the ordinary real-frequency axis. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Set MeasureTheory AngularSpectral Radial.Entire Chart
open scoped Topology BigOperators InnerProductSpace
attribute [local instance] positivePeriod

private theorem projection_compatible_tendsto (P : ℕ → CoefficientEnd)
    (u : ℕ → AngularCoefficients) {B : ℝ} (hB : ∀ n, ‖u n‖ ≤ B)
    (hSym : ∀ n x y, ⟪x,P n y⟫_ℂ = ⟪P n x,y⟫_ℂ)
    (hCompat : ∀ {i j}, i ≤ j → P i (u j) = u i) :
    ∃ U, Tendsto u atTop (𝓝 U) := by
  let a : ℕ → ℝ := fun i => ‖u i‖^2
  have hDist {i j : ℕ} (hij : i ≤ j) : (dist (u j) (u i))^2 = a j-a i := by
    have hPair : ⟪u j,u i⟫_ℂ = ⟪u i,u i⟫_ℂ := by
      calc
        _ = ⟪u j,P i (u i)⟫_ℂ := congrArg (fun x => ⟪u j,x⟫_ℂ) (hCompat le_rfl).symm
        _ = ⟪P i (u j),u i⟫_ℂ := hSym i _ _
        _ = _ := by rw [hCompat hij]
    rw [dist_eq_norm,@norm_sub_sq ℂ, hPair,← @InnerProductSpace.norm_sq_eq_re_inner ℂ]
    dsimp [a]
    ring
  have hm : Monotone a := fun i j hij => sub_nonneg.mp ((hDist hij) ▸ sq_nonneg (dist (u j) (u i)))
  have hb : BddAbove (range a) := ⟨B^2, by
    rintro _ ⟨i,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hB i) _⟩
  let A := ⨆ i, a i
  have hA (i : ℕ) : a i ≤ A := le_ciSup hb i
  have ht : Tendsto a atTop (𝓝 A) := tendsto_atTop_ciSup hm hb
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_le_tendsto_0.mpr
  refine ⟨fun k => Real.sqrt (A-a k),fun _ => Real.sqrt_nonneg _,?_,?_⟩
  · have hOrdered (i j k : ℕ) (hki : k ≤ i) (hij : i ≤ j) :
        dist (u j) (u i) ≤ Real.sqrt (A-a k) := by
      apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (Real.sqrt_nonneg _)
      rw [hDist hij,Real.sq_sqrt (sub_nonneg.mpr (hA k))]
      exact sub_le_sub (hA j) (hm hki)
    intro i j k hki hkj
    rcases le_total i j with h | h
    · rw [dist_comm]
      exact hOrdered i j k hki h
    · exact hOrdered j i k hkj h
  · have htA : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
    simpa only [sub_self,Real.sqrt_zero] using (htA.sub ht).sqrt

private theorem realAngularAction_unique {M : ℝ} {m : ℤ} {ω : ℝ} {u v w : AngularCoefficients}
    (hv : realAngularAction M m ω u v) (hw : realAngularAction M m ω u w) : v = w := by
  obtain ⟨_,hv⟩ := hv
  obtain ⟨_,hw⟩ := hw
  exact hv.symm.trans hw

private theorem project_realAngularAction
    {M : ℝ} {hM : 0 < M} {m : ℤ} {ω : ℝ} {n : ℕ} {L U : ℝ → AngularCoefficients}
    (S : RealCumulativeModes hM m ω n L U) {u w : AngularCoefficients}
    (h : realAngularAction M m ω u w) :
    let P := cumulativeAngularContour m (kerrModePotential M m (ω:ℂ)) n
    realAngularAction M m ω (P u) (P w) := by
  let ρ := fun i => realAngularShift M m ω+S.lam i
  have hEig (i : S.ι) : realAngularAction M m ω (S.e i) ((ρ i:ℂ) • S.e i) := by
    obtain ⟨d,hd⟩ := S.eigen i
    refine ⟨d,?_⟩
    rw [add_assoc,hd]
    simp only [ρ,Complex.ofReal_add,add_smul]
  dsimp only
  rw [S.project,S.project]
  simp only [fun i => realAngularAction_pair (hEig i) h]
  exact realAngularAction_sum hEig (fun i => ⟪S.e i,u⟫_ℂ)

private theorem realAngularAction_spherical_graph {M : ℝ} {m : ℤ} {ω : ℝ}
    {u w : AngularCoefficients} (h : realAngularAction M m ω u w) :
    ∃ d : SphericalDomain m u,
      sphericalOperator m u d =
        w-(realAngularShift M m ω:ℂ) • u-kerrModePotential M m (ω:ℂ) u := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  rw [← h]
  abel

private theorem realAngularAction_of_tendsto {M : ℝ} {m : ℤ} {ω : ℝ}
    {U W : ℕ → AngularCoefficients} {u w : AngularCoefficients}
    (hGraph : ∀ k, realAngularAction M m ω (U k) (W k))
    (hU : Tendsto U atTop (𝓝 u)) (hW : Tendsto W atTop (𝓝 w)) :
    realAngularAction M m ω u w := by
  let β : ℂ := realAngularShift M m ω
  let V := kerrModePotential M m (ω:ℂ)
  let s := w-β • u-V u
  have hLim : Tendsto (fun k => W k-β • U k-V (U k)) atTop (𝓝 s) :=
    (hW.sub (hU.const_smul β)).sub (V.continuous.continuousAt.tendsto.comp hU)
  have hCoeff (j : ℕ) : (sphericalValue m j:ℂ)*u j = s j := by
    let E := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
    have hEval := E.continuous.continuousAt.tendsto.comp hLim
    have hMul := (E.continuous.continuousAt.tendsto.comp hU).const_mul (sphericalValue m j:ℂ)
    have he (k : ℕ) : E (W k-β • U k-V (U k)) = (sphericalValue m j:ℂ)*E (U k) := by
      obtain ⟨d,hd⟩ := realAngularAction_spherical_graph (hGraph k)
      exact (congrArg E hd).symm
    exact tendsto_nhds_unique hMul (hEval.congr fun k => he k)
  have hd : SphericalDomain m u := by
    unfold SphericalDomain
    rw [funext hCoeff]
    exact lp.memℓp s
  have hS : sphericalOperator m u hd = s := lp.ext (funext hCoeff)
  refine ⟨hd,?_⟩
  rw [hS]
  change β • u+(w-β • u-V u)+V u = w
  abel

set_option maxHeartbeats 1150000 in
/-- At an ordinary real frequency the physical polar profile converges
as the angular cutoff goes to infinity. Its limit obeys the same weighted
exterior bound as the finite profiles. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_exterior_limit
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0) {J₁ J₂ : ℝ → AngularCoefficients},
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      Integrable J₂ → (∀ x, realAngularAction M m ω (L x) (J₁ x)) →
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) →
      ∃ (n₀ : ℕ) (hSmall : ∀ k : ℕ, 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k))
        (U : ℝ → AngularCoefficients), ∀ y,
        let Wₖ := fun k => kerrRealCumulativeResponse hM m (n₀+k) ω hω hκ (hSmall k) L y
        SphericalDomain m (U y) ∧ Tendsto Wₖ atTop (𝓝 (U y)) ∧
        Tendsto (fun k => exteriorPolarProfile M m (ω:ℂ) y (Wₖ k)) atTop
          (𝓝 (exteriorPolarProfile M m (ω:ℂ) y (U y))) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.exp y →
          (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U y)‖ ≤
          (1+M/δ)*(Real.sqrt |ω|)⁻¹*
            (C*‖polarGraphObservation m‖*(realAngularShift M m ω+M^2*ω^2)*
              (realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖) := by
  classical
  obtain ⟨C,hC,hExt⟩ := h.cumulativeFrequencyResponse_real_exterior_angular_bound hM
  obtain ⟨D,_,hD⟩ := h.cumulativeFrequencyResponse_real_shifted_bound hM
  refine ⟨C,hC,?_⟩
  intro m ω hω hκ J₁ J₂ L hJ₂ h₁ h₂
  let V := kerrModePotential M m (ω:ℂ)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (8*‖V‖)
  have hSmall (k : ℕ) : 8*‖V‖ < midpointMargin m (n₀+k) := by
    unfold midpointMargin
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) m.natAbs,Nat.cast_nonneg (α := ℝ) k]
  let U := fun k => kerrRealCumulativeResponse hM m (n₀+k) ω hω hκ (hSmall k) L
  let P := fun k => cumulativeAngularContour m V (n₀+k)
  let S := fun k => Classical.choice (h.cumulativeFrequencyResponse_real_modes hM m (n₀+k)
    hω hκ (hSmall k))
  have hSym (k : ℕ) (f g : AngularCoefficients) : ⟪f,P k g⟫_ℂ = ⟪P k f,g⟫_ℂ :=
    (S k).projection_inner f g
  have hAll (y : ℝ) : ∃ u : AngularCoefficients,
      SphericalDomain m u ∧ Tendsto (fun k => U k y) atTop (𝓝 u) ∧
      Tendsto (fun k => exteriorPolarProfile M m (ω:ℂ) y (U k y)) atTop
        (𝓝 (exteriorPolarProfile M m (ω:ℂ) y u)) := by
    have hCompat {i j : ℕ} (hij : i ≤ j) : P i (U j y) = U i y :=
      (S i).response_nested (S j) (Nat.add_le_add_left hij _) (hSmall i) (hSmall j) y
    choose W hW hUW hBW using fun k => hD m (n₀+k) hω hκ (hSmall k) hJ₂ h₁ h₂ y
    have hCompW {i j : ℕ} (hij : i ≤ j) : P i (W j) = W i := by
      have hp := project_realAngularAction (S i) (hW j)
      change realAngularAction M m ω (P i (U j y)) (P i (W j)) at hp
      rw [hCompat hij] at hp
      exact realAngularAction_unique hp (hW i)
    have hR : 1 ≤ 1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hBW' (k : ℕ) : ‖W k‖ ≤ D*(realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖ :=
      (le_mul_of_one_le_left (norm_nonneg _) hR).trans (hBW k)
    obtain ⟨u,hu⟩ := projection_compatible_tendsto P (fun k => U k y)
      (fun k => (hUW k).trans (hBW' k)) hSym hCompat
    obtain ⟨w,hw⟩ := projection_compatible_tendsto P W hBW' hSym hCompW
    let β : ℂ := realAngularShift M m ω
    have ht : Tendsto (fun k => U k y+(W k-β • U k y-V (U k y))) atTop
        (𝓝 (u+(w-β • u-V u))) :=
      hu.add ((hw.sub (hu.const_smul β)).sub (V.continuous.continuousAt.tendsto.comp hu))
    obtain ⟨du,huD⟩ := realAngularAction_spherical_graph (realAngularAction_of_tendsto hW hu hw)
    have hObs (k : ℕ) : sphericalPolarSeries m (U k y) =
        polarGraphObservation m (U k y+(W k-β • U k y-V (U k y))) := by
      obtain ⟨d,hd⟩ := realAngularAction_spherical_graph (hW k)
      exact (polarGraphObservation_hasSum m (U k y) d).tsum_eq.trans (by rw [hd])
    have hObsLim : sphericalPolarSeries m u = polarGraphObservation m (u+(w-β • u-V u)) :=
      (polarGraphObservation_hasSum m u du).tsum_eq.trans (by rw [huD])
    refine ⟨u,du,hu,?_⟩
    simp only [exteriorPolarProfile,hObs,hObsLim]
    exact ((polarGraphObservation m).continuous.continuousAt.tendsto.comp ht).const_smul _
  choose u hu using hAll
  refine ⟨n₀,hSmall,u,?_⟩
  intro y
  refine ⟨(hu y).1,(hu y).2.1,(hu y).2.2,?_⟩
  intro δ hδ hy
  apply le_of_tendsto ((hu y).2.2.norm.const_mul (M+Real.exp y))
  exact Eventually.of_forall fun k => hExt m (n₀+k) hω hκ (hSmall k) hJ₂ h₁ h₂ hδ y hy

end
end ExtremalKerr
