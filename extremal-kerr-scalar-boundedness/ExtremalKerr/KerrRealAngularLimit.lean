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

private theorem continuous_inner_of_projected_limit
    {X : Type*} [TopologicalSpace X] (P : ℕ → CoefficientEnd)
    (U : ℕ → X → AngularCoefficients) (u : X → AngularCoefficients) {B : ℝ}
    (hB : ∀ x, ‖u x‖ ≤ B) (hCont : ∀ n, Continuous (U n))
    (hSym : ∀ n q s, ⟪q,P n s⟫_ℂ = ⟪P n q,s⟫_ℂ)
    (hProj : ∀ q, Tendsto (fun n => P n q) atTop (𝓝 q))
    (hLimit : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (u x)))
    (hCompat : ∀ x {i j}, i ≤ j → P i (U j x) = U i x)
    (q : AngularCoefficients) : Continuous (fun x => ⟪q,u x⟫_ℂ) := by
  have hEq (n : ℕ) (x : X) : P n (u x) = U n x := by
    apply tendsto_nhds_unique ((P n).continuous.continuousAt.tendsto.comp (hLimit x))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (hCompat x hk).symm
  have hSmall : Tendsto (fun n => B*‖q-P n q‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((tendsto_const_nhds (x := q)).sub (hProj q)).norm.const_mul B
  have hUni : TendstoUniformly (fun n x => ⟪q,U n x⟫_ℂ) (fun x => ⟪q,u x⟫_ℂ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hSmall.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_eq_norm,← hEq n x,hSym,← inner_sub_left]
    exact ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)).trans_eq (mul_comm _ _))).trans_lt hn
  exact hUni.continuous (Eventually.of_forall fun n => continuous_const.inner (hCont n)).frequently

set_option maxHeartbeats 850000 in
private theorem continuous_real_mode_response {M : ℝ} (hM : 0 < M) {m ω : ℝ}
    {lam₀ : ℂ} {f df : ℝ → ℂ} (hω : ω ≠ 0) (hκ : realKappa M m ω ≠ 0)
    (he : Radial.Eigenfunction M m (ω : ℂ) (radialSeparation M m (ω : ℂ) lam₀) f df)
    {L : ℝ → AngularCoefficients} (hL : Integrable L) :
    Continuous (kerrModeResponse hM m ((ω : ℂ),lam₀) L) := by
  let p : ℂ × ℂ := ((ω : ℂ),lam₀)
  have hp := kerrModeRegular_of_eigenfunction hM m (kerrModeParameters_real_noncritical hω hκ) he
  have hG : Continuous (fun s : ℝ × ℝ => kerrModeGreen hM m s.1 s.2 p) := by
    let a (s : ℝ × ℝ) := (p,s)
    have ha : Continuous a := continuous_const.prodMk continuous_id
    have hMap : MapsTo a univ (kerrModeRegular hM m ×ˢ (univ : Set (ℝ × ℝ))) :=
      fun s _ => ⟨hp,mem_univ s⟩
    have ha' : ContinuousOn a (univ : Set (ℝ × ℝ)) := ha.continuousOn
    have hg := (kerrModeGreen_joint_spatial hM m).comp ha' hMap
    simpa only [continuousOn_univ,Function.comp_def,a] using hg
  obtain ⟨C,_,hC⟩ := kerrModeGreen_weighted_real hM
  let B := C*barrierLogFactor |ω| (realKappa M m ω)
    (Real.sqrt ((radialSeparation M m (ω : ℂ) lam₀).re+1/4))^2
  have hNorm (y x : ℝ) : ‖kerrModeGreen hM m y x p‖ ≤ B :=
    (le_mul_of_one_le_left (norm_nonneg _)
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)))).trans (hC he hω hκ y x)
  unfold kerrModeResponse
  apply continuous_of_dominated (bound := fun x => B*‖L x‖)
  · intro y
    exact ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.smul hL.aestronglyMeasurable)
  · intro y
    exact Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hNorm y x) (norm_nonneg _)
  · exact hL.norm.const_mul B
  · exact Eventually.of_forall fun x =>
      (hG.comp (continuous_id.prodMk continuous_const)).smul continuous_const

private theorem CauchyEstimates.continuous_real_cutoff_graph
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M)
    (m : ℤ) (n : ℕ) {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    {W : ℝ → AngularCoefficients} :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
    let U := kerrRealCumulativeResponse hM m n ω hω hκ hSmall L
    (∀ y, realAngularAction M m ω (U y) (W y)) → Continuous U ∧ Continuous W := by
  classical
  intro L U hW
  obtain ⟨es,ls,hEig,hDom,_,hSum⟩ :=
    h.cumulativeFrequencyResponse_real_modal_graph_sum hM m n hω hκ hSmall
  let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
    (kerrModeParameters_real_noncritical hω hκ) n hSmall)
  let d (c : ↥N.centers) := Module.finrank ℂ (LinearMap.range
    (normalizedCircle (angularResolvent m (kerrModePotential M m (ω:ℂ))) c.val (N.radius c.val)).toLinearMap)
  let ι := Sigma (fun c : ↥N.centers => Fin (d c))
  let e := fun i : ι => (es i.1 i.2 : AngularCoefficients)
  let lam := fun i : ι => ls i.1 i.2
  let q := fun i => realAngularShift M m ω+lam i
  let f (i : ι) (y : ℝ) := ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(lam i:ℂ)) L y⟫_ℂ
  have hCont (i : ι) : Continuous (f i) := by
    obtain ⟨g,dg,hg⟩ := (hEig i.1 i.2).2
    exact continuous_const.inner (continuous_real_mode_response hM hω hκ hg
      (h.logarithmicFrequencySource_real_integrable hM m ω))
  have hAction (i : ι) : realAngularAction M m ω (e i) ((q i:ℂ) • e i) := by
    obtain ⟨hd,he⟩ := hDom i.1 i.2
    refine ⟨hd,?_⟩
    rw [add_assoc]
    change (realAngularShift M m ω:ℂ) • e i +
      (sphericalOperator m (es i.1 i.2) hd+kerrModePotential M m (ω:ℂ) (es i.1 i.2)) = _
    rw [he,Complex.ofReal_add,add_smul]
  have hU (y : ℝ) : U y = ∑ i : ι, f i y • e i := by
    rw [Fintype.sum_sigma]
    exact hSum y
  have hW' (y : ℝ) : W y = ∑ i : ι, ((q i:ℂ)*f i y) • e i := by
    apply realAngularAction_unique (hW y)
    rw [hU]
    exact realAngularAction_sum hAction (fun i => f i y)
  exact ⟨(continuous_finsetSum _ fun i _ => (hCont i).smul continuous_const).congr (fun y => (hU y).symm),
    (continuous_finsetSum _ fun i _ => ((hCont i).const_mul _).smul continuous_const).congr
      (fun y => (hW' y).symm)⟩

set_option maxHeartbeats 2000000 in
/-- At an ordinary real frequency the physical polar profile converges
as the angular cutoff goes to infinity. Its limit obeys the same weighted
exterior bound as the finite profiles. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_exterior_limit_continuous
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0) {J₁ J₂ : ℝ → AngularCoefficients},
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      Integrable J₂ → (∀ x, realAngularAction M m ω (L x) (J₁ x)) →
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) →
      ∃ (n₀ : ℕ) (hSmall : ∀ k : ℕ, 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k))
        (U : ℝ → AngularCoefficients),
        Continuous (fun y => exteriorPolarProfile M m (ω:ℂ) y (U y)) ∧ ∀ y,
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
  choose W hW hUW hBW using fun (k : ℕ) (y : ℝ) =>
    hD m (n₀+k) hω hκ (hSmall k) hJ₂ h₁ h₂ y
  have hCompat (y : ℝ) {i j : ℕ} (hij : i ≤ j) : P i (U j y) = U i y :=
    (S i).response_nested (S j) (Nat.add_le_add_left hij _) (hSmall i) (hSmall j) y
  have hCompW (y : ℝ) {i j : ℕ} (hij : i ≤ j) : P i (W j y) = W i y := by
    have hp := project_realAngularAction (S i) (hW j y)
    change realAngularAction M m ω (P i (U j y)) (P i (W j y)) at hp
    rw [hCompat y hij] at hp
    exact realAngularAction_unique hp (hW i y)
  let A := D*(realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖
  have hBW' (k : ℕ) (y : ℝ) : ‖W k y‖ ≤ A :=
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans
      (hBW k y)
  have hUB (k : ℕ) (y : ℝ) : ‖U k y‖ ≤ A := (hUW k y).trans (hBW' k y)
  choose u hu using fun y =>
    projection_compatible_tendsto P (fun k => U k y) (fun k => hUB k y) hSym (hCompat y)
  choose w hw using fun y =>
    projection_compatible_tendsto P (fun k => W k y) (fun k => hBW' k y) hSym (hCompW y)
  have huB (y : ℝ) : ‖u y‖ ≤ A := le_of_tendsto (hu y).norm (Eventually.of_forall fun k => hUB k y)
  have hwB (y : ℝ) : ‖w y‖ ≤ A := le_of_tendsto (hw y).norm (Eventually.of_forall fun k => hBW' k y)
  have hP (q : AngularCoefficients) : Tendsto (fun k => P k q) atTop (𝓝 q) := by
    simpa only [P,Function.comp_def,Nat.add_comm] using
      (cumulativeAngularContour_tendsto m V q).comp (tendsto_add_atTop_nat n₀)
  have hCont (k : ℕ) : Continuous (U k) ∧ Continuous (W k) :=
    h.continuous_real_cutoff_graph hM m (n₀+k) hω hκ (hSmall k) (hW k)
  have huCont := continuous_inner_of_projected_limit P U u huB (fun k => (hCont k).1) hSym hP hu hCompat
  have hwCont := continuous_inner_of_projected_limit P W w hwB (fun k => (hCont k).2) hSym hP hw hCompW
  let β : ℂ := realAngularShift M m ω
  let g (y : ℝ) := u y+(w y-β • u y-V (u y))
  have hNorm (y : ℝ) : ‖g y‖ ≤ A+((A+‖β‖*A)+‖V‖*A) := by
    apply (norm_add_le _ _).trans
    exact add_le_add (huB y) ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hwB y) (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (huB y) (norm_nonneg _))))
        ((V.le_opNorm (u y)).trans (mul_le_mul_of_nonneg_left (huB y) (norm_nonneg _)))))
  have hCoord (j : ℕ) : Continuous (fun y => g y j) := by
    let a : AngularCoefficients := lp.single 2 j 1
    have ht := (huCont a).add (((hwCont a).sub ((huCont a).const_mul β)).sub (huCont (V a)))
    refine ht.congr ?_
    intro y
    change ⟪a,u y⟫_ℂ+(⟪a,w y⟫_ℂ-β*⟪a,u y⟫_ℂ-⟪V a,u y⟫_ℂ) = g y j
    have hV : ⟪V a,u y⟫_ℂ = ⟪a,V (u y)⟫_ℂ := kerrModePotential_real_symmetric M m ω a (u y)
    rw [hV,← inner_smul_right,← inner_sub_right,← inner_sub_right,← inner_add_right]
    change ⟪a,g y⟫_ℂ = g y j
    simp [a,lp.inner_single_left]
  have hObsCont := polarGraphObservation_continuous_of_coordinates m hNorm hCoord
  have hDom (y : ℝ) : ∃ hd : SphericalDomain m (u y),
      sphericalOperator m (u y) hd = w y-β • u y-V (u y) :=
    realAngularAction_spherical_graph (realAngularAction_of_tendsto (fun k => hW k y) (hu y) (hw y))
  have hObsLim (y : ℝ) : sphericalPolarSeries m (u y) = polarGraphObservation m (g y) := by
    obtain ⟨hd,he⟩ := hDom y
    exact (polarGraphObservation_hasSum m (u y) hd).tsum_eq.trans (by simp only [g,he])
  have hPhase : Continuous (fun y => (kerrRadialFactor M (m:ℝ) (ω:ℂ) y)⁻¹) :=
    (continuous_iff_continuousAt.mpr fun y =>
      (kerrRadialFactor_deriv M (m:ℝ) (ω:ℂ) y).continuousAt).inv₀ fun _ => exp_ne_zero _
  refine ⟨n₀,hSmall,u,(hPhase.smul hObsCont).congr (fun y => ?_),?_⟩
  · change (kerrRadialFactor M (m:ℝ) (ω:ℂ) y)⁻¹ • polarGraphObservation m (g y) =
      exteriorPolarProfile M m (ω:ℂ) y (u y)
    rw [exteriorPolarProfile,hObsLim]
  · intro y
    have ht : Tendsto (fun k => U k y+(W k y-β • U k y-V (U k y))) atTop (𝓝 (g y)) :=
      (hu y).add (((hw y).sub ((hu y).const_smul β)).sub (V.continuous.continuousAt.tendsto.comp (hu y)))
    have hObs (k : ℕ) : sphericalPolarSeries m (U k y) =
        polarGraphObservation m (U k y+(W k y-β • U k y-V (U k y))) := by
      obtain ⟨hd,he⟩ := realAngularAction_spherical_graph (hW k y)
      exact (polarGraphObservation_hasSum m (U k y) hd).tsum_eq.trans (by rw [he])
    have hP' : Tendsto (fun k => exteriorPolarProfile M m (ω:ℂ) y (U k y)) atTop
        (𝓝 (exteriorPolarProfile M m (ω:ℂ) y (u y))) := by
      simp only [exteriorPolarProfile,hObs,hObsLim]
      exact ((polarGraphObservation m).continuous.continuousAt.tendsto.comp ht).const_smul _
    refine ⟨(hDom y).choose,hu y,hP',?_⟩
    intro δ hδ hy
    apply le_of_tendsto (hP'.norm.const_mul (M+Real.exp y))
    exact Eventually.of_forall fun k => hExt m (n₀+k) hω hκ (hSmall k) hJ₂ h₁ h₂ hδ y hy

/-- Pointwise angular convergence and the weighted bound of the real exterior response. -/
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
  obtain ⟨C,hC,hLim⟩ := h.cumulativeFrequencyResponse_real_exterior_limit_continuous hM
  refine ⟨C,hC,?_⟩
  intro m ω hω hκ J₁ J₂ L hInt h₁ h₂
  obtain ⟨n₀,hSmall,U,_,hU⟩ := hLim m hω hκ hInt h₁ h₂
  exact ⟨n₀,hSmall,U,hU⟩
end
end ExtremalKerr
