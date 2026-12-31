import ExtremalKerr.AngularOrthonormalSum
import ExtremalKerr.KerrRealModalResponse
import ExtremalKerr.KerrRealKernelIdentification
import ExtremalKerr.KerrPolarExterior
import ExtremalKerr.KerrExteriorThresholds

/-! A real-frequency angular sum bound with constants independent of the spectral cutoff. -/

namespace ExtremalKerr
noncomputable section
open Complex Set MeasureTheory AngularSpectral Radial.Entire Chart
open scoped BigOperators InnerProductSpace
attribute [local instance] positivePeriod

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

/-- A positive shift for the physical Kerr angular operator at real frequency. -/
def realAngularShift (M : ℝ) (m : ℤ) (ω : ℝ) : ℝ :=
  1+M^2*ω^2+2*M*|(m:ℝ)*ω|

/-- The graph of the shifted angular operator in spherical coordinates. -/
def realAngularAction (M : ℝ) (m : ℤ) (ω : ℝ) (u v : AngularCoefficients) : Prop :=
  ∃ h : SphericalDomain m u,
    (realAngularShift M m ω:ℂ) • u + sphericalOperator m u h +
      kerrModePotential M m (ω:ℂ) u = v

theorem realAngularAction_pair {M : ℝ} {m : ℤ} {ω ρ : ℝ}
    {e u v : AngularCoefficients} (he : realAngularAction M m ω e ((ρ:ℂ) • e))
    (hu : realAngularAction M m ω u v) :
    ⟪e,v⟫_ℂ = (ρ:ℂ)*⟪e,u⟫_ℂ := by
  obtain ⟨hDe,hE⟩ := he
  obtain ⟨hDu,hU⟩ := hu
  have hSym : ⟪kerrModePotential M m (ω:ℂ) e,u⟫_ℂ =
      ⟪e,kerrModePotential M m (ω:ℂ) u⟫_ℂ := kerrModePotential_real_symmetric M m ω e u
  rw [← hU,inner_add_right,inner_add_right,inner_smul_right,
    ← sphericalOperator_inner_symm m e u hDe hDu,← hSym,← conj_ofReal,
    ← inner_smul_left,← inner_add_left,← inner_add_left,hE,inner_smul_left,conj_ofReal]

/-- Separate the logarithmic growth in the radial separation value from
the two real frequency thresholds. -/
theorem realMode_log_factor_le (M : ℝ) (m : ℤ) (ω : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    barrierLogFactor |ω| (realKappa M (m:ℝ) ω) μ ≤
      (1+Real.log (1+μ))*realFrequencyLog M m ω := by
  let t := (Real.sqrt (|ω| * |realKappa M (m:ℝ) ω|))⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hlog : Real.log (1+μ*t) ≤ Real.log (1+μ) + Real.log (1+t) := by
    rw [← Real.log_mul (by positivity : 1+μ ≠ 0) (by positivity : 1+t ≠ 0)]
    exact Real.log_le_log (by positivity) (by nlinarith [mul_nonneg hμ ht])
  have hlogProduct : 0 ≤ Real.log (1+μ)*Real.log (1+t) :=
    mul_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  change 1+Real.log (1+μ / (Real.sqrt (|ω| * |realKappa M (m:ℝ) ω|))) ≤
    (1+Real.log (1+μ))*(1+Real.log (1+t))
  rw [div_eq_mul_inv]
  change 1+Real.log (1+μ*t) ≤ _
  nlinarith only [hlog,hlogProduct]

private theorem realMode_log_sq_le {M : ℝ} (hM : 0 < M) {m : ℤ} {ω l : ℝ}
    {f df : ℝ → ℂ}
    (hEig : Radial.Eigenfunction M (m:ℝ) (ω:ℂ)
      (radialSeparation M (m:ℝ) (ω:ℂ) (l:ℂ)) f df) :
    let ρ := realAngularShift M m ω+l
    let μ := Real.sqrt ((radialSeparation M (m:ℝ) (ω:ℂ) (l:ℂ)).re+1/4)
    1 ≤ ρ ∧
      barrierLogFactor |ω| (realKappa M (m:ℝ) ω) μ ^ 2 ≤
        4*ρ*realFrequencyLog M m ω ^ 2 := by
  dsimp only
  let ρ := realAngularShift M m ω+l
  let Λ := (radialSeparation M (m:ℝ) (ω:ℂ) (l:ℂ)).re
  let μ := Real.sqrt (Λ+1/4)
  let t := Real.sqrt (|ω| * |realKappa M (m:ℝ) ω|)
  let L := realFrequencyLog M m ω
  have hΛ : Λ = l+M^2*ω^2-2*M*((m:ℝ)*ω) := by
    simp [Λ,radialSeparation,pow_two,Complex.mul_re,Complex.mul_im]
    ring
  have hΛ₀ : 0 ≤ Λ := hEig.real_separation_nonneg
  have hμ₀ : 0 ≤ μ := Real.sqrt_nonneg _
  have hμ₂ : μ^2 = Λ+1/4 := Real.sq_sqrt (by linarith)
  have hρΛ : 1+Λ ≤ ρ := by
    dsimp [ρ,realAngularShift]
    rw [hΛ]
    nlinarith [mul_nonneg (show 0 ≤ 2*M by positivity)
      (show 0 ≤ |(m:ℝ)*ω| + (m:ℝ)*ω by linarith [neg_abs_le ((m:ℝ)*ω)])]
  have hρ : 1 ≤ ρ := by linarith
  have ht : 0 ≤ t⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right ht))
  have hlogμ : Real.log (1+μ) ≤ μ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+μ by positivity)]
  have hD : 1+Real.log (1+μ/t) ≤ (1+μ)*L :=
    (realMode_log_factor_le M m ω hμ₀).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hlogμ) (zero_le_one.trans hL))
  have hD₀ : 0 ≤ 1+Real.log (1+μ/t) := by
    have h : 0 ≤ Real.log (1+μ/t) :=
      Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hμ₀ (Real.sqrt_nonneg _)))
    linarith
  change 1 ≤ ρ ∧ (1+Real.log (1+μ/t))^2 ≤ 4*ρ*L^2
  refine ⟨hρ,(pow_le_pow_left₀ hD₀ hD 2).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (μ-1)]) (sq_nonneg _)

theorem realAngularAction_sum {M : ℝ} {m : ℤ} {ω : ℝ} {ι : Type*} [Fintype ι]
    {e : ι → AngularCoefficients} {ρ : ι → ℝ}
    (he : ∀ i, realAngularAction M m ω (e i) ((ρ i:ℂ) • e i)) (a : ι → ℂ) :
    realAngularAction M m ω (∑ i, a i • e i) (∑ i, ((ρ i:ℂ)*a i) • e i) := by
  choose hD hA using he
  have hTerm (i : ι) : ∃ h : SphericalDomain m (a i • e i),
      sphericalOperator m (a i • e i) h = a i • sphericalOperator m (e i) (hD i) := by
    have heq (j : ℕ) : (sphericalValue m j:ℂ)*(a i • e i) j =
        (a i • sphericalOperator m (e i) (hD i)) j := by
      change _ * (a i * e i j) = a i * ((sphericalValue m j:ℂ)*e i j)
      rw [mul_left_comm]
    refine ⟨?_,lp.ext (funext heq)⟩
    unfold SphericalDomain
    rw [funext heq]
    exact lp.memℓp _
  obtain ⟨hS,hSum⟩ := sphericalOperator_finset_sum Finset.univ (fun i _ => hTerm i)
  refine ⟨hS,?_⟩
  rw [hSum,Finset.smul_sum,map_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hComm : (realAngularShift M m ω:ℂ) • (a i • e i) =
      a i • ((realAngularShift M m ω:ℂ) • e i) := by
    rw [smul_smul,smul_smul,mul_comm]
  rw [hComm,map_smul,← smul_add,← smul_add,hA i,smul_smul,mul_comm]

set_option maxHeartbeats 900000 in
private theorem realMode_sum_bound {M : ℝ} (hM : 0 < M) (m : ℤ) {ω : ℝ}
    (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hKernel : ∀ {l : ℝ} {f df}, Radial.Eigenfunction M (m:ℝ) (ω:ℂ)
      (radialSeparation M (m:ℝ) (ω:ℂ) (l:ℂ)) f df → ∀ y x : ℝ,
      (1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y))*
        ‖kerrModeGreen hM (m:ℝ) y x ((ω:ℂ),(l:ℂ))‖ ≤ C*(realAngularShift M m ω+l))
    {ι : Type*} [Fintype ι] {e : ι → AngularCoefficients} (he : Orthonormal ℂ e)
    (l : ι → ℝ) (hAct : ∀ i, realAngularAction M m ω (e i)
      ((↑(realAngularShift M m ω+l i):ℂ) • e i))
    (hEig : ∀ i, ∃ f df, Radial.Eigenfunction M (m:ℝ) (ω:ℂ)
      (radialSeparation M (m:ℝ) (ω:ℂ) (l i:ℂ)) f df)
    {J J₁ J₂ : ℝ → AngularCoefficients} (hJ : Integrable J) (hJ₂ : Integrable J₂)
    (h₁ : ∀ x, realAngularAction M m ω (J x) (J₁ x))
    (h₂ : ∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) (y : ℝ) :
    let U := ∑ i, ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(l i:ℂ)) J y⟫_ℂ • e i
    ∃ W : AngularCoefficients, realAngularAction M m ω U W ∧ ‖U‖ ≤ ‖W‖ ∧
      (1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y))*‖W‖ ≤
        C*∫ x, ‖J₂ x‖ := by
  classical
  let R := 1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y)
  have hR₁ : 1 ≤ R := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hR : 0 ≤ R := zero_le_one.trans hR₁
  let ρ := fun i => realAngularShift M m ω+l i
  have hAct' (i : ι) : realAngularAction M m ω (e i) ((ρ i:ℂ) • e i) := hAct i
  have hρ (i : ι) : 1 ≤ ρ i := by
    obtain ⟨f,df,h⟩ := hEig i
    exact (realMode_log_sq_le hM h).1
  let a := fun i => ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(l i:ℂ)) J y⟫_ℂ
  let W := ∑ i, ((ρ i:ℂ)*a i) • e i
  refine ⟨W,realAngularAction_sum hAct' a,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (norm_nonneg _)
    change ‖∑ i, a i • e i‖^2 ≤ ‖∑ i, ((ρ i:ℂ)*a i) • e i‖^2
    rw [orthonormal_sum_norm_sq he,orthonormal_sum_norm_sq he]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (hρ i))]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (hρ i)) _
  · let G := fun i x => kerrModeGreen hM (m:ℝ) y x ((ω:ℂ),(l i:ℂ))
    let g := fun i x => G i x • J x
    let A : ι → CoefficientEnd := fun i =>
      ((R:ℂ)*(ρ i:ℂ)) • (innerSL ℂ (e i)).smulRight (e i)
    have hA (i : ι) (u : AngularCoefficients) :
        A i u = (((R:ℂ)*(ρ i:ℂ))*⟪e i,u⟫_ℂ) • e i := by
      change ((R:ℂ)*(ρ i:ℂ)) • (⟪e i,u⟫_ℂ • e i) = _
      rw [smul_smul]
    have hg (i : ι) : Integrable (g i) := by
      obtain ⟨f,df,h⟩ := hEig i
      have hp : ((ω:ℂ),(l i:ℂ)) ∈ kerrModeRegular hM (m:ℝ) :=
        kerrModeRegular_of_eigenfunction hM (m:ℝ) (kerrModeParameters_real_noncritical hω hκ) h
      refine kerrModeGreen_bdd_smul_integrable hM (m:ℝ) y hp hJ (C*ρ i) ?_
      intro x
      exact (le_mul_of_one_le_left (norm_nonneg (G i x)) hR₁).trans (hKernel h y x)
    have hSum : (∫ x, ∑ i, A i (g i x)) = (R:ℂ) • W := by
      rw [integral_finsetSum _ (fun i _ => (A i).integrable_comp (hg i))]
      change (∑ i, ∫ x, A i (g i x)) = (R:ℂ) • (∑ i, ((ρ i:ℂ)*a i) • e i)
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(A i).integral_comp_comm (hg i),hA,smul_smul,mul_assoc]
      rfl
    have hPt (x : ℝ) : ‖∑ i, A i (g i x)‖ ≤ C*‖J₂ x‖ := by
      simp only [hA]
      apply orthonormal_sum_norm_le he hC (J₂ x)
      intro i
      obtain ⟨f,df,h⟩ := hEig i
      have hρ₀ : 0 ≤ ρ i := zero_le_one.trans (hρ i)
      have hk : R*‖G i x‖ ≤ C*ρ i := hKernel h y x
      have hPair := realAngularAction_pair (hAct' i) (h₂ x)
      rw [realAngularAction_pair (hAct' i) (h₁ x)] at hPair
      have hPairNorm : ‖⟪e i,J₂ x⟫_ℂ‖ = ρ i*(ρ i*‖⟪e i,J x⟫_ℂ‖) := by
        rw [hPair,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ₀]
      change ‖((R:ℂ)*(ρ i:ℂ))*⟪e i,G i x • J x⟫_ℂ‖ ≤ _
      simp only [inner_smul_right,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hR,Real.norm_of_nonneg hρ₀,hPairNorm]
      calc
        _ = (R*‖G i x‖)*(ρ i*‖⟪e i,J x⟫_ℂ‖) := by ring
        _ ≤ (C*ρ i)*(ρ i*‖⟪e i,J x⟫_ℂ‖) :=
          mul_le_mul_of_nonneg_right hk (mul_nonneg hρ₀ (norm_nonneg _))
        _ = _ := by ring
    have hb := norm_integral_le_of_norm_le (hJ₂.norm.const_mul C) (Filter.Eventually.of_forall hPt)
    rw [hSum,norm_smul,Complex.norm_real,Real.norm_of_nonneg hR,integral_const_mul] at hb
    exact hb

set_option maxHeartbeats 900000 in
/-- Uniform control of the real response in the graph of the shifted angular operator. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_shifted_bound
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (n : ℕ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0)
      (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
      {J₁ J₂ : ℝ → AngularCoefficients},
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      Integrable J₂ → (∀ x, realAngularAction M m ω (L x) (J₁ x)) →
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) → ∀ y,
        let U := kerrRealCumulativeResponse hM m n ω hω hκ hSmall L y
        ∃ W, realAngularAction M m ω U W ∧ ‖U‖ ≤ ‖W‖ ∧
          (1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y))*‖W‖ ≤
            C*(realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖ := by
  classical
  obtain ⟨C,hC,hKernel⟩ := kerrModeGreen_weighted_real hM
  refine ⟨4*C,by positivity,?_⟩
  intro m n ω hω hκ hSmall J₁ J₂ L hJ₂ h₁ h₂ y U
  obtain ⟨es,ls,hEig,hDom,hOrth,hSum⟩ :=
    h.cumulativeFrequencyResponse_real_modal_graph_sum hM m n hω hκ hSmall
  let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
    (kerrModeParameters_real_noncritical hω hκ) n hSmall)
  let d (c : ↥N.centers) := Module.finrank ℂ (LinearMap.range
    (normalizedCircle (angularResolvent m (kerrModePotential M m (ω:ℂ))) c.val (N.radius c.val)).toLinearMap)
  let ι := Sigma (fun c : ↥N.centers => Fin (d c))
  let e := fun i : ι => (es i.1 i.2 : AngularCoefficients)
  let l := fun i : ι => ls i.1 i.2
  have hAct (i : ι) : realAngularAction M m ω (e i)
      ((↑(realAngularShift M m ω+l i):ℂ) • e i) := by
    obtain ⟨hD,hA⟩ := hDom i.1 i.2
    refine ⟨hD,?_⟩
    change (realAngularShift M m ω:ℂ) • e i + sphericalOperator m (es i.1 i.2) hD +
      kerrModePotential M m (ω:ℂ) (es i.1 i.2) = _
    rw [add_assoc,hA,Complex.ofReal_add,add_smul]
  let D := 4*C*(realFrequencyLog M m ω)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK {l₀ : ℝ} {f df : ℝ → ℂ} (hE : Radial.Eigenfunction M (m:ℝ) (ω:ℂ)
      (radialSeparation M (m:ℝ) (ω:ℂ) (l₀:ℂ)) f df) (y x : ℝ) :
      (1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y))*
        ‖kerrModeGreen hM (m:ℝ) y x ((ω:ℂ),(l₀:ℂ))‖ ≤ D*(realAngularShift M m ω+l₀) := by
    refine ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (norm_nonneg _)).trans
      (hKernel hE hω hκ y x)).trans ?_
    refine (mul_le_mul_of_nonneg_left (realMode_log_sq_le hM hE).2 hC.le).trans_eq ?_
    dsimp [D]
    ring
  obtain ⟨W,hW,hUW,hBW⟩ := realMode_sum_bound hM m hω hκ hD hK hOrth l hAct
    (fun i => (hEig i.1 i.2).2) (h.logarithmicFrequencySource_real_integrable hM m ω) hJ₂ h₁ h₂ y
  have hU : U = ∑ i, ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(l i:ℂ)) L y⟫_ℂ • e i := by
    rw [Fintype.sum_sigma]
    exact hSum y
  rw [← hU] at hW hUW
  exact ⟨W,hW,hUW,hBW⟩

set_option maxHeartbeats 900000 in
/-- The real cumulative response obeys an estimate in the polar supremum
norm uniform in the angular cutoff. The source lies in the integrable
graph of the square of the shifted angular operator. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_angular_bound
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (n : ℕ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0)
      (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
      {J₁ J₂ : ℝ → AngularCoefficients},
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      Integrable J₂ → (∀ x, realAngularAction M m ω (L x) (J₁ x)) →
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) → ∀ y,
        let U := kerrRealCumulativeResponse hM m n ω hω hκ hSmall L y
        (1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y))*
          ‖sphericalPolarSeries m U‖ ≤
        C*‖polarGraphObservation m‖*(realAngularShift M m ω+M^2*ω^2)*
          (realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖ := by
  obtain ⟨C,hC,hShift⟩ := h.cumulativeFrequencyResponse_real_shifted_bound hM
  refine ⟨C,hC,?_⟩
  intro m n ω hω hκ hSmall J₁ J₂ L hJ₂ h₁ h₂ y U
  obtain ⟨W,hW,hUW,hBW⟩ := hShift m n hω hκ hSmall hJ₂ h₁ h₂ y
  let D := C*(realFrequencyLog M m ω)^2
  let β := realAngularShift M m ω
  let V := kerrModePotential M m (ω:ℂ)
  have hβ : 1 ≤ β := by
    dsimp [β,realAngularShift]
    linarith [show 0 ≤ M^2*ω^2 by positivity, show 0 ≤ 2*M*|(m:ℝ)*ω| by positivity]
  have hV : ‖V‖ ≤ M^2*ω^2 := by
    change ‖kerrAngularPerturbation M (coefficientCosineSquared m) (ω:ℂ)‖ ≤ _
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      kerrAngularPerturbation_physical_norm M m (ω:ℂ)
  obtain ⟨hDomU,hWU⟩ := hW
  have hId : U+sphericalOperator m U hDomU = W-((β-1:ℝ):ℂ) • U-V U := by
    rw [← hWU,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    abel
  have hGraph : ‖U+sphericalOperator m U hDomU‖ ≤ (β+M^2*ω^2)*‖W‖ := by
    rw [hId]
    calc
      _ ≤ ‖W‖+‖((β-1:ℝ):ℂ) • U‖+‖V U‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖W‖+(β-1)*‖W‖+(M^2*ω^2)*‖W‖ := by
        rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hβ)]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hUW (sub_nonneg.mpr hβ)))
          ((V.le_opNorm U).trans (mul_le_mul hV hUW (norm_nonneg _) (by positivity)))
      _ = _ := by ring
  let R := 1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hObs : sphericalPolarSeries m U = polarGraphObservation m (U+sphericalOperator m U hDomU) :=
    (polarGraphObservation_hasSum m U hDomU).tsum_eq
  rw [hObs]
  calc
    _ ≤ R*(‖polarGraphObservation m‖*((β+M^2*ω^2)*‖W‖)) :=
      mul_le_mul_of_nonneg_left (((polarGraphObservation m).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hGraph (norm_nonneg _))) hR
    _ = (‖polarGraphObservation m‖*(β+M^2*ω^2))*(R*‖W‖) := by ring
    _ ≤ (‖polarGraphObservation m‖*(β+M^2*ω^2))*(D*∫ x, ‖J₂ x‖) :=
      mul_le_mul_of_nonneg_left hBW (mul_nonneg (norm_nonneg _)
        (add_nonneg (zero_le_one.trans hβ) (by positivity)))
    _ = _ := by dsimp [D,β]; ring

set_option maxHeartbeats 650000 in
/-- On each exterior region `r ≥ M + δ`, the physical polar response is
weighted by (r) with the same angular-cutoff-independent bound. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_exterior_angular_bound
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (n : ℕ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0)
      (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
      {J₁ J₂ : ℝ → AngularCoefficients},
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      Integrable J₂ → (∀ x, realAngularAction M m ω (L x) (J₁ x)) →
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) →
      ∀ {δ : ℝ}, 0 < δ → ∀ y, δ ≤ Real.exp y →
        let U := kerrRealCumulativeResponse hM m n ω hω hκ hSmall L y
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y U‖ ≤
        (1+M/δ)*(Real.sqrt |ω|)⁻¹*
          (C*‖polarGraphObservation m‖*(realAngularShift M m ω+M^2*ω^2)*
            (realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖) := by
  obtain ⟨C,hC,hB⟩ := h.cumulativeFrequencyResponse_real_angular_bound hM
  refine ⟨C,hC,?_⟩
  intro m n ω hω hκ hSmall J₁ J₂ L hJ₂ h₁ h₂ δ hδ y hy U
  have hR : ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) y‖ = Real.exp (y/2) := by
    have hW := kerrRadialFactor_weighted_norm hM (m:ℝ) (ω:ℂ) y
    simp only [Complex.ofReal_im,kerrAxisWeight,mul_zero,zero_mul,neg_zero,zero_add,
      Real.exp_zero,mul_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (add_pos hM (Real.exp_pos y)).le] at hW
    exact mul_left_cancel₀ (add_pos hM (Real.exp_pos y)).ne' hW
  have hs : 0 < Real.sqrt |ω| := Real.sqrt_pos.2 (abs_pos.2 hω)
  have he := Real.exp_pos (y/2)
  have hS : Real.sqrt |ω| * Real.exp (y/2) ≤
      1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y) := by
    have hExp : Real.sqrt (Real.exp y) = Real.exp (y/2) := by
      rw [← Real.sqrt_sq he.le, pow_two,← Real.exp_add,show y/2+y/2 = y by ring]
    have hLe := Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (show 0 ≤ |realKappa M (m:ℝ) ω| * Real.exp (-y) by positivity) :
      |ω| * Real.exp y ≤ Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y)
    rw [Real.sqrt_mul (abs_nonneg _),hExp] at hLe
    exact hLe.trans (le_add_of_nonneg_left zero_le_one)
  have hRad : (M+Real.exp y)*(Real.exp (y/2))⁻¹ ≤ (1+M/δ)*Real.exp (y/2) := by
    have hExp : Real.exp y = Real.exp (y/2)*Real.exp (y/2) := by
      rw [← Real.exp_add,show y/2+y/2 = y by ring]
    rw [← div_eq_mul_inv,div_le_iff₀ he]
    have hMy : M ≤ M/δ*Real.exp y := by
      exact ((div_mul_cancel₀ M hδ.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hy (div_nonneg hM.le hδ.le)))
    calc
      _ ≤ (1+M/δ)*Real.exp y := by linarith
      _ = _ := by rw [hExp]; ring
  have hU := hB m n hω hκ hSmall hJ₂ h₁ h₂ y
  have hD : Real.exp (y/2)*‖sphericalPolarSeries m U‖ ≤
      (Real.sqrt |ω|)⁻¹*(C*‖polarGraphObservation m‖*(realAngularShift M m ω+M^2*ω^2)*
        (realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖) := by
    rw [mul_comm ((Real.sqrt |ω|)⁻¹),← div_eq_mul_inv,le_div_iff₀ hs]
    rw [mul_comm _ (Real.sqrt |ω|),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hS (norm_nonneg _)).trans hU
  rw [exteriorPolarProfile,norm_smul,norm_inv,hR,← mul_assoc]
  calc
    _ ≤ ((1+M/δ)*Real.exp (y/2))*‖sphericalPolarSeries m U‖ :=
      mul_le_mul_of_nonneg_right hRad (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc,mul_assoc (1+M/δ)]
      exact mul_le_mul_of_nonneg_left hD (by positivity)

end
end ExtremalKerr
