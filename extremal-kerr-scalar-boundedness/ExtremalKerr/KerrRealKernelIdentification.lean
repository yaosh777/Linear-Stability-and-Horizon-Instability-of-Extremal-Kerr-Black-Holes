import ExtremalKerr.KerrFrequencySource
import ExtremalKerr.KerrModeSource
import ExtremalKerr.KerrContourGreenCenter
import ExtremalKerr.KerrWeightedRealGreen

/-! The kernel at a real spectral pair uses the same normalized states as
the separated real-frequency estimate. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Endpoint MeasureTheory
open scoped InnerProductSpace

/-- The Volterra normalization determines the entire outgoing state. -/
theorem LogEnd.state_eq {s : ℝ} {q : ℂ → ℂ} {k b c lam : ℂ}
    (hs : s^2 = 1) (hb : 0 ≤ b.im) (hq : Continuous q) (H G : LogEnd s q k b c lam) :
    H.state = G.state := by
  obtain ⟨f,_,hf⟩ := volterra_exists (c := c*(-I*k)) (lam := lam) (by linarith [hb])
  have hAmp : H.amplitude = G.amplitude :=
    (hf H.amplitude H.bound.fixed).trans (hf G.amplitude G.bound.fixed).symm
  obtain ⟨o,ho⟩ := strip_point hs k (cutoff k b c lam)
  have he := H.agreement ho
  rw [hAmp,← G.agreement ho] at he
  have hAll := eq_on isOpen_univ isPreconnected_univ (mem_univ o) hq
    (fun x _ => H.equation x) (fun x _ => G.equation x) he
  exact funext fun x => hAll (mem_univ x)

private theorem realEigenEnds_state_eq {M m E D : ℝ} {ζ Λ : ℂ}
    (hΛ : Λ = angularValue M m E D ζ) (hb : 0 ≤ (2*(M:ℂ)*ζ).im)
    (H : HorizonEnd M m E D ζ) (G : InfinityEnd M m E D ζ)
    (H' : SeparatedHorizonEnd M m ζ Λ) (G' : SeparatedInfinityEnd M m ζ Λ) :
    H'.state = H.state ∧ G'.state = G.state := by
  subst Λ
  have hQ := kerrSeparatedQ_eigenvalue M m E D ζ
  have hC : Continuous (kerrSeparatedQ M m ζ (angularValue M m E D ζ)) :=
    (separatedQ_hol 1 ζ (2*M*ζ) (kappa M m ζ) (angularValue M m E D ζ)).continuous
  exact ⟨H'.state_eq (by norm_num) hb hC (H.withPotential hQ.symm),
    G'.state_eq (by norm_num) hb hC (G.withPotential hQ.symm)⟩

set_option maxHeartbeats 580000 in
/-- The real weighted estimate applies to the canonical kernel in the
parameter-dependent inverse, without any new choice of normalization. -/
theorem kerrModeGreen_weighted_real {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m ω : ℝ} {ν : ℂ} {f df : ℝ → ℂ},
      Eigenfunction M m (ω:ℂ) (radialSeparation M m (ω:ℂ) ν) f df →
      ω ≠ 0 → realKappa M m ω ≠ 0 → ∀ y x : ℝ,
        (1+Real.sqrt (radialWeight |ω| (realKappa M m ω) y)+
          Real.sqrt (radialWeight |ω| (realKappa M m ω) x))*
          ‖kerrModeGreen hM m y x ((ω:ℂ),ν)‖ ≤
          C*barrierLogFactor |ω| (realKappa M m ω) (Real.sqrt ((radialSeparation M m (ω:ℂ) ν).re+1/4))^2 := by
  obtain ⟨C,hC,hBound⟩ := kerr_weighted_real_green hM
  refine ⟨C,hC,?_⟩
  intro m ω ν f df h hω hκ y x
  let p : ℂ × ℂ := ((ω:ℂ),ν)
  have hk : kappa M m (ω:ℂ) ≠ 0 := by rw [kappa_real]; exact ofReal_ne_zero.mpr hκ
  have hp : p ∈ kerrModeParameters M m := ⟨by simp [p],ofReal_ne_zero.mpr hω,hk⟩
  obtain ⟨H,G,_,hK⟩ := hBound h hω hκ
  have hb : 0 ≤ (2*(M:ℂ)*(ω:ℂ)).im := by simp
  have hEnds := realEigenEnds_state_eq h.eigenvalue hb H G
    (kerrModeHorizon hM p hp) (kerrModeInfinity hM p hp)
  have hEq : kerrModeGreen hM m y x p =
      greenKernel (fun t => (onAxis H.state t).1) (fun t => (onAxis G.state t).1)
        (wr (onAxis H.state 0).1 (onAxis H.state 0).2
          (onAxis G.state 0).1 (onAxis G.state 0).2) y x := by
    simp only [kerrModeGreen,kerrModeWronskian,parameterWronskian,logStateAt,dite_eq_left hp,
      hEnds.1,hEnds.2,onAxis,ofReal_zero]
  change _ * ‖kerrModeGreen hM m y x p‖ ≤ _
  rw [hEq]
  exact hK y x


set_option maxHeartbeats 650000 in
/-- A bounded real-axis Green kernel preserves radial integrability. -/
theorem kerrModeGreen_bdd_smul_integrable {M : ℝ} (hM : 0 < M) (m y : ℝ)
    {p : ℂ × ℂ} (hp : p ∈ kerrModeRegular hM m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {J : ℝ → E} (hJ : Integrable J) (C : ℝ)
    (hBound : ∀ x, ‖kerrModeGreen hM m y x p‖ ≤ C) :
    Integrable (fun x => kerrModeGreen hM m y x p • J x) := by
  let j : ℝ → (ℂ × ℂ) × ℝ × ℝ := fun x => (p,y,x)
  have hj : Continuous j := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hmap : MapsTo j univ (kerrModeRegular hM m ×ˢ (univ : Set (ℝ × ℝ))) :=
    fun _ _ => ⟨hp,mem_univ _⟩
  have hG := (kerrModeGreen_joint_spatial hM m).comp hj.continuousOn hmap
  change ContinuousOn (fun x => kerrModeGreen hM m y x p) (univ : Set ℝ) at hG
  exact hJ.bdd_smul C (continuousOn_univ.mp hG).aestronglyMeasurable
    (Eventually.of_forall hBound)

set_option maxHeartbeats 950000 in
/-- The real Green response in a given angular component is controlled
by the radial integral of the source in the same component. -/
theorem kerrModeResponse_real_projected_source_bound {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m ω : ℝ} {ν : ℂ} {f df : ℝ → ℂ},
      Eigenfunction M m (ω:ℂ) (radialSeparation M m (ω:ℂ) ν) f df →
      ω ≠ 0 → realKappa M m ω ≠ 0 →
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
        [IsScalarTower ℝ ℂ E] [CompleteSpace E]
        {J : ℝ → E}, Integrable J → ∀ (e : E) (y : ℝ),
        (1+Real.sqrt (radialWeight |ω| (realKappa M m ω) y))*
          ‖⟪e,kerrModeResponse hM m ((ω:ℂ),ν) J y⟫_ℂ‖ ≤
          C*barrierLogFactor |ω| (realKappa M m ω) (Real.sqrt ((radialSeparation M m (ω:ℂ) ν).re+1/4))^2*
            ∫ x, ‖⟪e,J x⟫_ℂ‖ := by
  obtain ⟨C,hC,hKernel⟩ := kerrModeGreen_weighted_real hM
  refine ⟨C,hC,?_⟩
  intro m ω ν f df hEig hω hκ E _ _ _ _ _ J hJ e y
  let A := 1+Real.sqrt (radialWeight |ω| (realKappa M m ω) y)
  let D := C*barrierLogFactor |ω| (realKappa M m ω)
    (Real.sqrt ((radialSeparation M m (ω:ℂ) ν).re+1/4))^2
  let G := fun x => kerrModeGreen hM m y x ((ω:ℂ),ν)
  let T := innerSL ℂ e
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hk : kappa M m (ω:ℂ) ≠ 0 := by rw [kappa_real]; exact ofReal_ne_zero.mpr hκ
  have hPar : ((ω:ℂ),ν) ∈ kerrModeParameters M m := ⟨by simp,ofReal_ne_zero.mpr hω,hk⟩
  have hp : ((ω:ℂ),ν) ∈ kerrModeRegular hM m :=
    kerrModeRegular_of_eigenfunction hM m hPar hEig
  have hB (x : ℝ) : A*‖G x‖ ≤ D := by
    have hX : A ≤ A+Real.sqrt (radialWeight |ω| (realKappa M m ω) x) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_right hX (norm_nonneg (G x))).trans
      (hKernel hEig hω hκ y x)
  have hGJ : Integrable (fun x => G x • J x) :=
    kerrModeGreen_bdd_smul_integrable hM m y hp hJ D
      (fun x => (le_mul_of_one_le_left (norm_nonneg (G x)) hA).trans (hB x))
  have hProjection : T (∫ x, G x • J x) = ∫ x, G x • T (J x) := by
    rw [← T.integral_comp_comm hGJ]
    simp only [map_smul]
  have hPoint (x : ℝ) : ‖(A:ℂ) • (G x • T (J x))‖ ≤ D*‖T (J x)‖ := by
    rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hA₀,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have hInt := norm_integral_le_of_norm_le ((T.integrable_comp hJ).norm.const_mul D)
    (Eventually.of_forall hPoint)
  rw [integral_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hA₀,integral_const_mul] at hInt
  change A*‖T (∫ x, G x • J x)‖ ≤ D*∫ x, ‖T (J x)‖
  rw [hProjection]
  exact hInt

/-- The logarithmic threshold factor bounds each unit angular coefficient
of the real Green response to an integrable source. -/
theorem kerrModeResponse_real_coefficient_bound {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m ω : ℝ} {ν : ℂ} {f df : ℝ → ℂ},
      Eigenfunction M m (ω:ℂ) (radialSeparation M m (ω:ℂ) ν) f df →
      ω ≠ 0 → realKappa M m ω ≠ 0 →
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
        [IsScalarTower ℝ ℂ E] [CompleteSpace E]
        {J : ℝ → E}, Integrable J → ∀ e : E, ‖e‖ = 1 → ∀ y,
        (1+Real.sqrt (radialWeight |ω| (realKappa M m ω) y))*
          ‖⟪e,kerrModeResponse hM m ((ω:ℂ),ν) J y⟫_ℂ‖ ≤
          C*barrierLogFactor |ω| (realKappa M m ω) (Real.sqrt ((radialSeparation M m (ω:ℂ) ν).re+1/4))^2*
            ∫ x, ‖J x‖ := by
  obtain ⟨C,hC,hProjected⟩ := kerrModeResponse_real_projected_source_bound hM
  refine ⟨C,hC,?_⟩
  intro m ω ν f df hEig hω hκ E _ _ _ _ _ J hJ e he y
  have hI : (∫ x, ‖⟪e,J x⟫_ℂ‖) ≤ ∫ x, ‖J x‖ := by
    apply integral_mono_ae ((innerSL ℂ e).integrable_comp hJ).norm hJ.norm
    exact Eventually.of_forall fun x => by
      change ‖⟪e,J x⟫_ℂ‖ ≤ ‖J x‖
      calc
        _ ≤ ‖e‖*‖J x‖ := norm_inner_le_norm (𝕜 := ℂ) e (J x)
        _ = _ := by rw [he,one_mul]
  exact (hProjected hEig hω hκ hJ e y).trans
    (mul_le_mul_of_nonneg_left hI (by positivity))

end
end ExtremalKerr.Radial.Entire

namespace ExtremalKerr
noncomputable section
open Complex MeasureTheory AngularSpectral Radial.Entire Chart
open scoped InnerProductSpace
attribute [local instance] positivePeriod

local instance realKernelNormedSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance realKernelScalarTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

/-- The coefficients of the separated real response to the actual switched
source satisfy the weighted logarithmic bound. -/
theorem CauchyEstimates.realFrequency_modal_coefficient_bound
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) {ω : ℝ} {ν : ℂ} {f df : ℝ → ℂ},
      Radial.Eigenfunction M (m:ℝ) (ω:ℂ) (radialSeparation M (m:ℝ) (ω:ℂ) ν) f df →
      ω ≠ 0 → realKappa M (m:ℝ) ω ≠ 0 →
      ∀ e : AngularCoefficients, ‖e‖ = 1 → ∀ y,
        let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
        (1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y))*
          ‖⟪e,kerrModeResponse hM (m:ℝ) ((ω:ℂ),ν) L y⟫_ℂ‖ ≤
          C*barrierLogFactor |ω| (realKappa M (m:ℝ) ω)
            (Real.sqrt ((radialSeparation M (m:ℝ) (ω:ℂ) ν).re+1/4))^2*
              ∫ x, ‖L x‖ := by
  obtain ⟨C,hC,hBound⟩ := kerrModeResponse_real_coefficient_bound hM
  refine ⟨C,hC,?_⟩
  intro m ω ν f df hEig hω hκ e he y
  exact hBound hEig hω hκ (h.logarithmicFrequencySource_real_integrable hM m ω) e he y

end
end ExtremalKerr
