import ExtremalKerr.SymmetricGalerkin

/-! Projection of initial data in the Galerkin mass norm. -/

namespace ExtremalKerr.GalerkinBasis
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure StationarySymmetricSystem
open scoped ContDiff

variable {E ι J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype J] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ : Measure E) [IsAddHaarMeasure μ]
variable (B : GalerkinBasis E ι κ) (c : StationarySymmetricSystem E ι J)

omit [Fintype J] [FiniteDimensional ℝ E] in
private theorem massPair_integrable {v u : E → ι → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (fun x => v x i)) (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i))
    (hcv : ∀ i, HasCompactSupport (fun x => v x i)) :
    Integrable (fun x => matrixPair (c.mass x) (v x) (u x)) μ := by
  apply (matrixPair_continuous (fun i j => (c.mass_smooth i j).continuous)
    (fun i => (hv i).continuous) (fun i => (hu i).continuous)).integrable_of_hasCompactSupport
  unfold matrixPair
  apply compactSupport_finsetSum
  intro i _
  apply compactSupport_finsetSum
  intro j _
  exact ((hcv i).mul_right (f' := fun x => c.mass x i j)).mul_right

/-- The coefficients of the initial mass-orthogonal projection. -/
def initialProjection (u : E → ι → ℝ) : κ → ℝ :=
  (trialMass μ c B)⁻¹ *ᵥ (fun k =>
    ∫ x, matrixPair (c.mass x) (B.basis k x) (u x) ∂μ)

omit [Fintype J] [FiniteDimensional ℝ E] in
/-- Mass pairings against trial fields are preserved by the initial projection. -/
theorem initialProjection_orthogonal {u : E → ι → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i)) (a : κ → ℝ) :
    (∫ x, matrixPair (c.mass x) (B.synth a x) (B.synth (initialProjection μ B c u) x) ∂μ) =
      ∫ x, matrixPair (c.mass x) (B.synth a x) (u x) ∂μ := by
  classical
  let G := trialMass μ c B
  have hG : IsUnit G.det := (isUnit_iff_isUnit_det G).mp (trialMass_posDef μ c B).isUnit
  rw [← trialMass_pair μ c B,initialProjection,mulVec_mulVec,mul_nonsing_inv _ hG,one_mulVec,dotProduct]
  have he (x : E) : matrixPair (c.mass x) (B.synth a x) (u x) =
      ∑ k, a k*matrixPair (c.mass x) (B.basis k x) (u x) := by
    have h : B.synth a x = ∑ k, a k • B.basis k x := by
      funext i
      simp only [synth_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [h]
    simp only [matrixPair_eq_toLinearMap,LinearMap.map_sum₂,LinearMap.map_smul₂,smul_eq_mul]
  simp_rw [he]
  rw [integral_finsetSum _ fun k _ => (massPair_integrable μ c (B.smooth k) hu (B.compact k)).const_mul _]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul ..).symm

omit [Fintype J] [FiniteDimensional ℝ E] in
/-- The energy of the initial projection is bounded by the energy of
the original smooth datum. -/
theorem initialProjection_energy_le {u : E → ι → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i)) (hcu : ∀ i, HasCompactSupport (fun x => u x i)) :
    (∫ x, c.massDensity (B.synth (initialProjection μ B c u)) x ∂μ) ≤
      ∫ x, c.massDensity u x ∂μ := by
  classical
  let a := initialProjection μ B c u
  let v := B.synth a
  let g := u-v
  have hv := B.smooth_synth a
  have hcv := B.compact_synth a
  have he (x : E) : c.massDensity g x =
      (c.massDensity u x+c.massDensity v x)-
        2*matrixPair (c.mass x) (v x) (u x) := by
    have hs := matrixPair_symm (c.mass_symm x) (u x) (v x)
    change matrixPair (c.mass x) (u x-v x) (u x-v x) = _
    simp only [massDensity,matrixPair_eq_toLinearMap] at hs ⊢
    simp only [map_sub,LinearMap.sub_apply,two_mul]
    rw [hs]
    ring
  have h₀ : 0 ≤ ∫ x, c.massDensity g x ∂μ :=
    integral_nonneg fun x => by
      by_cases hx : g x = 0
      · unfold massDensity
        rw [hx]
        simp [matrixPair]
      · exact (c.mass_pos x _ hx).le
  have hi : Integrable (fun x => matrixPair (c.mass x) (v x) (u x)) μ :=
    massPair_integrable μ c hv hu hcv
  have hvI : Integrable (c.massDensity v) μ := massDensity_integrable μ c hv hcv
  have huI := massDensity_integrable μ c hu hcu
  have hsum : Integrable (fun x => c.massDensity u x+c.massDensity v x) μ := huI.add hvI
  have hz : Integrable (fun x => 2*matrixPair (c.mass x) (v x) (u x)) μ := hi.const_mul _
  simp_rw [he] at h₀
  rw [integral_sub hsum hz,integral_add huI hvI,integral_const_mul] at h₀
  have hproj : (∫ x, c.massDensity v x ∂μ) = ∫ x, matrixPair (c.mass x) (v x) (u x) ∂μ :=
    initialProjection_orthogonal μ B c hu a
  rw [← hproj] at h₀
  change 0 ≤ (∫ x, c.massDensity u x ∂μ)+(∫ x, c.massDensity v x ∂μ)-
    2*(∫ x, c.massDensity v x ∂μ) at h₀
  linarith only [h₀]

/-- Every trial space can be initialized by the mass projection of the
same datum, with one energy bound independent of that trial space. -/
theorem exists_galerkinEvolution_from_data_on_compact
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : GalerkinBasis E ι κ), (∀ k x, x ∉ K → B.basis k x = 0) →
        ∀ {f : E → ι → ℝ}, (∀ i, ContDiff ℝ ∞ (fun x => f x i)) →
          (∀ i, HasCompactSupport (fun x => f x i)) →
          ∃ u : ℝ → κ → ℝ, u 0 = initialProjection μ B c f ∧ GalerkinEvolution μ c B u ∧
            ∀ t ≥ 0, (∫ x, c.massDensity (B.synth (u t)) x ∂μ) ≤
              Real.exp (2*C*t)*(∫ x, c.massDensity f x ∂μ) := by
  obtain ⟨C,hC,hE⟩ := exists_galerkinEvolution_on_compact μ c hK
  refine ⟨C,hC,?_⟩
  intro B hB f hf hcf
  obtain ⟨u,h₀,hu,henergy⟩ := hE B hB (initialProjection μ B c f)
  exact ⟨u,h₀,hu,fun t ht =>
    (henergy t ht).trans (mul_le_mul_of_nonneg_left
      (initialProjection_energy_le μ B c hf hcf) (Real.exp_pos _).le)⟩

end
end ExtremalKerr.GalerkinBasis
