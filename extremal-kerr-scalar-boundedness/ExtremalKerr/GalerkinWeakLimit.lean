import ExtremalKerr.GalerkinInitialProjection
import ExtremalKerr.GalerkinSpacetimeTesting
import ExtremalKerr.HilbertWeakSubsequence

/-! Weak limits of Galerkin approximations on a compact spatial region. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace GalerkinBasis

open StationarySymmetricSystem

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype J] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For any sequence of trial spaces with a common compact support,
a single weak spacetime limit satisfies the tested equation for every
spatial test field that belongs to all sufficiently late trial spaces. -/
theorem exists_galerkin_weakLimit (μ : Measure E) [IsAddHaarMeasure μ]
    (c : StationarySymmetricSystem E ι J) {K : Set E} (hK : IsCompact K)
    {T : ℝ} (hT : 0 ≤ T)
    {f : E → ι → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (fun x => f x i))
    (hcf : ∀ i, HasCompactSupport (fun x => f x i)) :
    ∃ R : ℝ, ∀ {d : ℕ → ℕ} (B : ∀ n, GalerkinBasis E ι (Fin (d n)))
      (hB : ∀ n k x, x ∉ K → (B n).basis k x = 0),
      ∃ w : GalerkinSlabL2 ι μ K T, ‖w‖ ≤ R ∧
        ∀ (v : E → ι → ℝ), (∀ᶠ n in atTop, ∃ b, (B n).synth b = v) →
          ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
            (∫ z, ⟪w z, c.slabTest v η z⟫_ℝ ∂galerkinSlabMeasure μ K T) =
              -(η 0*(∫ x, matrixPair (c.mass x) (v x) (f x) ∂μ)) := by
  obtain ⟨C,hC,hex⟩ := exists_galerkinEvolution_on_compact μ c hK
  obtain ⟨D,_,hD⟩ := galerkinSlab_norm_sq_le μ c hK
  let E₀ := ∫ x, c.massDensity f x ∂μ
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun x => by
    by_cases hx : f x = 0
    · simp [massDensity,hx,matrixPair]
    · exact (c.mass_pos x _ hx).le
  let A := Real.exp (2*C*T)*E₀
  refine ⟨√(D*T*A),?_⟩
  intro d B hB
  choose u h₀ hu henergy using
    fun n => hex (B n) (hB n) ((B n).initialProjection μ c f)
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ x, c.massDensity ((B n).synth (u n t)) x ∂μ) ≤ A := by
    refine (henergy n t ht.1).trans ?_
    refine (mul_le_mul_of_nonneg_left ((B n).initialProjection_energy_le μ c hf hcf)
      (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by norm_num) hC))) hE₀
  let F (n : ℕ) (z : ℝ × E) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 ((B n).synth (u n z.1) z.2)
  have hF (n : ℕ) : Continuous (F n) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi ((B n).continuous_synth_curve (hu n).1.continuous))
  let W (n : ℕ) : GalerkinSlabL2 ι μ K T :=
    (continuous_memLp_galerkinSlab (μ := μ) (T := T) (hF n) hK).toLp (F n)
  have hW (n : ℕ) : ‖W n‖ ≤ √(D*T*A) := by
    have hsq : ‖W n‖^2 ≤ D*T*A := hD hT (hF n)
      (fun t x hx => congrArg (WithLp.toLp 2) ((B n).synth_vanishes (hB n) (u n t) x hx))
      (hbound n)
    exact Real.le_sqrt_of_sq_le hsq
  let : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFunL.toHomeomorph.secondCountableTopology
  let : IsSeparable (galerkinSlabMeasure μ K T) := by
    unfold galerkinSlabMeasure
    infer_instance
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (GalerkinSlabL2 ι μ K T) :=
    Lp.SecondCountableTopology (μ := galerkinSlabMeasure μ K T) (p := 2)
  obtain ⟨w,hwnorm,σ,hσ,hlim⟩ := exists_weakSubsequence hW
  refine ⟨w,hwnorm,fun v hv η hη hηT => ?_⟩
  have hvs : ∀ i, ContDiff ℝ ∞ (fun x => v x i) := by
    obtain ⟨n,b,rfl⟩ := hv.exists
    exact (B n).smooth_synth b
  let ψ := c.slabTest v η
  have hψ := continuous_memLp_galerkinSlab (μ := μ) (T := T) (c.slabTest_continuous hvs hη) hK
  let V := hψ.toLp ψ
  have hleft : ⟪w,V⟫_ℝ = ∫ z, ⟪w z,ψ z⟫_ℝ ∂galerkinSlabMeasure μ K T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with z hz
    change ⟪w z,V z⟫_ℝ = _
    rw [hz]
  let q := -(η 0*(∫ x, matrixPair (c.mass x) (v x) (f x) ∂μ))
  have hpair : ∀ᶠ n in atTop, ⟪W n,V⟫_ℝ = q := by
    filter_upwards [hv] with n hn
    obtain ⟨b,hb⟩ := hn
    have hid := (hu n).slab_identity hK (hB n) b hη hT hηT
    rw [h₀ n,(B n).initialProjection_orthogonal μ c hf b,hb] at hid
    refine Eq.trans ?_ hid
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(continuous_memLp_galerkinSlab (μ := μ) (T := T) (hF n) hK).coeFn_toLp,
      hψ.coeFn_toLp] with z hz hz'
    change ⟪W n z,V z⟫_ℝ = _
    rw [hz,hz']
  have hs : (fun n => ⟪W (σ n),V⟫_ℝ) =ᶠ[atTop] fun _ => q :=
    hσ.tendsto_atTop.eventually hpair
  have hconst : Tendsto (fun n => ⟪W (σ n),V⟫_ℝ) atTop (𝓝 q) :=
    tendsto_const_nhds.congr' hs.symm
  exact hleft.symm.trans (tendsto_nhds_unique (hlim V) hconst)

end GalerkinBasis
end
end ExtremalKerr
