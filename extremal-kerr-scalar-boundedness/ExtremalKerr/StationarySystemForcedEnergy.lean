import ExtremalKerr.StationarySystemCutoff
import ExtremalKerr.AbsolutelyContinuousEnergy

/-! Global spatial integration by parts and the forced energy
inequality for cutoff stationary symmetric systems. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [Fintype J]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- The diagonal spatial pairing admits a global energy estimate for
a cutoff system. The state need not be compactly supported. -/
theorem ConstantOutside.global_spatial_energy (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → ι → ℝ}, (∀ i, ContDiff ℝ ∞ (fun x => u x i)) →
      Integrable (c.massDensity u) μ →
        Integrable (c.spatialPair u u) μ ∧
          (∫ x, c.spatialPair u u x ∂μ) ≤ C*(∫ x, c.massDensity u x ∂μ) := by
  obtain ⟨C,hC,hbound⟩ := c.energyProduction_le_massDensity_on_compact hS
  obtain ⟨R,hR,hSR⟩ := exists_compact_superset hS
  obtain ⟨Q,hQ,hRQ⟩ := exists_compact_superset hR
  obtain ⟨χ,hχ,_,hχsupp,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hR.isClosed hRQ
  have hχc : HasCompactSupport χ :=
    hQ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (by rw [hχsupp]; exact interior_subset) hQ.isClosed)
  refine ⟨C,hC,?_⟩
  intro u hu hE
  let v (x : E) (i : ι) := χ x*u x i
  have hv (i : ι) : ContDiff ℝ ∞ (fun y => v y i) := hχ.mul (hu i)
  have hvc (i : ι) : HasCompactSupport (fun y => v y i) := hχc.mul_right
  have hne (x : E) (hx : x ∈ S) : v =ᶠ[𝓝 x] u :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds (hSR hx)) fun y hy => by
      funext i
      simp only [v,(hχone y).mp (interior_subset hy),one_mul]
  have hprod0 (f : E → ι → ℝ) (x : E) (hx : x ∉ S) : c.energyProduction f x = 0 := by
    have hz (a : J) (i j : ι) : c.divergenceFlux a x i j = 0 := by
      have he : (fun y => c.flux a y i j) =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.mem_of_superset (hS.isClosed.isOpen_compl.mem_nhds hx) fun y hy => by
          change c.flux a y i j = 0
          rw [hc.flux_eq_zero a y hy]
          rfl
      simp only [divergenceFlux,directional,he.fderiv_eq]
      rw [fderiv_const_apply,zero_apply]
    simp [energyProduction,hc.lower_eq_zero x hx,matrixPair,hz]
  have heProd (x : E) : c.energyProduction u x = c.energyProduction v x := by
    by_cases hx : x ∈ S
    · simp only [energyProduction,(hne x hx).self_of_nhds]
    · rw [hprod0 u x hx,hprod0 v x hx]
  have heSpatial (x : E) : c.spatialPair u u x = c.spatialPair v v x := by
    by_cases hx : x ∈ S
    · have hvx := (hne x hx).self_of_nhds
      have hder (a : J) (i : ι) :
          directional (c.direction a) (fun y => v y i) x =
            directional (c.direction a) (fun y => u y i) x := by
        have he : (fun y => v y i) =ᶠ[𝓝 x] fun y => u y i :=
          (hne x hx).mono fun y hy => congrFun hy i
        exact congrArg (fun L : E →L[ℝ] ℝ => L (c.direction a)) he.fderiv_eq
      simp only [spatialPair,hvx,hder]
    · simp [spatialPair,hc.lower_eq_zero x hx,hc.flux_eq_zero _ x hx,matrixPair]
  have hsp : Integrable (c.spatialPair u u) μ :=
    (c.spatialPair_integrable μ hv hv hvc).congr (.of_forall fun x => (heSpatial x).symm)
  have hP : Continuous (c.energyProduction u) := by
    unfold energyProduction
    refine (matrixPair_continuous (fun i j => (c.lower_smooth i j).continuous)
      (fun i => (hu i).continuous) (fun i => (hu i).continuous)).add ?_
    apply Continuous.const_mul
    exact continuous_finsetSum _ fun a _ => matrixPair_continuous
      (fun i j => directional_continuous (c.flux_smooth a i j) (c.direction a))
      (fun i => (hu i).continuous) (fun i => (hu i).continuous)
  have hPi : Integrable (c.energyProduction u) μ :=
    hP.integrable_of_hasCompactSupport (hS.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun hn => hx (hprod0 u x hn)) hS.isClosed))
  have hi : (∫ x, c.spatialPair u u x ∂μ) = ∫ x, c.energyProduction u x ∂μ :=
    (integral_congr_ae (.of_forall heSpatial)).trans
      ((c.integral_spatialPair_self μ hv hvc).trans
        (integral_congr_ae (.of_forall fun x => (heProd x).symm)))
  refine ⟨hsp,?_⟩
  rw [hi,← integral_const_mul]
  apply integral_mono hPi (hE.const_mul C)
  intro x
  by_cases hx : x ∈ S
  · exact hbound u x hx
  · rw [hprod0 u x hx]
    apply mul_nonneg hC
    by_cases hu₀ : u x = 0
    · simp [massDensity,matrixPair,hu₀]
    · exact (c.mass_pos x _ hu₀).le

/-- A common differential energy bound for all forced spatial states
of the same cutoff system. The forcing is measured in the Euclidean
component norm. -/
theorem ConstantOutside.forced_spatial_energy (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {u du F : E → ι → ℝ},
      (∀ i, ContDiff ℝ ∞ (fun x => u x i)) →
      Integrable (c.massDensity u) μ →
      AEStronglyMeasurable (fun x => (WithLp.toLp 2 (F x) : EuclideanSpace ℝ ι)) μ →
      Integrable (fun x => ‖(WithLp.toLp 2 (F x) : EuclideanSpace ℝ ι)‖^2) μ →
      (∀ᵐ x ∂μ, matrixPair (c.mass x) (u x) (du x) =
        c.spatialPair u u x + ∑ i, u x i*F x i) →
      (∫ x, 2*matrixPair (c.mass x) (u x) (du x) ∂μ) ≤
        A*(∫ x, c.massDensity u x ∂μ) + ∫ x, ‖(WithLp.toLp 2 (F x) : EuclideanSpace ℝ ι)‖^2 ∂μ := by
  obtain ⟨C,hC,hsp⟩ := hc.global_spatial_energy μ c hS
  obtain ⟨D,hD,hM⟩ := hc.uniform_mass c hS
  refine ⟨2*C+D,by linarith,?_⟩
  intro u du F hu hE hF hF₂ he
  obtain ⟨hspInt,hspBound⟩ := hsp hu hE
  let U (x : E) : EuclideanSpace ℝ ι := WithLp.toLp 2 (u x)
  let G (x : E) : EuclideanSpace ℝ ι := WithLp.toLp 2 (F x)
  have hU : Continuous U := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (hu i).continuous)
  have hdot (x : E) : ⟪U x,G x⟫_ℝ = ∑ i, u x i*F x i := by
    simp only [PiLp.inner_apply,Real.inner_apply]
    rfl
  have hB (x : E) : ‖2*⟪U x,G x⟫_ℝ‖ ≤ D*c.massDensity u x+‖G x‖^2 := by
    have hM' : ‖U x‖^2 ≤ D*c.massDensity u x := hM x (U x)
    calc
      _ = 2*‖⟪U x,G x⟫_ℝ‖ := by rw [norm_mul]; norm_num
      _ ≤ 2*(‖U x‖*‖G x‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
      _ ≤ ‖U x‖^2+‖G x‖^2 := by nlinarith only [sq_nonneg (‖U x‖-‖G x‖)]
      _ ≤ _ := add_le_add_left hM' _
  have hFInt : Integrable (fun x => 2*⟪U x,G x⟫_ℝ) μ :=
    ((hE.const_mul D).add hF₂).mono' ((hU.aestronglyMeasurable.inner hF).const_mul _)
      (.of_forall hB)
  have hforce : (∫ x, 2*⟪U x,G x⟫_ℝ ∂μ) ≤
      D*(∫ x, c.massDensity u x ∂μ)+(∫ x, ‖G x‖^2 ∂μ) := by
    have hb := integral_mono hFInt ((hE.const_mul D).add hF₂)
      (fun x => (le_abs_self _).trans (hB x))
    change (∫ x, 2*⟪U x,G x⟫_ℝ ∂μ) ≤
      ∫ x, D*c.massDensity u x+‖(WithLp.toLp 2 (F x) : EuclideanSpace ℝ ι)‖^2 ∂μ at hb
    rw [integral_add (hE.const_mul D) hF₂] at hb
    rwa [integral_const_mul D] at hb
  have he' : ∀ᵐ x ∂μ,
      2*matrixPair (c.mass x) (u x) (du x) =
        2*c.spatialPair u u x+2*⟪U x,G x⟫_ℝ := by
    filter_upwards [he] with x hx
    rw [hx,hdot,mul_add]
  rw [integral_congr_ae he']
  rw [integral_add (hspInt.const_mul 2) hFInt,integral_const_mul]
  change 2*(∫ x, c.spatialPair u u x ∂μ)+(∫ x, 2*⟪U x,G x⟫_ℝ ∂μ) ≤
    (2*C+D)*(∫ x, c.massDensity u x ∂μ)+(∫ x, ‖G x‖^2 ∂μ)
  linarith only [hspBound,hforce]

end
end ExtremalKerr.StationarySymmetricSystem
