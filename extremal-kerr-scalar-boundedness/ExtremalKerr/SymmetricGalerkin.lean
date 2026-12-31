import ExtremalKerr.SymmetricSystemAdjoint
import ExtremalKerr.FiniteMassEvolution

/-! Finite-dimensional Galerkin solutions for stationary symmetric
first-order systems. The estimate is uniform over the trial spaces in
a fixed compact spatial set. -/

namespace ExtremalKerr
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (ι κ : Type*) [Fintype κ]

/-- A finite independent family of smooth compactly supported trial fields. -/
structure GalerkinBasis where
  basis : κ → E → ι → ℝ
  smooth : ∀ k i, ContDiff ℝ ∞ (fun x => basis k x i)
  compact : ∀ k i, HasCompactSupport (fun x => basis k x i)
  independent : LinearIndependent ℝ basis

namespace GalerkinBasis

variable {E ι κ}

/-- Reconstruct a trial field from its coefficients. -/
def synth (B : GalerkinBasis E ι κ) (a : κ → ℝ) : E → ι → ℝ :=
  ∑ k, a k • B.basis k

@[simp] theorem synth_apply (B : GalerkinBasis E ι κ) (a : κ → ℝ) (x : E) (i : ι) :
    B.synth a x i = ∑ k, a k*B.basis k x i := by
  simp [synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem smooth_synth (B : GalerkinBasis E ι κ) (a : κ → ℝ) (i : ι) :
    ContDiff ℝ ∞ (fun x => B.synth a x i) := by
  simp only [synth_apply]
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (B.smooth k i)

theorem compact_synth (B : GalerkinBasis E ι κ) (a : κ → ℝ) (i : ι) :
    HasCompactSupport (fun x => B.synth a x i) := by
  simp only [synth_apply]
  apply StationarySymmetricSystem.compactSupport_finsetSum
  intro k _
  exact (B.compact k i).mul_left (f := fun _ : E => a k)

theorem synth_ne_zero (B : GalerkinBasis E ι κ) {a : κ → ℝ} (ha : a ≠ 0) :
    B.synth a ≠ 0 := by
  intro h
  exact ha (funext ((Fintype.linearIndependent_iff.mp B.independent) a h))

theorem synth_vanishes (B : GalerkinBasis E ι κ) {K : Set E}
    (hB : ∀ k x, x ∉ K → B.basis k x = 0) (a : κ → ℝ) (x : E) (hx : x ∉ K) :
    B.synth a x = 0 := by
  funext i
  simp [hB _ x hx]

open StationarySymmetricSystem

private theorem directional_synth (B : GalerkinBasis E ι κ) (a : κ → ℝ) (i : ι)
    (v : E) (x : E) :
    directional v (fun y => B.synth a y i) x =
      ∑ k, a k*directional v (fun y => B.basis k y i) x := by
  simp only [synth_apply]
  have h (k : κ) : DifferentiableAt ℝ (fun y => B.basis k y i) x :=
    (B.smooth k i).differentiable (by simp) x
  rw [directional_sum v Finset.univ (fun k _ => (h k).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [directional_mul v (differentiableAt_const _) (h k)]
  simp [directional]

variable [Fintype ι] {J : Type*} [Fintype J]

private theorem matrixPair_combine (A : Matrix ι ι ℝ) (f g : κ → ι → ℝ)
    (a b : κ → ℝ) :
    matrixPair A (∑ k, a k • f k) (∑ l, b l • g l) =
      ∑ k, ∑ l, a k*(b l*matrixPair A (f k) (g l)) := by
  classical
  simp only [matrixPair_eq_toLinearMap]
  rw [LinearMap.map_sum₂]
  simp only [_root_.map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem matrixPair_synth (A : Matrix ι ι ℝ) (B : GalerkinBasis E ι κ)
    (a b : κ → ℝ) (x : E) :
    matrixPair A (B.synth a x) (B.synth b x) =
      ∑ k, ∑ l, a k*(b l*matrixPair A (B.basis k x) (B.basis l x)) := by
  simpa only [synth,Finset.sum_apply,Pi.smul_apply] using
    (matrixPair_combine A (fun k => B.basis k x) (fun l => B.basis l x) a b)

private theorem spatialPair_synth (c : StationarySymmetricSystem E ι J)
    (B : GalerkinBasis E ι κ) (a b : κ → ℝ) (x : E) :
    c.spatialPair (B.synth a) (B.synth b) x =
      ∑ k, ∑ l, a k*(b l*c.spatialPair (B.basis k) (B.basis l) x) := by
  let df (d : J) (l : κ) (i : ι) := directional (c.direction d) (fun y => B.basis l y i) x
  have hdf (d : J) :
      (fun i => directional (c.direction d) (fun y => B.synth b y i) x) =
        ∑ l, b l • df d l := by
    funext i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,df] using
      B.directional_synth b i (c.direction d) x
  have hflux (d : J) :
      matrixPair (c.flux d x) (B.synth a x)
        (fun i => directional (c.direction d) (fun y => B.synth b y i) x) =
      ∑ k, ∑ l, a k*(b l*matrixPair (c.flux d x) (B.basis k x) (df d l)) := by
    rw [hdf]
    have ha : B.synth a x = ∑ k, a k • B.basis k x := by
      funext i
      simp only [synth_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [ha,matrixPair_combine]
  unfold spatialPair
  simp only [matrixPair_synth,hflux,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 1
  calc
    (∑ d, ∑ k, ∑ l, a k*(b l*matrixPair (c.flux d x) (B.basis k x) (df d l))) =
        ∑ k, ∑ d, ∑ l, a k*(b l*matrixPair (c.flux d x) (B.basis k x) (df d l)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

/-- Galerkin mass matrix. -/
def trialMass (c : StationarySymmetricSystem E ι J) (B : GalerkinBasis E ι κ) :
    Matrix κ κ ℝ := fun k l =>
  ∫ x, matrixPair (c.mass x) (B.basis k x) (B.basis l x) ∂μ

/-- Galerkin matrix representing the spatial right-hand side. -/
def trialEvolution (c : StationarySymmetricSystem E ι J) (B : GalerkinBasis E ι κ) :
    Matrix κ κ ℝ := fun k l => ∫ x, c.spatialPair (B.basis k) (B.basis l) x ∂μ

omit [Fintype κ] [Fintype J] [FiniteDimensional ℝ E] in
private theorem trialMass_integrable (c : StationarySymmetricSystem E ι J) (B : GalerkinBasis E ι κ)
    (k l : κ) : Integrable (fun x => matrixPair (c.mass x) (B.basis k x) (B.basis l x)) μ := by
  apply (matrixPair_continuous (fun i j => (c.mass_smooth i j).continuous)
    (fun i => (B.smooth k i).continuous) (fun i => (B.smooth l i).continuous)).integrable_of_hasCompactSupport
  unfold matrixPair
  apply compactSupport_finsetSum
  intro i _
  apply compactSupport_finsetSum
  intro j _
  exact ((B.compact k i).mul_right (f' := fun x => c.mass x i j)).mul_right

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsAddHaarMeasure μ] in
private theorem integral_combine (a b : κ → ℝ) (f : κ → κ → E → ℝ)
    (hf : ∀ k l, Integrable (f k l) μ) :
    (∫ x, ∑ k, ∑ l, a k*(b l*f k l x) ∂μ) =
      ∑ k, ∑ l, a k*(b l*(∫ x, f k l x ∂μ)) := by
  have hi (k : κ) (l : κ) : Integrable (fun x => a k*(b l*f k l x)) μ :=
    ((hf k l).const_mul (b l)).const_mul (a k)
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hi k l))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => hi k l)]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_const_mul,integral_const_mul]

private theorem pair_eq_dot_mulVec {ι' : Type*} [Fintype ι'] (M : Matrix ι' ι' ℝ)
    (a b : ι' → ℝ) : matrixPair M a b = a ⬝ᵥ (M *ᵥ b) := by
  classical
  rw [matrixPair_eq_toLinearMap, Matrix.toLinearMap₂'_apply']

omit [Fintype J] [FiniteDimensional ℝ E] in
theorem trialMass_pair (c : StationarySymmetricSystem E ι J) (B : GalerkinBasis E ι κ)
    (a b : κ → ℝ) :
    a ⬝ᵥ (trialMass μ c B *ᵥ b) =
      ∫ x, matrixPair (c.mass x) (B.synth a x) (B.synth b x) ∂μ := by
  rw [← pair_eq_dot_mulVec]
  simp_rw [matrixPair_synth]
  symm
  rw [integral_combine μ a b _ (trialMass_integrable μ c B)]
  simp only [matrixPair,trialMass,mul_assoc,mul_comm (b _) (∫ x, _ ∂μ)]

omit [FiniteDimensional ℝ E] in
theorem trialEvolution_pair (c : StationarySymmetricSystem E ι J) (B : GalerkinBasis E ι κ)
    (a b : κ → ℝ) :
    a ⬝ᵥ (trialEvolution μ c B *ᵥ b) = ∫ x, c.spatialPair (B.synth a) (B.synth b) x ∂μ := by
  rw [← pair_eq_dot_mulVec]
  simp_rw [spatialPair_synth]
  symm
  rw [integral_combine μ a b _
    (fun k l => spatialPair_integrable μ c (B.smooth k) (B.smooth l) (B.compact k))]
  simp only [matrixPair,trialEvolution,mul_assoc,mul_comm (b _) (∫ x, _ ∂μ)]

omit [Fintype J] [FiniteDimensional ℝ E] in
/-- Independence of the trial fields and positivity of the time form
give a positive definite finite-dimensional mass matrix. -/
theorem trialMass_posDef (c : StationarySymmetricSystem E ι J) (B : GalerkinBasis E ι κ) :
    (trialMass μ c B).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext
    intro k l
    unfold trialMass
    congr 1
    funext x
    exact matrixPair_symm (c.mass_symm x) _ _
  · intro a ha
    rw [star_trivial,trialMass_pair]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (B.synth_ne_zero ha)
    have hc : Continuous (c.massDensity (B.synth a)) :=
      matrixPair_continuous (fun i j => (c.mass_smooth i j).continuous)
        (fun i => (B.smooth_synth a i).continuous) (fun i => (B.smooth_synth a i).continuous)
    have hi := massDensity_integrable μ c (B.smooth_synth a) (B.compact_synth a)
    have hn (y : E) : 0 ≤ c.massDensity (B.synth a) y := by
      by_cases hz : B.synth a y = 0
      · unfold massDensity
        rw [hz]
        simp [matrixPair]
      · exact (c.mass_pos y _ hz).le
    exact integral_pos_of_integrable_nonneg_nonzero hc hi hn (c.mass_pos x _ hx).ne'

/-- The coefficient curve solves the tested first-order equation in the
trial space at every time. -/
def GalerkinEvolution (c : StationarySymmetricSystem E ι J) (B : GalerkinBasis E ι κ)
    (u : ℝ → κ → ℝ) : Prop :=
  Differentiable ℝ u ∧ ∀ t b,
    (∫ x, matrixPair (c.mass x) (B.synth b x) (B.synth (deriv u t) x) ∂μ) =
      ∫ x, c.spatialPair (B.synth b) (B.synth (u t)) x ∂μ

/-- The time derivative of the tested mass pairing. All spatial
derivatives fall on the trial test field and the coefficients. -/
theorem GalerkinEvolution.hasDerivAt_massPair {c : StationarySymmetricSystem E ι J}
    {B : GalerkinBasis E ι κ} {u : ℝ → κ → ℝ} (h : GalerkinEvolution μ c B u)
    (b : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, matrixPair (c.mass x) (B.synth b x) (B.synth (u s) x) ∂μ)
      (∫ x, ∑ j, c.spatialAdjoint (B.synth b) x j*(B.synth (u t) x j) ∂μ) t := by
  classical
  let G := trialMass μ c B
  let A : (κ → ℝ) →L[ℝ] κ → ℝ := G.toLin'.toContinuousLinearMap
  have hAu : HasDerivAt (fun s => G *ᵥ u s) (G *ᵥ deriv u t) t :=
    A.hasFDerivAt.comp_hasDerivAt t (h.1 t).hasDerivAt
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((hasDerivAt_pi.mp hAu) i).const_mul (b i))
  change HasDerivAt (fun s => b ⬝ᵥ (trialMass μ c B *ᵥ u s))
    (b ⬝ᵥ (trialMass μ c B *ᵥ deriv u t)) t at hd
  simp_rw [trialMass_pair] at hd
  rw [h.2 t b, integral_spatialPair_eq_adjoint μ c (B.smooth_synth b)
    (B.smooth_synth (u t)) (B.compact_synth b)] at hd
  exact hd

omit [FiniteDimensional ℝ E] in
/-- Global Galerkin evolution with the estimate supplied by the energy
production bound for the trial fields. -/
theorem exists_galerkinEvolution_of_energy (B : GalerkinBasis E ι κ)
    (c : StationarySymmetricSystem E ι J) {K : Set E} {C : ℝ}
    (hE : ∀ {u : E → ι → ℝ}, (∀ i, ContDiff ℝ ∞ (fun x => u x i)) →
      (∀ x ∉ K, u x = 0) →
      (∫ x, c.spatialPair u u x ∂μ) ≤ C*(∫ x, c.massDensity u x ∂μ))
    (hB : ∀ k x, x ∉ K → B.basis k x = 0) (u₀ : κ → ℝ) :
    ∃ u : ℝ → κ → ℝ, u 0 = u₀ ∧ GalerkinEvolution μ c B u ∧ ∀ t ≥ 0,
      (∫ x, c.massDensity (B.synth (u t)) x ∂μ) ≤
        Real.exp (2*C*t)*(∫ x, c.massDensity (B.synth u₀) x ∂μ) := by
  classical
  let G := trialMass μ c B
  let L := trialEvolution μ c B
  have hG : G.PosDef := trialMass_posDef μ c B
  obtain ⟨u,h₀,hu⟩ := exists_massMatrixEvolution G L hG u₀
  let du (t : ℝ) := (G⁻¹*L) *ᵥ u t
  have hder (t : ℝ) : HasDerivAt u (du t) t := (hu t).1
  have hlin (t : ℝ) : G *ᵥ du t = L *ᵥ u t := (hu t).2
  have hquadratic (a : κ → ℝ) :
      a ⬝ᵥ (L *ᵥ a) ≤ C*massMatrixEnergy G a := by
    change a ⬝ᵥ (trialEvolution μ c B *ᵥ a) ≤
      C*(a ⬝ᵥ (trialMass μ c B *ᵥ a))
    rw [trialMass_pair,trialEvolution_pair]
    exact hE (B.smooth_synth a) (fun x hx => B.synth_vanishes hB a x hx)
  refine ⟨u,h₀,⟨fun t => (hder t).differentiableAt,?_⟩,?_⟩
  · intro t b
    rw [← trialMass_pair,← trialEvolution_pair,(hder t).deriv]
    exact congrArg (b ⬝ᵥ ·) (hlin t)
  · intro t ht
    have h := massMatrixEvolution_energy_le hG.isHermitian.isSymm hquadratic hder hlin ht
    change (u t ⬝ᵥ (trialMass μ c B *ᵥ u t)) ≤
      Real.exp (2*C*t)*(u 0 ⬝ᵥ (trialMass μ c B *ᵥ u 0)) at h
    rw [h₀,trialMass_pair,trialMass_pair] at h
    exact h

/-- The same constant works for trial families of every finite dimension
supported in a common compact set. -/
theorem exists_galerkinEvolution_on_compact (c : StationarySymmetricSystem E ι J)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {κ : Type*} [Fintype κ] (B : GalerkinBasis E ι κ),
        (∀ k x, x ∉ K → B.basis k x = 0) →
        ∀ u₀ : κ → ℝ, ∃ u : ℝ → κ → ℝ, u 0 = u₀ ∧
          GalerkinEvolution μ c B u ∧ ∀ t ≥ 0,
            (∫ x, c.massDensity (B.synth (u t)) x ∂μ) ≤
              Real.exp (2*C*t)*(∫ x, c.massDensity (B.synth u₀) x ∂μ) := by
  obtain ⟨C,hC,hE⟩ := c.integral_spatialPair_le_massDensity μ hK
  exact ⟨C,hC,fun B => B.exists_galerkinEvolution_of_energy μ c hE⟩

end GalerkinBasis
end
end ExtremalKerr
