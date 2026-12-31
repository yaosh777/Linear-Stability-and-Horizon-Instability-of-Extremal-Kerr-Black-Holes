import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Ring

/-! The energy form of a stationary symmetric first-order system.
The spatial weak operator is integrated against smooth compactly
supported trial fields. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (ι J : Type*) [Fintype ι] [Fintype J]

/-- A stationary real first-order system with constant coordinate
directions, symmetric principal matrices and a positive time matrix. -/
structure StationarySymmetricSystem where
  direction : J → E
  mass : E → Matrix ι ι ℝ
  flux : J → E → Matrix ι ι ℝ
  lower : E → Matrix ι ι ℝ
  mass_symm : ∀ x i j, mass x i j = mass x j i
  flux_symm : ∀ a x i j, flux a x i j = flux a x j i
  mass_pos : ∀ x (u : ι → ℝ), u ≠ 0 → 0 < ∑ i, ∑ j, u i*mass x i j*u j
  mass_smooth : ∀ i j, ContDiff ℝ ∞ (fun x => mass x i j)
  flux_smooth : ∀ a i j, ContDiff ℝ ∞ (fun x => flux a x i j)
  lower_smooth : ∀ i j, ContDiff ℝ ∞ (fun x => lower x i j)

namespace StationarySymmetricSystem

variable {E ι J}

/-- Evaluation of a matrix as a real bilinear form. -/
def matrixPair (A : Matrix ι ι ℝ) (v u : ι → ℝ) : ℝ := ∑ i, ∑ j, v i*A i j*u j

theorem matrixPair_eq_toLinearMap [DecidableEq ι] (A : Matrix ι ι ℝ) (v u : ι → ℝ) :
    matrixPair A v u = Matrix.toLinearMap₂' ℝ A v u := by
  simp only [matrixPair,Matrix.toLinearMap₂'_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matrixPair_smul (A : Matrix ι ι ℝ) (v u : ι → ℝ) (a b : ℝ) :
    matrixPair A (a•v) (b•u) = a*b*matrixPair A v u := by
  unfold matrixPair
  simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matrixPair_symm {A : Matrix ι ι ℝ} (hA : ∀ i j, A i j = A j i) (v u : ι → ℝ) :
    matrixPair A v u = matrixPair A u v := by
  unfold matrixPair
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA i j]
  ring

theorem matrixPair_continuous {X : Type*} [TopologicalSpace X] {A : X → Matrix ι ι ℝ}
    {v u : X → ι → ℝ} (hA : ∀ i j, Continuous (fun x => A x i j))
    (hv : ∀ i, Continuous (fun x => v x i)) (hu : ∀ i, Continuous (fun x => u x i)) :
    Continuous (fun x => matrixPair (A x) (v x) (u x)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((hv i).mul (hA i j)).mul (hu j)

theorem compactSupport_finsetSum {X : Type*} [TopologicalSpace X] {I : Type*}
    (s : Finset I) {f : I → X → ℝ} (h : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport,tsupport]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem matrixPair_compactSupport {X : Type*} [TopologicalSpace X] {A : X → Matrix ι ι ℝ}
    {v u : X → ι → ℝ} (hv : ∀ i, HasCompactSupport (fun x => v x i)) :
    HasCompactSupport (fun x => matrixPair (A x) (v x) (u x)) := by
  classical
  unfold matrixPair
  apply compactSupport_finsetSum
  intro i _
  apply compactSupport_finsetSum
  intro j _
  exact ((hv i).mul_right (f' := fun x => A x i j)).mul_right

/-- Derivative in a constant spatial direction. -/
def directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x v

theorem directional_continuous {f : E → ℝ} (h : ContDiff ℝ ∞ f) (v : E) :
    Continuous (directional v f) :=
  ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

def divergenceFlux (c : StationarySymmetricSystem E ι J) (a : J) (x : E) : Matrix ι ι ℝ :=
  fun i j => directional (c.direction a) (fun y => c.flux a y i j) x

def massDensity (c : StationarySymmetricSystem E ι J) (u : E → ι → ℝ) (x : E) : ℝ :=
  matrixPair (c.mass x) (u x) (u x)

def spatialPair (c : StationarySymmetricSystem E ι J) (v u : E → ι → ℝ) (x : E) : ℝ :=
  matrixPair (c.lower x) (v x) (u x) -
    ∑ a, matrixPair (c.flux a x) (v x) (fun j => directional (c.direction a) (fun y => u y j) x)

def energyProduction (c : StationarySymmetricSystem E ι J) (u : E → ι → ℝ) (x : E) : ℝ :=
  matrixPair (c.lower x) (u x) (u x) +
    (1/2)*(∑ a, matrixPair (c.divergenceFlux a x) (u x) (u x))

theorem directional_mul {f g : E → ℝ} (v : E) {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional v (fun y => f y*g y) x = directional v f x*g x+f x*directional v g x := by
  change fderiv ℝ (f*g) x v = _
  rw [fderiv_mul hf hg]
  change f x*fderiv ℝ g x v+g x*fderiv ℝ f x v = _
  unfold directional
  ring

theorem directional_sum {ι' : Type*} (v : E) (s : Finset ι')
    {f : ι' → E → ℝ} {x : E} (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    directional v (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, directional v (f i) x := by
  unfold directional
  rw [fderiv_fun_sum h]
  simp

omit [Fintype J] in
private theorem flux_pair_directional (c : StationarySymmetricSystem E ι J)
    (u : E → ι → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i)) (a : J) (x : E) :
    directional (c.direction a) (fun y => matrixPair (c.flux a y) (u y) (u y)) x =
      matrixPair (c.divergenceFlux a x) (u x) (u x) +
        2*matrixPair (c.flux a x) (u x) (fun j => directional (c.direction a) (fun y => u y j) x) := by
  let v := c.direction a
  let du (i : ι) := directional v (fun y => u y i) x
  have hu' (i : ι) : DifferentiableAt ℝ (fun y => u y i) x := (hu i).differentiable (by simp) x
  have hc' (i j : ι) : DifferentiableAt ℝ (fun y => c.flux a y i j) x :=
    (c.flux_smooth a i j).differentiable (by simp) x
  have hs (i j : ι) :
      directional v (fun y => u y i*c.flux a y i j*u y j) x =
        u x i*c.divergenceFlux a x i j*u x j +
          u x i*c.flux a x i j*du j + du i*c.flux a x i j*u x j := by
    rw [directional_mul v (f := fun y => u y i*c.flux a y i j)
      ((hu' i).mul (hc' i j)) (hu' j), directional_mul v (hu' i) (hc' i j)]
    dsimp [du,divergenceFlux,v]
    ring
  unfold matrixPair
  have hOuter (i : ι) : DifferentiableAt ℝ (fun y => ∑ j, u y i*c.flux a y i j*u y j) x :=
    DifferentiableAt.fun_sum fun j _ => ((hu' i).mul (hc' i j)).mul (hu' j)
  have hInner (i : ι) :
      directional v (fun y => ∑ j, u y i*c.flux a y i j*u y j) x =
        ∑ j, directional v (fun y => u y i*c.flux a y i j*u y j) x :=
    directional_sum v Finset.univ (fun j _ => ((hu' i).mul (hc' i j)).mul (hu' j))
  change directional v (fun y => ∑ i, ∑ j, u y i*c.flux a y i j*u y j) x =
    (∑ i, ∑ j, u x i*c.divergenceFlux a x i j*u x j) +
      2*(∑ i, ∑ j, u x i*c.flux a x i j*du j)
  rw [directional_sum v Finset.univ (fun i _ => hOuter i)]
  simp_rw [hInner,hs,Finset.sum_add_distrib]
  have hsym : (∑ i, ∑ j, du i*c.flux a x i j*u x j) =
      ∑ i, ∑ j, u x i*c.flux a x i j*du j := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [c.flux_symm a x i j]
    ring
  rw [hsym]
  ring

section Integrals

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

private theorem integral_directional_eq_zero {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcf : HasCompactSupport f) (v : E) :
    (∫ x, directional v f x ∂μ) = 0 := by
  have hs : HasCompactSupport (directional v f) := hcf.fderiv_apply ℝ v
  have hi : Integrable (fun x => (fderiv ℝ f x) v) μ :=
    (directional_continuous hf v).integrable_of_hasCompactSupport hs
  have hfi := hf.continuous.integrable_of_hasCompactSupport (μ := μ) hcf
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : E => (1:ℝ)) (g := f) (v := v)
    (by simp) (by simpa only [one_mul] using hi) (by simpa using hfi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa [directional] using h

omit [Fintype J] [FiniteDimensional ℝ E] in
theorem massDensity_integrable (c : StationarySymmetricSystem E ι J) {u : E → ι → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i)) (hcu : ∀ i, HasCompactSupport (fun x => u x i)) :
    Integrable (c.massDensity u) μ :=
  (matrixPair_continuous (fun i j => (c.mass_smooth i j).continuous)
    (fun i => (hu i).continuous) (fun i => (hu i).continuous)).integrable_of_hasCompactSupport
      (matrixPair_compactSupport hcu)

omit [FiniteDimensional ℝ E] in
theorem spatialPair_integrable (c : StationarySymmetricSystem E ι J) {v u : E → ι → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (fun x => v x i)) (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i))
    (hcv : ∀ i, HasCompactSupport (fun x => v x i)) :
    Integrable (c.spatialPair v u) μ := by
  unfold spatialPair
  apply Integrable.sub
  · exact (matrixPair_continuous (fun i j => (c.lower_smooth i j).continuous)
      (fun i => (hv i).continuous) (fun i => (hu i).continuous)).integrable_of_hasCompactSupport
        (matrixPair_compactSupport hcv)
  · apply integrable_finsetSum
    intro a _
    exact (matrixPair_continuous (fun i j => (c.flux_smooth a i j).continuous)
      (fun i => (hv i).continuous) (fun i => directional_continuous (hu i) (c.direction a))).integrable_of_hasCompactSupport
        (matrixPair_compactSupport hcv)

omit [Fintype J] in
private theorem integral_flux_diagonal (c : StationarySymmetricSystem E ι J) {u : E → ι → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i)) (hcu : ∀ i, HasCompactSupport (fun x => u x i))
    (a : J) :
    (∫ x, matrixPair (c.flux a x) (u x) (fun j => directional (c.direction a) (fun y => u y j) x) ∂μ) =
      -(1/2)*(∫ x, matrixPair (c.divergenceFlux a x) (u x) (u x) ∂μ) := by
  let f := fun x => matrixPair (c.flux a x) (u x) (u x)
  have hf : ContDiff ℝ ∞ f := by
    unfold f matrixPair
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact ((hu i).mul (c.flux_smooth a i j)).mul (hu j)
  have h := integral_directional_eq_zero μ hf (matrixPair_compactSupport hcu) (c.direction a)
  have hdiv : Integrable (fun x => matrixPair (c.divergenceFlux a x) (u x) (u x)) μ :=
    (matrixPair_continuous (fun i j => directional_continuous (c.flux_smooth a i j) (c.direction a))
      (fun i => (hu i).continuous) (fun i => (hu i).continuous)).integrable_of_hasCompactSupport
      (matrixPair_compactSupport hcu)
  have hflux : Integrable (fun x => matrixPair (c.flux a x) (u x)
      (fun j => directional (c.direction a) (fun y => u y j) x)) μ :=
    (matrixPair_continuous (fun i j => (c.flux_smooth a i j).continuous)
      (fun i => (hu i).continuous) (fun j => directional_continuous (hu j) (c.direction a))).integrable_of_hasCompactSupport
      (matrixPair_compactSupport hcu)
  change (∫ x, directional (c.direction a) (fun y => matrixPair (c.flux a y) (u y) (u y)) x ∂μ) = 0 at h
  simp_rw [flux_pair_directional c u hu a] at h
  rw [integral_add hdiv (hflux.const_mul 2),integral_const_mul] at h
  linarith only [h]

/-- Integration by parts moves all principal spatial derivatives from
the diagonal energy pairing onto the coefficient matrices. -/
theorem integral_spatialPair_self (c : StationarySymmetricSystem E ι J) {u : E → ι → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i)) (hcu : ∀ i, HasCompactSupport (fun x => u x i)) :
    (∫ x, c.spatialPair u u x ∂μ) = ∫ x, c.energyProduction u x ∂μ := by
  have h₀ : Integrable (fun x => matrixPair (c.lower x) (u x) (u x)) μ :=
    (matrixPair_continuous (fun i j => (c.lower_smooth i j).continuous)
      (fun i => (hu i).continuous) (fun i => (hu i).continuous)).integrable_of_hasCompactSupport
      (matrixPair_compactSupport hcu)
  have h₁ (a : J) : Integrable (fun x => matrixPair (c.flux a x) (u x)
      (fun j => directional (c.direction a) (fun y => u y j) x)) μ :=
    (matrixPair_continuous (fun i j => (c.flux_smooth a i j).continuous)
      (fun i => (hu i).continuous) (fun i => directional_continuous (hu i) (c.direction a))).integrable_of_hasCompactSupport
      (matrixPair_compactSupport hcu)
  have h₂ (a : J) : Integrable (fun x => matrixPair (c.divergenceFlux a x) (u x) (u x)) μ :=
    (matrixPair_continuous (fun i j => directional_continuous (c.flux_smooth a i j) (c.direction a))
      (fun i => (hu i).continuous) (fun i => (hu i).continuous)).integrable_of_hasCompactSupport
      (matrixPair_compactSupport hcu)
  unfold spatialPair energyProduction
  rw [integral_sub h₀ (integrable_finsetSum _ fun a _ => h₁ a),
    integral_add h₀ ((integrable_finsetSum _ fun a _ => h₂ a).const_mul _),
    integral_const_mul,integral_finsetSum _ (fun a _ => h₁ a),integral_finsetSum _ (fun a _ => h₂ a)]
  simp_rw [integral_flux_diagonal μ c hu hcu]
  rw [← Finset.mul_sum]
  ring

omit [FiniteDimensional ℝ E] in
private theorem energyProduction_integrable (c : StationarySymmetricSystem E ι J) {u : E → ι → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i)) (hcu : ∀ i, HasCompactSupport (fun x => u x i)) :
    Integrable (c.energyProduction u) μ := by
  unfold energyProduction
  apply Integrable.add
  · exact (matrixPair_continuous (fun i j => (c.lower_smooth i j).continuous)
      (fun i => (hu i).continuous) (fun i => (hu i).continuous)).integrable_of_hasCompactSupport
        (matrixPair_compactSupport hcu)
  · apply Integrable.const_mul
    apply integrable_finsetSum
    intro a _
    exact (matrixPair_continuous (fun i j => directional_continuous (c.flux_smooth a i j) (c.direction a))
      (fun i => (hu i).continuous) (fun i => (hu i).continuous)).integrable_of_hasCompactSupport
        (matrixPair_compactSupport hcu)

end Integrals

/-- On a fixed compact spatial set, the energy production form is bounded
by the positive time form with a constant independent of the trial field. -/
theorem energyProduction_le_massDensity_on_compact (c : StationarySymmetricSystem E ι J)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ι → ℝ) x, x ∈ K →
      c.energyProduction u x ≤ C*c.massDensity u x := by
  let D (z : E × (ι → ℝ)) := c.massDensity (fun _ => z.2) z.1
  let P (z : E × (ι → ℝ)) := c.energyProduction (fun _ => z.2) z.1
  let S := K ×ˢ Metric.sphere (0 : ι → ℝ) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hD : Continuous D := matrixPair_continuous
    (fun i j => (c.mass_smooth i j).continuous.comp continuous_fst)
    (fun i => (continuous_apply i).comp continuous_snd)
    (fun i => (continuous_apply i).comp continuous_snd)
  have hP : Continuous P := by
    unfold P energyProduction
    apply Continuous.add
    · exact matrixPair_continuous
        (fun i j => (c.lower_smooth i j).continuous.comp continuous_fst)
        (fun i => (continuous_apply i).comp continuous_snd)
        (fun i => (continuous_apply i).comp continuous_snd)
    · apply continuous_const.mul
      apply continuous_finsetSum Finset.univ
      intro a _
      exact matrixPair_continuous
        (fun i j => (directional_continuous (c.flux_smooth a i j) (c.direction a)).comp continuous_fst)
        (fun i => (continuous_apply i).comp continuous_snd)
        (fun i => (continuous_apply i).comp continuous_snd)
  have hDpos (z : E × (ι → ℝ)) (hz : z ∈ S) : 0 < D z := by
    have hn : ‖z.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
    exact c.mass_pos z.1 z.2 (by intro hz₀; rw [hz₀,norm_zero] at hn; norm_num at hn)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
    (hP.continuousOn.div hD.continuousOn fun z hz => (hDpos z hz).ne')
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro u x hx
  by_cases h : u x = 0
  · simp [energyProduction,massDensity,matrixPair,h]
  · let a := ‖u x‖
    let z := a⁻¹ • u x
    have ha : 0 < a := norm_pos_iff.mpr h
    have hz : (x,z) ∈ S := by
      refine ⟨hx,?_⟩
      simp only [Metric.mem_sphere,dist_zero_right,z,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ha.le)]
      exact inv_mul_cancel₀ ha.ne'
    have hzu : a • z = u x := by
      dsimp only [z]
      rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    have hb := hB (x,z) hz
    change ‖P (x,z)/D (x,z)‖ ≤ B at hb
    rw [Real.norm_eq_abs] at hb
    have hRat : P (x,z)/D (x,z) ≤ max B 0 :=
      (le_abs_self _).trans (hb.trans (le_max_left _ _))
    have hBound := (div_le_iff₀ (hDpos _ hz)).mp hRat
    have hp : c.energyProduction u x = a*a*P (x,z) := by
      simp only [P,energyProduction,← hzu,matrixPair_smul,← Finset.mul_sum]
      ring
    have hd : c.massDensity u x = a*a*D (x,z) := by
      simp only [D,massDensity,← hzu,matrixPair_smul]
    rw [hp,hd,mul_left_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left hBound (mul_self_nonneg _)

/-- The integrated estimate with one constant for every smooth trial
field supported in the same compact set. -/
theorem integral_spatialPair_le_massDensity (c : StationarySymmetricSystem E ι J)
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → ι → ℝ}, (∀ i, ContDiff ℝ ∞ (fun x => u x i)) →
      (∀ x ∉ K, u x = 0) →
      (∫ x, c.spatialPair u u x ∂μ) ≤ C*(∫ x, c.massDensity u x ∂μ) := by
  obtain ⟨C,hC,hbound⟩ := c.energyProduction_le_massDensity_on_compact hK
  refine ⟨C,hC,?_⟩
  intro u hu hs
  have hcu (i : ι) : HasCompactSupport (fun x => u x i) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by
        by_contra h
        exact hx (congrFun (hs x h) i)) hK.isClosed)
  rw [integral_spatialPair_self μ c hu hcu,← integral_const_mul]
  apply integral_mono (energyProduction_integrable μ c hu hcu)
    ((massDensity_integrable μ c hu hcu).const_mul C)
  intro x
  by_cases hx : x ∈ K
  · exact hbound u x hx
  · simp [massDensity,energyProduction,matrixPair,hs x hx]

end StationarySymmetricSystem
end
end ExtremalKerr
