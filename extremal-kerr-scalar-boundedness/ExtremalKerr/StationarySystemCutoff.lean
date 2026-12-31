import ExtremalKerr.GalerkinSlabEnergy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Compactly supported coefficient perturbations of the identity
time matrix for the local symmetric-system argument. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Set Matrix
open scoped ContDiff NNReal

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [Fintype J]

omit [Fintype J] [DecidableEq ι] in
theorem matrixPair_add_coefficients (A B : Matrix ι ι ℝ) (u v : ι → ℝ) :
    matrixPair (A+B) u v = matrixPair A u v + matrixPair B u v := by
  simp only [matrixPair,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

omit [Fintype J] [DecidableEq ι] in
theorem matrixPair_smul_coefficients (a : ℝ) (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    matrixPair (a • A) u v = a*matrixPair A u v := by
  simp only [matrixPair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
theorem matrixPair_one_self (u : ι → ℝ) :
    matrixPair (1 : Matrix ι ι ℝ) u u = ∑ i, (u i)^2 := by
  simp [matrixPair,Matrix.one_apply,mul_ite,ite_mul,pow_two]

/-- Interpolate the time coefficient with the identity and cut off the
spatial and zeroth-order coefficients. -/
def cutoffSystem (c : StationarySymmetricSystem E ι J) (χ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, χ x ∈ Icc 0 1) : StationarySymmetricSystem E ι J where
  direction := c.direction
  mass x := χ x • c.mass x + (1-χ x) • (1 : Matrix ι ι ℝ)
  flux a x := χ x • c.flux a x
  lower x := χ x • c.lower x
  mass_symm x i j := by
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,c.mass_symm x i j,Matrix.one_apply]
    by_cases h : i = j
    · subst j
      rfl
    · simp only [ite_eq_right h,ite_eq_right (Ne.symm h)]
  flux_symm a x i j := by rw [Matrix.smul_apply,Matrix.smul_apply,c.flux_symm a x i j]
  mass_pos x u hu := by
    change 0 < matrixPair (χ x • c.mass x + (1-χ x) • (1 : Matrix ι ι ℝ)) u u
    rw [matrixPair_add_coefficients,matrixPair_smul_coefficients,matrixPair_smul_coefficients,
      matrixPair_one_self]
    have hp : 0 < matrixPair (c.mass x) u u := c.mass_pos x u hu
    have hu' : ∃ i, u i ≠ 0 := by
      by_contra h
      exact hu (funext fun i => by
        by_contra hi
        exact h ⟨i,hi⟩)
    obtain ⟨i,hi⟩ := hu'
    have hs : 0 < ∑ j, (u j)^2 := Finset.sum_pos' (fun j _ => sq_nonneg (u j))
      ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
    by_cases hx : χ x = 0
    · simpa [hx] using hs
    · exact add_pos_of_pos_of_nonneg (mul_pos ((h01 x).1.lt_of_ne (Ne.symm hx)) hp)
        (mul_nonneg (sub_nonneg.mpr (h01 x).2) hs.le)
  mass_smooth i j := (hχ.mul (c.mass_smooth i j)).add
    ((contDiff_const.sub hχ).mul contDiff_const)
  flux_smooth a i j := hχ.mul (c.flux_smooth a i j)
  lower_smooth i j := hχ.mul (c.lower_smooth i j)

/-- Outside the comparison region the time matrix is the identity
and the other matrices vanish. -/
structure ConstantOutside (c : StationarySymmetricSystem E ι J) (S : Set E) : Prop where
  mass_eq_one : ∀ x ∉ S, c.mass x = 1
  flux_eq_zero : ∀ a x, x ∉ S → c.flux a x = 0
  lower_eq_zero : ∀ x ∉ S, c.lower x = 0

variable [FiniteDimensional ℝ E]

/-- The cutoff coefficients agree with the original coefficients on
an open neighborhood of the given compact set. The transition takes
place in a larger compact set where positivity is preserved. -/
theorem exists_cutoffSystem (c : StationarySymmetricSystem E ι J) {K : Set E} (hK : IsCompact K) :
    ∃ (U S : Set E) (c' : StationarySymmetricSystem E ι J),
      IsOpen U ∧ K ⊆ U ∧ IsCompact S ∧ c'.ConstantOutside S ∧ c'.direction = c.direction ∧
      ∀ x ∈ U, c'.mass x = c.mass x ∧ (∀ a, c'.flux a x = c.flux a x) ∧ c'.lower x = c.lower x := by
  obtain ⟨R,hR,hKR⟩ := exists_compact_superset hK
  obtain ⟨S,hS,hRS⟩ := exists_compact_superset hR
  obtain ⟨χ,hχ,h01,hχsupport,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hR.isClosed hRS
  let c' := c.cutoffSystem χ hχ (fun x => h01 ⟨x,rfl⟩)
  have hzero (x : E) (hx : x ∉ S) : χ x = 0 := by
    by_contra hc
    have hh : x ∈ Function.support χ := hc
    rw [hχsupport] at hh
    exact hx (interior_subset hh)
  refine ⟨interior R,S,c',isOpen_interior,hKR,hS,?_,rfl,?_⟩
  · exact ⟨fun x hx => by simp [c',cutoffSystem,hzero x hx],
      fun a x hx => by simp [c',cutoffSystem,hzero x hx],
      fun x hx => by simp [c',cutoffSystem,hzero x hx]⟩
  · intro x hx
    have hx' := (hχone x).mp (interior_subset hx)
    simp [c',cutoffSystem,hx']

omit [Fintype J] [FiniteDimensional ℝ E] in
/-- The cutoff system is uniformly coercive on the whole spatial
domain. The estimate uses compact-set coercivity where the
coefficients vary and the exact Euclidean quadratic form elsewhere. -/
theorem ConstantOutside.uniform_mass (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x (v : EuclideanSpace ℝ ι),
      ‖v‖^2 ≤ D*matrixPair (c.mass x) v.ofLp v.ofLp := by
  obtain ⟨A,_,hA⟩ := c.euclidean_sq_le_mass_on_compact hS
  let D := max A 1
  have hD : 1 ≤ D := le_max_right _ _
  refine ⟨D,hD,fun x v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp [matrixPair]
  have hQ : 0 ≤ matrixPair (c.mass x) v.ofLp v.ofLp :=
    (c.mass_pos x _ (fun h => hv (WithLp.ofLp_injective _ h))).le
  by_cases hx : x ∈ S
  · exact (hA x hx v).trans (mul_le_mul_of_nonneg_right (le_max_left A 1) hQ)
  · rw [hc.mass_eq_one x hx,matrixPair_one_self,← EuclideanSpace.real_norm_sq_eq v]
    exact le_mul_of_one_le_left (sq_nonneg _) hD

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem compactSupport_of_zeroOutside {S : Set E} (hS : IsCompact S)
    {g : E → ℝ} (hg : ∀ x ∉ S, g x = 0) : HasCompactSupport g :=
  hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun x hx => by_contra fun h => hx (hg x h)) hS.isClosed)

omit [FiniteDimensional ℝ E] in
/-- Every smooth scalar coefficient that is constant outside a compact
set has a global Lipschitz constant. -/
theorem exists_lipschitzWith_of_constantOutside {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {S : Set E} (hS : IsCompact S) (b : ℝ) (h : ∀ x ∉ S, g x = b) :
    ∃ L : ℝ≥0, LipschitzWith L g := by
  have hs : HasCompactSupport (fun x => g x-b) :=
    compactSupport_of_zeroOutside hS (fun x hx => sub_eq_zero.mpr (h x hx))
  obtain ⟨L,hL⟩ := (hg.sub contDiff_const).lipschitzWith_of_hasCompactSupport hs (by simp)
  refine ⟨L,?_⟩
  have he : g = fun x => (g x-b)+b := by funext x; ring
  rw [he]
  simpa only [add_zero] using hL.add (LipschitzWith.const b)

omit [Fintype J] [FiniteDimensional ℝ E] in
/-- The spatial flux entries of a cutoff system satisfy the
global Lipschitz hypothesis of the matrix Friedrichs estimate. -/
theorem ConstantOutside.flux_lipschitz (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ L : J → ι → ι → ℝ≥0, ∀ a i j, LipschitzWith (L a i j) (fun x => c.flux a x i j) := by
  choose L hL using fun a i j => exists_lipschitzWith_of_constantOutside
    (c.flux_smooth a i j) hS 0 (fun x hx => by rw [hc.flux_eq_zero a x hx]; rfl)
  exact ⟨L,hL⟩

end
end ExtremalKerr.StationarySymmetricSystem
