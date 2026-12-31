import ExtremalKerr.StationarySystemCutoff
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Inversion of the time matrix and the symmetric formulation
for the state multiplied by that matrix. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Matrix Set
open scoped ContDiff NNReal

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [Fintype J]

omit [DecidableEq ι] in
private theorem matrixPair_self_eq_dotProduct (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    matrixPair A u u = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [matrixPair,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp

omit [Fintype J] in
/-- The time coefficient is positive definite as a real matrix. -/
theorem mass_posDef (c : StationarySymmetricSystem E ι J) (x : E) : (c.mass x).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · show (c.mass x)ᴴ = c.mass x
    ext i j
    simp [Matrix.conjTranspose_apply,c.mass_symm x j i]
  · intro u hu
    rw [← matrixPair_self_eq_dotProduct]
    exact c.mass_pos x u hu

/-- The inverse of the positive time coefficient. -/
def inverseMass (c : StationarySymmetricSystem E ι J) (x : E) : Matrix ι ι ℝ :=
  (c.mass x)⁻¹

theorem inverseMass_posDef (c : StationarySymmetricSystem E ι J) (x : E) :
    (c.inverseMass x).PosDef := (c.mass_posDef x).inv

theorem mass_mul_inverseMass (c : StationarySymmetricSystem E ι J) (x : E) :
    c.mass x*c.inverseMass x = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (c.mass_posDef x).isUnit)

theorem inverseMass_mul_mass (c : StationarySymmetricSystem E ι J) (x : E) :
    c.inverseMass x*c.mass x = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (c.mass_posDef x).isUnit)

private theorem determinant_smooth {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) :
    ContDiff ℝ ∞ (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hA (σ i) i)

omit [DecidableEq ι] in
private theorem matrix_mul_smooth {A B : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℝ ∞ (fun x => B x i j)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => (A x*B x) i j) := by
  simp_rw [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

/-- The entries of the inverse time coefficient are smooth in the
spatial variables. -/
theorem inverseMass_smooth (c : StationarySymmetricSystem E ι J) (i j : ι) :
    ContDiff ℝ ∞ (fun x => c.inverseMass x i j) := by
  simp_rw [inverseMass,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((determinant_smooth c.mass_smooth).inv fun x =>
    ((Matrix.isUnit_iff_isUnit_det _).mp (c.mass_posDef x).isUnit).ne_zero).mul ?_
  apply determinant_smooth
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_apply,ite_true]
    exact contDiff_const
  · simpa only [Matrix.updateRow_apply,ite_eq_right hk] using c.mass_smooth k l

theorem inverseMass_transpose (c : StationarySymmetricSystem E ι J) (x : E) :
    (c.inverseMass x)ᵀ = c.inverseMass x := by
  have h := (c.inverseMass_posDef x).isHermitian
  change (c.inverseMass x)ᴴ = c.inverseMass x at h
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Spatial coefficients for the equation with identity time coefficient
in the state variable (v=A^0u). -/
def normalizedFlux (c : StationarySymmetricSystem E ι J) (a : J) (x : E) : Matrix ι ι ℝ :=
  c.flux a x*c.inverseMass x

/-- Zeroth-order coefficient after differentiating the inverse time
coefficient in the change of state variable. -/
def normalizedLower (c : StationarySymmetricSystem E ι J) (x : E) : Matrix ι ι ℝ :=
  c.lower x*c.inverseMass x -
    ∑ a, c.flux a x * Matrix.of (fun i j => directional (c.direction a) (fun y => c.inverseMass y i j) x)

theorem normalizedFlux_smooth (c : StationarySymmetricSystem E ι J) (a : J) (i j : ι) :
    ContDiff ℝ ∞ (fun x => c.normalizedFlux a x i j) :=
  matrix_mul_smooth (c.flux_smooth a) c.inverseMass_smooth i j

theorem normalizedLower_smooth (c : StationarySymmetricSystem E ι J) (i j : ι) :
    ContDiff ℝ ∞ (fun x => c.normalizedLower x i j) := by
  simp only [normalizedLower,Matrix.sub_apply,Matrix.sum_apply]
  refine (matrix_mul_smooth c.lower_smooth c.inverseMass_smooth i j).sub ?_
  apply ContDiff.sum
  intro a _
  apply matrix_mul_smooth (c.flux_smooth a)
  intro k l
  exact ((c.inverseMass_smooth k l).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Multiplication by the inverse time matrix symmetrizes the
normalized spatial coefficients without changing their regularity. -/
def normalizedSymmetricSystem (c : StationarySymmetricSystem E ι J) :
    StationarySymmetricSystem E ι J where
  direction := c.direction
  mass := c.inverseMass
  flux a x := c.inverseMass x*c.normalizedFlux a x
  lower x := c.inverseMass x*c.normalizedLower x
  mass_symm x i j := congrFun (congrFun (c.inverseMass_transpose x) j) i
  flux_symm a x i j := by
    have hA : (c.flux a x)ᵀ = c.flux a x := by
      ext k l
      exact c.flux_symm a x l k
    have he : (c.inverseMass x*c.normalizedFlux a x)ᵀ =
        c.inverseMass x*c.normalizedFlux a x := by
      simp only [normalizedFlux,Matrix.transpose_mul,hA,c.inverseMass_transpose,Matrix.mul_assoc]
    exact congrFun (congrFun he j) i
  mass_pos x u hu := by
    change 0 < matrixPair (c.inverseMass x) u u
    rw [matrixPair_self_eq_dotProduct]
    exact (c.inverseMass_posDef x).dotProduct_mulVec_pos hu
  mass_smooth := c.inverseMass_smooth
  flux_smooth a := matrix_mul_smooth c.inverseMass_smooth (c.normalizedFlux_smooth a)
  lower_smooth := matrix_mul_smooth c.inverseMass_smooth c.normalizedLower_smooth

/-- The normalized symmetric formulation preserves the constant
coefficients outside the cutoff region. -/
theorem ConstantOutside.normalizedSymmetricSystem (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hc : c.ConstantOutside S) : c.normalizedSymmetricSystem.ConstantOutside S := by
  have hb (x : E) (hx : x ∉ S) : c.inverseMass x = 1 := by
    simp [inverseMass,hc.mass_eq_one x hx]
  refine ⟨hb,fun a x hx => ?_,fun x hx => ?_⟩
  · change c.inverseMass x*c.normalizedFlux a x = 0
    simp [normalizedFlux,hc.flux_eq_zero a x hx]
  · change c.inverseMass x*c.normalizedLower x = 0
    simp [normalizedLower,hc.lower_eq_zero x hx,hc.flux_eq_zero _ x hx]

/-- The normalized principal coefficients of a cutoff system have
the global Lipschitz bounds needed in the Friedrichs estimate. -/
theorem ConstantOutside.normalizedFlux_lipschitz [FiniteDimensional ℝ E]
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S)
    (hc : c.ConstantOutside S) :
    ∃ L : J → ι → ι → ℝ≥0,
      ∀ a i j, LipschitzWith (L a i j) (fun x => c.normalizedFlux a x i j) := by
  choose L hL using fun a i j => exists_lipschitzWith_of_constantOutside
    (c.normalizedFlux_smooth a i j) hS 0 (fun x hx => by
      simp [normalizedFlux,hc.flux_eq_zero a x hx])
  exact ⟨L,hL⟩

end
end ExtremalKerr.StationarySymmetricSystem
