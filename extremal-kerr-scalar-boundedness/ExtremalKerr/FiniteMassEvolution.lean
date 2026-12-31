import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Global finite-dimensional evolution for a positive Galerkin mass
matrix, with the energy estimate in that same mass norm. -/

namespace ExtremalKerr
noncomputable section
open Matrix NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic energy in a mass matrix. -/
def massMatrixEnergy (G : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  u ⬝ᵥ (G *ᵥ u)

theorem hasDerivAt_massMatrixEnergy {G : Matrix ι ι ℝ} (hG : G.IsSymm)
    {u : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => massMatrixEnergy G (u s)) (2*(u t ⬝ᵥ (G *ᵥ v))) t := by
  let A : (ι → ℝ) →L[ℝ] ι → ℝ := G.toLin'.toContinuousLinearMap
  have hAu : HasDerivAt (fun s => G *ᵥ u s) (G *ᵥ v) t := by
    exact A.hasFDerivAt.comp_hasDerivAt t hu
  have h (i : ι) : HasDerivAt (fun s => u s i*(G *ᵥ u s) i)
      (v i*(G *ᵥ u t) i+u t i*(G *ᵥ v) i) t :=
    ((hasDerivAt_pi.mp hu) i).mul ((hasDerivAt_pi.mp hAu) i)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  apply hd.congr_deriv
  rw [Finset.sum_add_distrib]
  change v ⬝ᵥ (G *ᵥ u t)+u t ⬝ᵥ (G *ᵥ v) = _
  rw [hG.dotProduct_mulVec_comm, two_mul]

/-- The finite-dimensional stationary equation `G u' = L u` has a
solution for all real times given by the operator exponential. -/
theorem exists_massMatrixEvolution (G L : Matrix ι ι ℝ) (hG : G.PosDef) (u₀ : ι → ℝ) :
    ∃ u : ℝ → ι → ℝ, u 0 = u₀ ∧
      ∀ t, HasDerivAt u ((G⁻¹*L) *ᵥ u t) t ∧ G *ᵥ ((G⁻¹*L) *ᵥ u t) = L *ᵥ u t := by
  let A : (ι → ℝ) →L[ℝ] ι → ℝ := (G⁻¹*L).toLin'.toContinuousLinearMap
  let u : ℝ → ι → ℝ := fun t => exp (t • A) u₀
  refine ⟨u,by simp [u],?_⟩
  intro t
  have hd := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t u₀)
  refine ⟨?_,?_⟩
  · simpa [u,A,Matrix.toLin'_apply] using hd
  · rw [mulVec_mulVec,mul_nonsing_inv_cancel_left G L ((isUnit_iff_isUnit_det G).mp hG.isUnit)]

/-- A bound on the stationary energy production gives the exponential
energy estimate for every solution of the mass-matrix equation. -/
theorem massMatrixEvolution_energy_le {G L : Matrix ι ι ℝ} (hG : G.IsSymm)
    {C : ℝ} (hL : ∀ v, v ⬝ᵥ (L *ᵥ v) ≤ C*massMatrixEnergy G v)
    {u : ℝ → ι → ℝ} {du : ℝ → ι → ℝ}
    (hu : ∀ t, HasDerivAt u (du t) t) (he : ∀ t, G *ᵥ du t = L *ᵥ u t) {t : ℝ} (ht : 0 ≤ t) :
    massMatrixEnergy G (u t) ≤ Real.exp (2*C*t)*massMatrixEnergy G (u 0) := by
  let E (s : ℝ) := massMatrixEnergy G (u s)
  let W (s : ℝ) := Real.exp (-(2*C)*s)*E s
  have hE (s : ℝ) : HasDerivAt E (2*(u s ⬝ᵥ (L *ᵥ u s))) s :=
    he s ▸ hasDerivAt_massMatrixEnergy hG (hu s)
  have hW (s : ℝ) : HasDerivAt W
      (Real.exp (-(2*C)*s)*(2*(u s ⬝ᵥ (L *ᵥ u s))-2*C*E s)) s := by
    have h := (((hasDerivAt_id' s).const_mul (-(2*C))).exp).mul (hE s)
    convert h using 1
    ring
  have ha : Antitone W := antitone_of_deriv_nonpos
    (fun s => (hW s).differentiableAt) fun s => by
      rw [(hW s).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith only [hL (u s)]
  have hh := ha ht
  change Real.exp (-(2*C)*t)*E t ≤ Real.exp (-(2*C)*0)*E 0 at hh
  rw [mul_zero,Real.exp_zero,one_mul,neg_mul,Real.exp_neg,inv_mul_eq_div] at hh
  exact mul_comm (E 0) _ ▸ (div_le_iff₀ (Real.exp_pos _)).mp hh

end
end ExtremalKerr
