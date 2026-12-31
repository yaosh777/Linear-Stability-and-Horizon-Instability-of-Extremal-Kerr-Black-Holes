import ExtremalKerr.RadialWeightedUniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Scalar uniqueness passes to finite angular systems, including repeated eigenvalues. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex MeasureTheory Polynomial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem weighted_sq_map {w : ℝ → ℝ} {u : ℝ → E} (hw : Continuous w)
    (hu : Continuous u) (L : E →L[ℂ] F)
    (hi : Integrable fun t => ‖(w t : ℂ) • u t‖^2) :
    Integrable fun t => ‖(w t : ℂ) • L (u t)‖^2 := by
  have hcont : Continuous (fun t => ‖(w t : ℂ) • L (u t)‖^2) :=
    ((Complex.continuous_ofReal.comp hw).smul (L.continuous.comp hu)).norm.pow 2
  apply (hi.const_mul (‖L‖^2)).mono' hcont.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← L.map_smul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

/-- A square-integrable solution of a finite-dimensional, constant angular system
vanishes if the corresponding scalar equation is unique at every eigenvalue. -/
theorem finite_radial_unique {q : ℝ → ℂ} {w : ℝ → ℝ} (hw : Continuous w)
    (A : E →L[ℂ] E)
    (hscalar : ∀ μ, Module.End.HasEigenvalue A.toLinearMap μ → ∀ {u v : ℝ → ℂ},
      Solves (fun y => q y - μ) u v →
      Integrable (fun y => ‖(w y:ℂ) * u y‖^2) → u = 0)
    {u v : ℝ → E} (hu : ∀ y, HasDerivAt u (v y) y)
    (hv : ∀ y, HasDerivAt v (A (u y) - q y • u y) y)
    (hi : Integrable fun y => ‖(w y:ℂ) • u y‖^2) : u = 0 ∧ v = 0 := by
  classical
  let D : Module.End ℂ E := A.toLinearMap
  let p : Multiset ℂ → ℂ[X] := fun s => (s.map fun μ => X - C μ).prod
  have hInd (s : Multiset ℂ) (hs : ∀ μ ∈ s, D.HasEigenvalue μ)
      (f g : ℝ → E) (hf : ∀ y, HasDerivAt f (g y) y)
      (hg : ∀ y, HasDerivAt g (A (f y) - q y • f y) y)
      (hI : Integrable fun y => ‖(w y:ℂ) • f y‖^2)
      (hz : ∀ y, aeval D (p s) (f y) = 0) : f = 0 := by
    induction s using Multiset.induction_on generalizing f g with
    | empty =>
      funext y
      simpa [p] using hz y
    | cons μ s ih =>
      let B : E →L[ℂ] E := A - μ • ContinuousLinearMap.id ℂ E
      have hB (x : E) : B x = A x - μ • x := rfl
      have hComm (x : E) : B (A x) = A (B x) := by
        rw [hB,hB,map_sub,map_smul]
      have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
      have hfB (y : ℝ) : HasDerivAt (fun t => B (f t)) (B (g y)) y :=
        (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hf y)
      have hgB (y : ℝ) : HasDerivAt (fun t => B (g t))
          (A (B (f y)) - q y • B (f y)) y := by
        have h := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hg y)
        apply h.congr_deriv
        change B (A (f y) - q y • f y) = _
        rw [map_sub,map_smul,hComm]
      have hzB (y : ℝ) : aeval D (p s) (B (f y)) = 0 := by
        have he := hz y
        rw [show p (μ ::ₘ s) = p s * (X-C μ) by simp [p,mul_comm],
          map_mul,map_sub,aeval_X,aeval_C] at he
        simpa [hB,D,Algebra.algebraMap_eq_smul_one] using he
      have h0 := ih (fun ν hν => hs ν (Multiset.mem_cons_of_mem hν))
        (fun t => B (f t)) (fun t => B (g t)) hfB hgB (weighted_sq_map hw hfc B hI) hzB
      have hAf (y : ℝ) : A (f y) = μ • f y := by
        have he : B (f y) = 0 := congrFun h0 y
        exact sub_eq_zero.mp (by simpa only [hB] using he)
      have hμ := hs μ (Multiset.mem_cons_self _ _)
      have heval (L : E →L[ℂ] ℂ) : (fun y => L (f y)) = 0 := by
        apply hscalar μ hμ
        · constructor
          · intro y
            exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hf y)
          · intro y
            have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hg y)
            apply h.congr_deriv
            change L (A (f y) - q y • f y) = _
            rw [hAf,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
            ring
        · simpa only [smul_eq_mul] using weighted_sq_map hw hfc L hI
      funext y
      by_contra hy
      obtain ⟨L, hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hy
      exact hL (congrFun (heval L) y)
  have hEigen : ∀ μ ∈ D.charpoly.roots, D.HasEigenvalue μ := by
    intro μ hμ
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly D μ).mpr
      ((mem_roots (LinearMap.charpoly_monic D).ne_zero).mp hμ)
  have hp : p D.charpoly.roots = D.charpoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (LinearMap.charpoly_monic D)
      (IsAlgClosed.card_roots_eq_natDegree)
  have hu₀ := hInd D.charpoly.roots hEigen u v hu hv hi (fun y => by
    rw [hp,LinearMap.aeval_self_charpoly,LinearMap.zero_apply])
  refine ⟨hu₀,funext fun y => ?_⟩
  have hy := hu y
  rw [hu₀] at hy
  exact hy.unique (hasDerivAt_const y (0:E))

end
end ExtremalKerr.Radial
