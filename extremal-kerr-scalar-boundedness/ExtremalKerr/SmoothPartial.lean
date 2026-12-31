import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import ExtremalKerr.RotationJet

/-! # Coordinate derivatives of smooth functions and symmetry of mixed derivatives -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

open scoped ContDiff

abbrev Smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  { f : E → ℝ // ContDiff ℝ ∞ f }

namespace Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_smooth (u : Smooth E) : ContDiff ℝ ∞ (fderiv ℝ u.val) :=
  u.property.fderiv_right (by simp)

def atVec (u : Smooth E) (v : E) : Smooth E :=
  ⟨fun x => fderiv ℝ u.val x v, (deriv_smooth u).clm_apply contDiff_const⟩

theorem gradient (u : Smooth E) (x : E) :
    HasFDerivAt u.val (fderiv ℝ u.val x) x :=
  (u.property.differentiable (by simp) x).hasFDerivAt

theorem second (u : Smooth E) (v w x : E) :
    ((u.atVec w).atVec v).val x = fderiv ℝ (fderiv ℝ u.val) x v w := by
  change fderiv ℝ (fun y => fderiv ℝ u.val y ((fun _ : E => w) y)) x v = _
  rw [fderiv_clm_apply ((deriv_smooth u).differentiable (by simp) x)
    (differentiableAt_const (c := w))]
  simp

theorem exchange (u : Smooth E) (v w x : E) :
    ((u.atVec w).atVec v).val x = ((u.atVec v).atVec w).val x := by
  rw [second,second]
  exact (u.property.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

def cm (u : Smooth E) : C(E,ℝ) := ⟨u.val,u.property.continuous⟩

def eT : Event := (1,0,0,0)
def eR : Event := (0,1,0,0)
def eD : Event := (0,0,1,0)
def eA : Event := (0,0,0,1)

theorem jet (u : Smooth Event) (x : Event) :
    Partial u.val x ((u.atVec eT).val x) ((u.atVec eR).val x)
      ((u.atVec eD).val x) ((u.atVec eA).val x) := by
  have h₁ := (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h₂ := (hasDerivAt_const x.2.1 x.1).prodMk
    ((hasDerivAt_id' x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
  have h₃ := (hasDerivAt_const x.2.2.1 x.1).prodMk
    ((hasDerivAt_const x.2.2.1 x.2.1).prodMk ((hasDerivAt_id' x.2.2.1).prodMk
      (hasDerivAt_const x.2.2.1 x.2.2.2)))
  have h₄ := (hasDerivAt_const x.2.2.2 x.1).prodMk
    ((hasDerivAt_const x.2.2.2 x.2.1).prodMk ((hasDerivAt_const x.2.2.2 x.2.2.1).prodMk
      (hasDerivAt_id' x.2.2.2)))
  exact ⟨(u.gradient x).comp_hasDerivAt x.1 h₁,
    (u.gradient x).comp_hasDerivAt x.2.1 h₂,
    (u.gradient x).comp_hasDerivAt x.2.2.1 h₃,
    (u.gradient x).comp_hasDerivAt x.2.2.2 h₄⟩

end Smooth

end
end ExtremalKerr.Chart.Energy.Frame
