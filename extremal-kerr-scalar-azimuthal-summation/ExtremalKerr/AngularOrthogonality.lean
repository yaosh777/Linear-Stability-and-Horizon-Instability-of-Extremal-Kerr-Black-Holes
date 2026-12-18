import ExtremalKerr.AngularPolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Orthogonality of the fixed-mode angular polynomials in their Jacobi weight. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Polynomial Set MeasureTheory

def polynomialWeight (m : ℤ) : ℝ[X] := (1-X^2)^m.natAbs
def polynomialFlux (m : ℤ) (p : ℝ[X]) : ℝ[X] := (1-X^2)^(m.natAbs+1)*p.derivative

theorem polynomialFlux_derivative (m : ℤ) (p : ℝ[X]) :
    polynomialWeight m * jacobiOperator m p =
      -(polynomialFlux m p).derivative + C ((m.natAbs:ℝ)*((m.natAbs:ℝ)+1)) * (polynomialWeight m*p) := by
  have hd : ((1-X^2 : ℝ[X])^(m.natAbs+1)).derivative =
      C ((m.natAbs:ℝ)+1)*(1-X^2)^m.natAbs*(-2*X) := by
    rw [derivative_pow]
    simp only [show m.natAbs+1-1 = m.natAbs by omega,derivative_sub,derivative_one,derivative_X_sq,zero_sub,
      Nat.cast_add,Nat.cast_one,map_ofNat]
    ring
  unfold polynomialWeight polynomialFlux
  rw [derivative_mul,hd,pow_succ (1-X^2 : ℝ[X]) m.natAbs]
  simp only [jacobiOperator_apply,map_mul,map_add,map_one,map_ofNat]
  ring

theorem jacobi_wr_deriv (m : ℤ) (p q : ℝ[X]) :
    (p*polynomialFlux m q-q*polynomialFlux m p).derivative =
      polynomialWeight m * (q*jacobiOperator m p-p*jacobiOperator m q) := by
  calc
    _ = p*(polynomialFlux m q).derivative-q*(polynomialFlux m p).derivative := by
      simp only [derivative_sub,derivative_mul]
      unfold polynomialFlux
      ring
    _ = q*(polynomialWeight m*jacobiOperator m p)-p*(polynomialWeight m*jacobiOperator m q) := by
      rw [polynomialFlux_derivative,polynomialFlux_derivative]
      ring
    _ = _ := by ring

theorem jacobi_boundary_pairing (m : ℤ) (p q : ℝ[X]) :
    (∫ x in (-1:ℝ)..1, (polynomialWeight m * (q*jacobiOperator m p-p*jacobiOperator m q)).eval x) = 0 := by
  rw [← jacobi_wr_deriv]
  let W := p*polynomialFlux m q-q*polynomialFlux m p
  change (∫ x in (-1:ℝ)..1, W.derivative.eval x) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) W.continuous.continuousOn
    (fun x _ => W.hasDerivAt x) (W.derivative.continuous.intervalIntegrable _ _)]
  simp [W,polynomialFlux,eval_pow,pow_succ]

theorem jacobiPolynomial_orthogonal (m : ℤ) (i j : ℕ) (h : i ≠ j) :
    (∫ x in (-1:ℝ)..1, (1-x^2)^m.natAbs*(jacobiPolynomial m i).eval x*(jacobiPolynomial m j).eval x) = 0 := by
  let p := jacobiPolynomial m i
  let q := jacobiPolynomial m j
  have hn : sphericalValue m i-sphericalValue m j ≠ 0 :=
    sub_ne_zero.mpr (fun he => h ((sphericalValue_strictMono m).injective he))
  have hJ := jacobi_boundary_pairing m p q
  change (∫ x in (-1:ℝ)..1, (polynomialWeight m * (q*jacobiOperator m (jacobiPolynomial m i)-
    p*jacobiOperator m (jacobiPolynomial m j))).eval x) = 0 at hJ
  rw [jacobiPolynomial_eigen,jacobiPolynomial_eigen] at hJ
  have hEq (x : ℝ) : (polynomialWeight m*(q*(sphericalValue m i • p)-
      p*(sphericalValue m j • q))).eval x =
      (sphericalValue m i-sphericalValue m j)*((1-x^2)^m.natAbs*p.eval x*q.eval x) := by
    simp only [polynomialWeight,eval_mul,eval_pow,eval_sub,eval_one,eval_X,smul_eq_C_mul,eval_C]
    ring
  have hJ' := (intervalIntegral.integral_congr (fun (x : ℝ) (_ : x ∈ uIcc (-1:ℝ) 1) =>
    (hEq x).symm)).trans hJ
  rw [intervalIntegral.integral_const_mul] at hJ'
  exact (mul_eq_zero.mp hJ').resolve_left hn

end
end ExtremalKerr.AngularSpectral
