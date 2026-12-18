import ExtremalKerr.Current

/-! The complex radial ray in Appendix A.

Write a = exp(i α), b = exp(i β), u = exp(i ψ) and p = |ζ|.
Only u² = ab and the upper half-circle signs are used in the current identity.
-/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology

def angularValue (M m E S : ℝ) (ζ : ℂ) : ℂ :=
  E + (M : ℂ)^2 * ζ^2 * S - 2 * M * m * ζ

def rayPotential (M m E S p A : ℝ) (a u : ℂ) : ℂ :=
  (u * A + 2 * M * ((p : ℂ)*a))^2 - angularValue M m E S (p*a) - 1/4

/-- Algebraic rotation of the radial coefficient, including the angular
eigenvalue paired with the complex conjugate eigenfunction. -/
theorem rotate (M m E S p A : ℝ) {a b u : ℂ}
    (ha : conj a * a = 1) (hu : u^2 = a*b) :
    conj a * rayPotential M m E S p A a u =
    ((A^2 : ℝ) : ℂ) * b + ((4*M*p*A : ℝ) : ℂ) * u +
    (((4-S)*M^2*p^2 : ℝ) : ℂ) * a + ((2*M*m*p : ℝ) : ℂ) - ((E+1/4 : ℝ) : ℂ) * conj a := by
  have h1 : conj a * u^2 = b := by rw [hu, ← mul_assoc, ha, one_mul]
  have h2 : conj a * a^2 = a := by rw [sq, ← mul_assoc, ha, one_mul]
  unfold rayPotential angularValue
  push_cast
  calc
    _ = (A:ℂ)^2 * (conj a * u^2) +
        4 * M * p * A * u * (conj a * a) +
        (4-S) * (M:ℂ)^2 * (p:ℂ)^2 * (conj a * a^2) +
        2 * M * m * p * (conj a * a) - (E + 1/4 : ℂ) * conj a := by ring
    _ = _ := by rw [h1,h2,ha]; ring

theorem ray_identity (M m E S p A : ℝ) {a b u : ℂ}
    (ha : conj a * a = 1) (hu : u^2 = a*b) :
    (conj a * rayPotential M m E S p A a u).im =
      A^2*b.im + 4*M*p*A*u.im + ((4-S)*M^2*p^2+E+1/4)*a.im := by
  rw [rotate M m E S p A ha hu]
  simp only [add_im, sub_im, mul_im, ofReal_re, ofReal_im, conj_im, zero_mul, add_zero]
  ring

theorem ray_positive {M m E S p A : ℝ} {a b u : ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1) (hp : 0 < p) (hA : 0 < A)
    (ha : conj a * a = 1) (hu : u^2 = a*b)
    (hα : 0 ≤ a.im) (hβ : 0 ≤ b.im) (hψ : 0 < u.im) :
    0 < (conj a * rayPotential M m E S p A a u).im := by
  rw [ray_identity M m E S p A ha hu]
  have hc : 0 < 4-S := by linarith
  positivity

theorem ray_zero {M m E S p : ℝ} {a b u : ℂ} {A : ℝ → ℝ} {w v : ℝ → ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1) (hp : 0 < p) (hA : ∀ t, 0 < A t)
    (ha : conj a * a = 1) (hu : u^2 = a*b)
    (hα : 0 ≤ a.im) (hβ : 0 ≤ b.im) (hψ : 0 < u.im)
    (h : Solves (fun t => rayPotential M m E S p (A t) a u) w v)
    (hl : Tendsto (fun t => current (conj a) (w t) (v t)) atBot (𝓝 0))
    (hr : Tendsto (fun t => current (conj a) (w t) (v t)) atTop (𝓝 0)) :
    w = 0 ∧ v = 0 := by
  apply zero_of_current_limits h _ _ hl hr
  · rw [conj_im]
    exact neg_nonpos.mpr hα
  · intro t
    exact ray_positive hM hE hS hp (hA t) ha hu hα hβ hψ

end
end ExtremalKerr.Radial

