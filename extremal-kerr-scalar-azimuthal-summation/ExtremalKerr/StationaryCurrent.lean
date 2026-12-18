import ExtremalKerr.Wave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A positive current for the spatial operator on the imaginary axis

The multiplier is s u − ∂ᵣu, for a real component of a homogeneous
solution. No axial symmetry is used. The angular component b denotes
(∂φ u)/sin θ on the open chart. We use its continuous extension at
the poles, which need not vanish there.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Set Real

def potential (M s r θ : ℝ) := timeCoeff M r θ * s^2 - 2*M*s
def weight (M s r θ : ℝ) := 2*M*r*s^2 + potential M s r θ / 2

def op (M s r θ z v q rr rp dd pp : ℝ) :=
  delta M r * rr + (2*(r-M) + 4*M*r*s)*v + 2*M*rp +
    dd + cos θ / sin θ * q + pp / sin θ ^ 2 - potential M s r θ*z

def radial (M s r θ z v q b : ℝ) :=
  sin θ * (s * delta M r * z * v - delta M r / 2 * v^2 +
    weight M s r θ * z^2 + q^2 / 2 + b^2 / 2)

def polar (s θ z v q : ℝ) := sin θ * (s*z-v) * q

def axial (M s θ z v b : ℝ) :=
  sin θ * (2*M*s*z*v - M*v^2) + (s*z-v)*b

def radialD (M s r θ z v q b rr rq br : ℝ) :=
  sin θ * (s * (2*(r-M)*z*v + delta M r*(v^2+z*rr)) -
    ((r-M)*v^2 + delta M r*v*rr) + ((r+3*M)*s^2*z^2 + 2*weight M s r θ*z*v) +
    q*rq + b*br)

def polarD (s θ z v q rq dd : ℝ) :=
  cos θ*(s*z-v)*q + sin θ*((s*q-rq)*q+(s*z-v)*dd)

def axialD (M s θ z v p b rp bp : ℝ) :=
  sin θ * (2*M*s*(p*v+z*rp) - 2*M*v*rp) + (s*p-rp)*b + (s*z-v)*bp

def density (M s r θ z v q p b : ℝ) :=
  (s * delta M r + (r-M) + 4*M*r*s)*v^2 + 2*M*s*p*v + s*(q^2 + b^2) +
    (s^3 * timeCoeff M r θ + (r+M)*s^2)*z^2

variable {M s r θ z v q p b rr rq rp dd pp br bp : ℝ}

set_option maxHeartbeats 1200000 in
theorem divergence (hsin : sin θ ≠ 0)
    (hb : b = p / sin θ) (hr : br = rp / sin θ) (ha : bp = pp / sin θ) :
    radialD M s r θ z v q b rr rq br + polarD s θ z v q rq dd +
      axialD M s θ z v p b rp bp =
    sin θ * ((s*z-v) * op M s r θ z v q rr rp dd pp +
      density M s r θ z v q p b) := by
  subst b br bp
  unfold radialD polarD axialD op density weight potential
  field_simp
  ring

theorem coercive (hM : 0 < M) (hs : 0 < s) (hr : M ≤ r) (hb : p = sin θ * b) :
    (s^3 * timeCoeff M r θ + (r+M)*s^2)*z^2 ≤ density M s r θ z v q p b := by
  have hsq : p^2 ≤ b^2 := by
    rw [hb, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.sin_sq_le_one _)
  have h : 0 ≤ s * ((2*M*v+p/2)^2 + 3*p^2/4 + (b^2-p^2) +
      q^2 + 4*M*(r-M)*v^2 + delta M r*v^2) + (r-M)*v^2 := by
    have := sub_nonneg.mpr hsq
    have := sub_nonneg.mpr hr
    unfold delta
    positivity
  unfold density
  linarith only [h]

theorem density_rigid (hM : 0 < M) (hs : 0 < s) (hr : M ≤ r) (hb : p = sin θ * b)
    (hz : density M s r θ z v q p b ≤ 0) : z = 0 := by
  have he := (coercive hM hs hr hb).trans hz
  have hr' := hM.trans_le hr
  have ht : 0 < timeCoeff M r θ := add_pos (rho2_pos hr' M θ) (by positivity)
  by_contra hn
  exact (by positivity : 0 < (s^3 * timeCoeff M r θ + (r+M)*s^2)*z^2).not_ge he

theorem horizon (hM : 0 < M) (hs : 1 ≤ M*s) (hθ : θ ∈ Icc 0 π) :
    0 ≤ radial M s M θ z v q b := by
  have ht := rho2_pos hM M θ
  have hw : 0 ≤ weight M s M θ := by
    unfold weight potential timeCoeff
    nlinarith [mul_nonneg ht.le (sq_nonneg s), mul_nonneg
      (show 0 ≤ M*s by linarith) (sub_nonneg.mpr hs)]
  have := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  simp only [radial, delta, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, zero_div, zero_add]
  positivity

theorem radial_upper (hM : 0 < M) (hs : 0 < s) (hr : M ≤ r) (hθ : θ ∈ Icc 0 π) :
    radial M s r θ z v q b ≤ 5*s^2*r^2*z^2 + q^2/2 + b^2/2 := by
  have h₁ := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have h₂ := sin_le_one θ
  have hw : s^2 * delta M r / 2 + weight M s r θ ≤ 5*s^2*r^2 := by
    unfold weight potential timeCoeff rho2 delta
    have h : M^2 * cos θ ^ 2 ≤ M^2 :=
      mul_le_of_le_one_right (sq_nonneg M) (cos_sq_le_one θ)
    have h' : (r-M)^2 + 4*M*r + (r^2 + M^2*cos θ ^ 2 + 2*M*r) ≤ 10*r^2 := by
      nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hr)]
    nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg s), mul_pos hM hs]
  unfold radial
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h₁)
    (mul_le_of_le_one_left (by positivity) h₂)
  have hd : 0 ≤ delta M r * (v-s*z)^2 := by unfold delta; positivity
  linarith only [hd, mul_le_mul_of_nonneg_right hw (sq_nonneg z)]

end
end ExtremalKerr.Chart.Energy

