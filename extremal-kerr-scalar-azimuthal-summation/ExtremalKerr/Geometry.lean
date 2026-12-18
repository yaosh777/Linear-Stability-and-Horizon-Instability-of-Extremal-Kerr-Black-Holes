import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ingoing extremal Kerr chart

Here M > 0 and a = M. A prime on an angular coordinate is a velocity,
not a covector component. The metric formula before completing squares
is the ingoing Kerr line element with dv = dτ + dr. We do not require
division by sin θ for the radial estimate.
-/

namespace ExtremalKerr

noncomputable section
open Real

def rho2 (M r θ : ℝ) : ℝ := r^2 + M^2 * cos θ ^ 2
def delta (M r : ℝ) : ℝ := (r - M)^2
def cross (M r θ : ℝ) : ℝ := 2*M*r / rho2 M r θ
def lapseInvSq (M r θ : ℝ) : ℝ := 1 + cross M r θ
def radialInv (M r θ : ℝ) : ℝ := delta M r / rho2 M r θ

theorem rho2_pos {r : ℝ} (hr : 0 < r) (M θ : ℝ) : 0 < rho2 M r θ := by
  unfold rho2
  positivity

theorem cross_pos {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (θ : ℝ) :
    0 < cross M r θ :=
  div_pos (by positivity) (rho2_pos hr M θ)

theorem lapse_pos {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (θ : ℝ) :
    0 < lapseInvSq M r θ :=
  add_pos one_pos (cross_pos hM hr θ)

/-- Inverse metric on covectors p dv + q dr. -/
def inverseVR (M r θ p q : ℝ) : ℝ :=
  (M^2 * sin θ ^ 2 * p^2 + 2 * (r^2 + M^2) * p*q + delta M r * q^2) /
    rho2 M r θ

/-- The temporal covector is dv - dr, including on r = M. -/
theorem time_norm {r : ℝ} (hr : 0 < r) (M θ : ℝ) :
    inverseVR M r θ 1 (-1) = -1 - 2*M*r / rho2 M r θ := by
  have hρ := rho2_pos hr M θ
  unfold inverseVR delta
  field_simp
  unfold rho2
  nlinarith [congrArg (fun t : ℝ => M^2 * t) (sin_sq_add_cos_sq θ)]

theorem spacelike_slice {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (θ : ℝ) :
    inverseVR M r θ 1 (-1) < 0 := by
  rw [time_norm hr]
  have h := cross_pos hM hr θ
  unfold cross at h
  linarith

/-- The full line element, evaluated on (dv,dr,dθ,dφ) = (v,u,p,w). -/
def ingoingMetric (M r θ v u p w : ℝ) : ℝ :=
  -v^2 + 2*v*u - 2*M*sin θ ^ 2*u*w + rho2 M r θ*p^2 +
    (r^2 + M^2)*sin θ ^ 2*w^2 + cross M r θ*(v - M*sin θ ^ 2*w)^2

theorem complete_radial_square (M r θ u p w : ℝ) :
    ingoingMetric M r θ (1 + u) u p w =
      -1 + (u - M*sin θ ^ 2*w)^2 +
      rho2 M r θ * ((sin θ*w)^2 + p^2) +
      cross M r θ * (1 + (u - M*sin θ ^ 2*w))^2 := by
  have ht : r^2 + M^2 = rho2 M r θ + M^2 * sin θ ^ 2 := by
    unfold rho2
    nlinarith [congrArg (fun t : ℝ => M^2 * t) (sin_sq_add_cos_sq θ)]
  unfold ingoingMetric
  rw [ht]
  ring

private theorem cone_algebra {R C s M u p w : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hc : -1 + (u - M*s^2*w)^2 + R*((s*w)^2 + p^2) +
      C*(1 + (u - M*s^2*w))^2 ≤ 0) :
    ((1+C)*u+C)^2 ≤ 1 + (1+C)*M^2*s^2/R := by
  let A := 1+C
  let z := u - M*s^2*w
  let q := A*z+C
  have hA : 0 < A := by unfold A; positivity
  have hq : q^2 + A*R*(s*w)^2 ≤ 1 := by
    have hb : A * (-1 + z^2 + R*((s*w)^2 + p^2) + C*(1+z)^2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA.le hc
    have hp := mul_nonneg (mul_nonneg hA.le hR.le) (sq_nonneg p)
    unfold q
    unfold A at *
    nlinarith only [hb, hp]
  have hu : A*u+C = q+A*M*s^2*w := by unfold q z; ring
  change (A*u+C)^2 ≤ 1 + A*M^2*s^2/R
  rw [hu, ← mul_le_mul_iff_left₀ hR, add_mul 1 (A*M^2*s^2/R) R, div_mul_cancel₀ _ hR.ne']
  have hsq : 0 ≤ A*s^2*(M*q-R*w)^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ R + A*M^2*s^2 by positivity)
  nlinarith only [hmul, hsq]

theorem radial_discriminant {r : ℝ} (hr : 0 < r) (M θ : ℝ) :
    (cross M r θ)^2 + lapseInvSq M r θ * radialInv M r θ =
      1 + lapseInvSq M r θ * M^2 * sin θ ^ 2 / rho2 M r θ := by
  have hρ := rho2_pos hr M θ
  have hD : radialInv M r θ = 1 - cross M r θ + M^2 * sin θ ^ 2 / rho2 M r θ := by
    unfold radialInv delta cross
    field_simp
    unfold rho2
    nlinarith [congrArg (fun t : ℝ => M^2 * t) (sin_sq_add_cos_sq θ)]
  rw [hD]
  unfold lapseInvSq
  ring

/-- The radial bound follows directly from the causal cone. -/
theorem causal_quadratic {M r θ u p w : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hc : ingoingMetric M r θ (1+u) u p w ≤ 0) :
    (lapseInvSq M r θ * u + cross M r θ)^2 ≤
      (cross M r θ)^2 + lapseInvSq M r θ * radialInv M r θ := by
  rw [complete_radial_square] at hc
  rw [radial_discriminant hr]
  exact cone_algebra (M := M) (s := sin θ) (p := p) (w := w)
    (rho2_pos hr M θ) (cross_pos hM hr θ) hc

/-- A sharp enough quadratic escape estimate, without dividing by Δ. -/
theorem escape_speed {M r θ u p w : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hc : ingoingMetric M r θ (1+u) u p w ≤ 0) :
    u ≤ (r-M)^2 / (4*M*r) := by
  have h := causal_quadratic hM hr hc
  have hA := lapse_pos hM hr θ
  have hρ := rho2_pos hr M θ
  have hb : 2*cross M r θ*u ≤ radialInv M r θ := by
    apply (mul_le_mul_iff_right₀ hA).mp
    nlinarith only [h, sq_nonneg (lapseInvSq M r θ * u)]
  unfold cross radialInv delta at hb
  field_simp at hb
  rw [le_div_iff₀ (by positivity : 0 < 4*M*r)]
  nlinarith only [hb]

theorem no_outgoing_at_horizon {M θ u p w : ℝ} (hM : 0 < M)
    (hc : ingoingMetric M M θ (1+u) u p w ≤ 0) : u ≤ 0 := by
  simpa using escape_speed hM hM hc

end
end ExtremalKerr

