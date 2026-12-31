import ExtremalKerr.FluxDerivatives

/-!
# Nondegenerate time-domain energy

We use four times the current for the timelike multiplier
∂τ − (1/2)∂ᵣ. In contrast with the stationary argument, the energy
has to control both independent derivatives even at the horizon.
The constants in the cone and growth estimates are not optimized.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Real Set

def energy (M r θ T v q p b : ℝ) :=
  2*timeCoeff M r θ*(T^2-v*T) + 2*(r^2+M^2)*v^2 + 4*M*p*v + 2*(q^2+b^2)

def flow (M r θ T v q p b : ℝ) :=
  (8*M*r-timeCoeff M r θ)*T^2 + delta M r*(4*T*v-v^2) + 4*M*p*T + q^2+b^2

def bulk (M r T v : ℝ) := 2*((r+M)*T^2 - 2*M*T*v - (r-M)*v^2)

def size (r T v q b : ℝ) := r^2*(T^2+v^2)+q^2+b^2

variable {M r θ T v q p b : ℝ}

theorem angular_sq (hp : p = sin θ * b) : p^2 ≤ b^2 := by
  rw [hp, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (sin_sq_le_one _)

theorem energy_squares (hp : p = sin θ * b) :
    energy M r θ T v q p b =
      2*timeCoeff M r θ*(T-v/2)^2 + (3*rho2 M r θ-2*M*r)/2*v^2 +
      2*((b+M*sin θ*v)^2+q^2) := by
  rw [hp]
  unfold energy timeCoeff rho2
  have he := congrArg (fun x => M^2*v^2*x) (sin_sq_add_cos_sq θ)
  linarith only [he]

theorem energy_control (hM : 0 < M) (hr : M ≤ r) (hp : p = sin θ * b) :
    size r T v q b ≤ 8 * energy M r θ T v q p b := by
  have h₁ : r^2 ≤ timeCoeff M r θ := by
    have := hM.trans_le hr
    unfold timeCoeff rho2
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have h₂ : r^2 ≤ 3*rho2 M r θ-2*M*r := by
    unfold rho2
    nlinarith [mul_nonneg (hM.trans_le hr).le (sub_nonneg.mpr hr),
      mul_nonneg (sq_nonneg M) (sq_nonneg (cos θ))]
  have h₃ : (M*sin θ)^2 ≤ r^2 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) (sin_sq_le_one _)).trans
      (sq_le_sq' (by linarith) hr)
  rw [energy_squares hp]
  unfold size
  have ht : T^2 ≤ 2*(T-v/2)^2 + v^2/2 := by nlinarith [sq_nonneg (T-v)]
  have hb : b^2 ≤ 2*(b+M*sin θ*v)^2 + 2*(M*sin θ)^2*v^2 := by
    nlinarith only [sq_nonneg (b+2*M*sin θ*v)]
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg r), hb,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (T-v/2)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg v),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg v), sq_nonneg q, sq_nonneg (b+M*sin θ*v),
    mul_nonneg (sq_nonneg r) (sq_nonneg (T-v/2)), mul_nonneg (sq_nonneg r) (sq_nonneg v)]

theorem energy_nonneg (hM : 0 < M) (hr : M ≤ r) (hp : p = sin θ * b) :
    0 ≤ energy M r θ T v q p b := by
  have he := energy_control (T := T) (v := v) (q := q) hM hr hp
  have hs : 0 ≤ size r T v q b := by unfold size; positivity
  linarith

theorem flow_horizon (hp : p = sin θ * b) :
    0 ≤ flow M M θ T v q p b := by
  have hc : timeCoeff M M θ ≤ 4*M^2 := by
    unfold timeCoeff rho2
    nlinarith [mul_le_of_le_one_right (sq_nonneg M) (cos_sq_le_one θ)]
  unfold flow delta
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg T),
    sq_nonneg (2*M*T+p), angular_sq hp, sq_nonneg q]

theorem flow_bound (hM : 0 < M) (hr : M ≤ r) (hp : p = sin θ * b) :
    |flow M r θ T v q p b| ≤ 128 * energy M r θ T v q p b := by
  have hr' := hM.trans_le hr
  have hm : M^2 ≤ r^2 := sq_le_sq' (by linarith) hr
  have hd : delta M r ≤ r^2 := sq_le_sq' (by linarith) (by linarith)
  have hδ : 0 ≤ delta M r := sq_nonneg _
  have ht : |8*M*r-timeCoeff M r θ| ≤ 8*r^2 := by
    unfold timeCoeff rho2
    apply abs_le.mpr
    constructor <;> nlinarith [mul_le_of_le_one_right (sq_nonneg M) (cos_sq_le_one θ),
      mul_nonneg hr'.le (sub_nonneg.mpr hr), mul_nonneg (sq_nonneg M) (sq_nonneg (cos θ))]
  have hv : |4*T*v-v^2| ≤ 2*T^2+3*v^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (T+v),sq_nonneg (T-v)]
  have hb : |4*M*p*T| ≤ 2*(r^2*T^2+b^2) := by
    apply abs_le.mpr
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg T),
      angular_sq hp, sq_nonneg (M*T-p), sq_nonneg (M*T+p)]
  have h₁ := mul_le_mul_of_nonneg_right ht (sq_nonneg T)
  have h₂ := mul_le_mul hv hd hδ (by positivity)
  rw [← abs_of_nonneg (sq_nonneg T), ← abs_mul, abs_of_nonneg (sq_nonneg T)] at h₁
  rw [← abs_of_nonneg hδ, ← abs_mul] at h₂
  have he := energy_control (T := T) (v := v) (q := q) hM hr hp
  unfold size at he
  unfold flow
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp hb).1,(abs_le.mp hb).2,he,sq_nonneg q,sq_nonneg b,
    mul_nonneg (sq_nonneg r) (sq_nonneg T),mul_nonneg (sq_nonneg r) (sq_nonneg v)]

theorem bulk_bound (hM : 0 < M) (hr : M ≤ r) (hp : p = sin θ * b) :
    bulk M r T v ≤ 64/M * energy M r θ T v q p b := by
  have he := energy_control (T := T) (v := v) (q := q) hM hr hp
  unfold size at he
  have h₁ : M*(r+M) ≤ 2*r^2 := by nlinarith
  have h₂ : M^2 ≤ r^2 := sq_le_sq' (by linarith) hr
  rw [div_mul_eq_mul_div,le_div_iff₀ hM]
  unfold bulk
  linarith only [he,mul_le_mul_of_nonneg_right h₁ (sq_nonneg T),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg T),mul_le_mul_of_nonneg_right h₂ (sq_nonneg v),
    sq_nonneg (M*T+M*v),mul_nonneg (mul_nonneg hM.le (sub_nonneg.mpr hr)) (sq_nonneg v),
    mul_nonneg (sq_nonneg r) (sq_nonneg T),mul_nonneg (sq_nonneg r) (sq_nonneg v),
    sq_nonneg q,sq_nonneg b]

end
end ExtremalKerr.Chart.Energy

