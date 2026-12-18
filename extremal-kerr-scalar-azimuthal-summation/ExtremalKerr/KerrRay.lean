import ExtremalKerr.Ray
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The common ray for an upper half-plane frequency

The variable y is real, t = exp y, x = t exp(i θ). The theorem at the end
uses the actual Kerr radial potential on this ray and two endpoint limits.
-/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology

def phase (θ : ℝ) := Complex.exp ((θ : ℂ)*I)

theorem phase_add (α β : ℝ) : phase (α+β) = phase α * phase β := by
  rw [phase, ofReal_add, add_mul, Complex.exp_add]; rfl

theorem phase_norm (α : ℝ) : ‖phase α‖ = 1 := norm_exp_ofReal_mul_I _

theorem phase_unit (α : ℝ) : conj (phase α) * phase α = 1 := by
  rw [conj_mul', phase_norm, ofReal_one, one_pow]

theorem phase_pos {α : ℝ} (h : 0 < α) (h' : α < Real.pi) : 0 < (phase α).im := by
  rw [phase, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi h h'

theorem upper_arg {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.mpr hz.le) ?_,
    arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  intro h
  exact hz.ne' (arg_eq_zero_iff.mp h.symm).2

def kappa (M m : ℝ) (ζ : ℂ) : ℂ := 2*(M:ℂ)^2*ζ - M*m
def angle (ζ κ : ℂ) := (κ.arg - ζ.arg)/2
def meanAngle (ζ κ : ℂ) := (ζ.arg + κ.arg)/2
def rayX (ζ κ : ℂ) (y : ℝ) : ℂ := phase (angle ζ κ) * (Real.exp y : ℂ)
def rayA (ζ κ : ℂ) (y : ℝ) : ℝ := ‖ζ‖ * Real.exp y + ‖κ‖ / Real.exp y

theorem polar (z : ℂ) : (‖z‖ : ℂ) * phase z.arg = z :=
  norm_mul_exp_arg_mul_I z

theorem align (ζ κ : ℂ) (y : ℝ) :
    ζ * rayX ζ κ y + κ / rayX ζ κ y =
      phase (meanAngle ζ κ) * (rayA ζ κ y : ℂ) := by
  have h1 : phase ζ.arg * phase (angle ζ κ) = phase (meanAngle ζ κ) := by
    rw [← phase_add]
    congr 1
    unfold angle meanAngle
    ring
  have h2 : phase (meanAngle ζ κ) * phase (angle ζ κ) = phase κ.arg := by
    rw [← phase_add]
    congr 1
    unfold angle meanAngle
    ring
  have he : (Real.exp y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hn : phase (angle ζ κ) ≠ 0 := Complex.exp_ne_zero _
  have hx : rayX ζ κ y ≠ 0 := mul_ne_zero hn he
  unfold rayA
  rw [ofReal_add, ofReal_mul, ofReal_div, mul_add]
  congr 1
  · unfold rayX
    rw [← h1]
    calc
      _ = ((‖ζ‖ : ℂ) * phase ζ.arg) * (phase (angle ζ κ) * (Real.exp y : ℂ)) := by rw [polar]
      _ = _ := by ring
  · rw [div_eq_iff hx, rayX]
    calc
      κ = (‖κ‖ : ℂ) * (phase (meanAngle ζ κ) * phase (angle ζ κ)) := by rw [h2,polar]
      _ = _ := by field_simp

def potential (M m E S : ℝ) (ζ x : ℂ) : ℂ :=
  (ζ*x + 2*M*ζ + kappa M m ζ / x)^2 - angularValue M m E S ζ - 1/4

theorem potential_along (M m E S : ℝ) (ζ : ℂ) (y : ℝ) :
    potential M m E S ζ (rayX ζ (kappa M m ζ) y) =
      rayPotential M m E S ‖ζ‖ (rayA ζ (kappa M m ζ) y)
        (phase ζ.arg) (phase (meanAngle ζ (kappa M m ζ))) := by
  unfold potential rayPotential
  rw [polar, ← align, add_right_comm (ζ * _) (2*(M:ℂ)*ζ)]

theorem no_mode_on_ray {M m E S : ℝ} {ζ : ℂ} {w v : ℝ → ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1) (hz : 0 < ζ.im)
    (h : Solves (fun y => potential M m E S ζ (rayX ζ (kappa M m ζ) y)) w v)
    (hl : Tendsto (fun y => current (conj (phase ζ.arg)) (w y) (v y)) atBot (𝓝 0))
    (hr : Tendsto (fun y => current (conj (phase ζ.arg)) (w y) (v y)) atTop (𝓝 0)) :
    w = 0 ∧ v = 0 := by
  let κ := kappa M m ζ
  have hk : 0 < κ.im := by
    have h1 : κ.im = 2*M^2*ζ.im := by
      unfold κ kappa
      rw [← ofReal_pow, ← ofReal_ofNat (n := 2), ← ofReal_mul, ← ofReal_mul M m]
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero]
    rw [h1]
    positivity
  have hp : 0 < ‖ζ‖ := norm_pos_iff.mpr (by intro h0; simp [h0] at hz)
  have ha := upper_arg hz
  have hb := upper_arg hk
  have hu : phase (meanAngle ζ κ) ^ 2 = phase ζ.arg * phase κ.arg := by
    rw [sq, ← phase_add, ← phase_add]
    congr 1
    unfold meanAngle
    ring
  have hψ : 0 < (phase (meanAngle ζ κ)).im := by
    apply phase_pos <;> unfold meanAngle <;> linarith [ha.1,ha.2,hb.1,hb.2]
  simp only [potential_along] at h
  exact ray_zero hM hE hS hp (fun y => by unfold rayA; positivity) (phase_unit _) hu
    (phase_pos ha.1 ha.2).le (phase_pos hb.1 hb.2).le hψ h hl hr

end
end ExtremalKerr.Radial

