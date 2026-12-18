import ExtremalKerr.Geometry
import ExtremalKerr.Synthesis
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The ingoing scalar equation and the temporal cutoff

The angular chart is used only for 0 < θ < π. The field itself has a
circle argument and its continuous values at both axes are retained.
All coordinate derivatives below are derivatives of actual functions.
-/

namespace ExtremalKerr.Chart
noncomputable section
open Real Set

abbrev Function4 := ℝ → ℝ → ℝ → ℝ → ℂ

def lift (F : ExtremalKerr.Field) : Function4 :=
  fun t r θ a => F t r θ (a : Azimuth)

def T (f : Function4) : Function4 := fun t r θ a => deriv (fun s => f s r θ a) t
def R (f : Function4) : Function4 := fun t r θ a => deriv (fun s => f t s θ a) r
def P (f : Function4) : Function4 := fun t r θ a => deriv (fun s => f t r θ s) a
def D (f : Function4) : Function4 := fun t r θ a => deriv (fun s => f t r s a) θ

def timeCoeff (M r θ : ℝ) := rho2 M r θ + 2*M*r

/-- ρ² times the massless Klein–Gordon operator in (τ,r,θ,φ̃).
R is the derivative at fixed τ. The paper's Y at fixed v is R - T. -/
def wave (M : ℝ) (f : Function4) : Function4 := fun t r θ a =>
  -(timeCoeff M r θ : ℂ) * T (T f) t r θ a +
    4*M*r*T (R f) t r θ a + 2*M*T f t r θ a +
    (delta M r : ℂ)*R (R f) t r θ a + 2*((r:ℂ)-M)*R f t r θ a +
    2*M*R (P f) t r θ a + D (D f) t r θ a +
    ((cos θ / sin θ : ℝ):ℂ)*D f t r θ a + P (P f) t r θ a / (sin θ : ℂ)^2

def cut (χ : ℝ → ℂ) (f : Function4) : Function4 := fun t r θ a => χ t * f t r θ a

def timeDiff (f : Function4) : Prop :=
  ∀ t r θ a, DifferentiableAt ℝ (fun s => f s r θ a) t

theorem cut_R (χ : ℝ → ℂ) (f : Function4) : R (cut χ f) = cut χ (R f) := by
  funext t r θ a
  exact deriv_const_mul_field _

theorem cut_P (χ : ℝ → ℂ) (f : Function4) : P (cut χ f) = cut χ (P f) := by
  funext t r θ a
  exact deriv_const_mul_field _

theorem cut_D (χ : ℝ → ℂ) (f : Function4) : D (cut χ f) = cut χ (D f) := by
  funext t r θ a
  exact deriv_const_mul_field _

variable {χ : ℝ → ℂ} {f : Function4}

theorem cut_T (hχ : Differentiable ℝ χ) (hf : timeDiff f) (t r θ a : ℝ) :
    T (cut χ f) t r θ a = deriv χ t * f t r θ a + χ t * T f t r θ a :=
  deriv_mul (hχ t) (hf t r θ a)

theorem cut_TT (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ (deriv χ))
    (hf : timeDiff f) (hT : timeDiff (T f)) (t r θ a : ℝ) :
    T (T (cut χ f)) t r θ a = deriv (deriv χ) t * f t r θ a +
      2 * deriv χ t * T f t r θ a + χ t * T (T f) t r θ a := by
  have he : (fun s => T (cut χ f) s r θ a) =
      (fun s => deriv χ s * f s r θ a + χ s * T f s r θ a) :=
    funext fun s => cut_T hχ hf s r θ a
  have hh := (((hχ' t).hasDerivAt.mul (hf t r θ a).hasDerivAt).add
    ((hχ t).hasDerivAt.mul (hT t r θ a).hasDerivAt)).deriv
  change deriv (fun s => T (cut χ f) s r θ a) t = _
  rw [he]
  apply hh.trans
  unfold T
  ring

def source (M : ℝ) (χ : ℝ → ℂ) (f : Function4) : Function4 := fun t r θ a =>
  -(timeCoeff M r θ : ℂ) * (deriv (deriv χ) t * f t r θ a +
      2 * deriv χ t * T f t r θ a) +
    4*M*r*deriv χ t * R f t r θ a + 2*M*deriv χ t * f t r θ a

theorem wave_cut (M : ℝ) (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ (deriv χ))
    (hf : timeDiff f) (hT : timeDiff (T f)) (hR : timeDiff (R f)) (t r θ a : ℝ) :
    wave M (cut χ f) t r θ a =
      χ t * wave M f t r θ a + source M χ f t r θ a := by
  unfold wave source
  simp only [cut_R,cut_P,cut_D,cut_TT hχ hχ' hf hT,cut_T hχ hf,cut_T hχ hR]
  unfold cut
  ring

end
end ExtremalKerr.Chart

