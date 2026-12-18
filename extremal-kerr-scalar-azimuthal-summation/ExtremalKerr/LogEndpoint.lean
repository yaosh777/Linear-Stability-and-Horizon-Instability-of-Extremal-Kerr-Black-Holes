import ExtremalKerr.EndpointScaling
import ExtremalKerr.EntireMatch

/-! The endpoint and logarithmic radial equations in the complex coordinate. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex

def logQ (M m E S : ℝ) (ζ Y : ℂ) := Radial.potential M m E S ζ (exp Y)

theorem logQ_hol (M m E S : ℝ) (ζ : ℂ) : Differentiable ℂ (logQ M m E S ζ) := by
  unfold logQ Radial.potential
  fun_prop (disch := (intro Y; exact Complex.exp_ne_zero Y))

def endpointPosition (s Y : ℂ) := exp (s*Y)
def halfWeight (s Y : ℂ) := exp (-s*Y/2)

theorem position_deriv (s Y : ℂ) :
    HasDerivAt (endpointPosition s) (s*endpointPosition s Y) Y := by
  have hh := ((hasDerivAt_id Y).const_mul s).cexp
  rw [mul_one] at hh
  exact (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (mul_comm _ _)

theorem weight_deriv (s Y : ℂ) :
    HasDerivAt (halfWeight s) (-s/2*halfWeight s Y) Y := by
  have hh := (((hasDerivAt_id Y).const_mul (-s)).div_const 2).cexp
  rw [mul_one] at hh
  exact (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (mul_comm _ _)

def endpointState (s : ℂ) (A P : ℂ → ℂ) (Y : ℂ) : State :=
  let x := endpointPosition s Y
  let h := halfWeight s Y
  (h*A x, s*h*(x*P x-A x/2))

theorem endpointState_deriv {s Y k b c lam : ℂ} (hs : s^2 = 1) {A P : ℂ → ℂ}
    (hA : HasDerivAt A (P (endpointPosition s Y)) (endpointPosition s Y))
    (hP : HasDerivAt P (-Endpoint.potential k b c lam (endpointPosition s Y) *
      A (endpointPosition s Y)) (endpointPosition s Y)) :
    HasDerivAt (endpointState s A P)
      (rhs (fun Z => endpointPosition s Z ^ 2 * Endpoint.potential k b c lam
        (endpointPosition s Z) - 1/4) Y (endpointState s A P Y)) Y := by
  let x := endpointPosition s
  let h := halfWeight s
  let Q := Endpoint.potential k b c lam
  have hx : HasDerivAt x (s*x Y) Y := position_deriv s Y
  have hh : HasDerivAt h (-s/2*h Y) Y := weight_deriv s Y
  have ha := hA.comp Y hx
  have hp := hP.comp Y hx
  change HasDerivAt (fun Z => A (x Z)) (P (x Y)*(s*x Y)) Y at ha
  change HasDerivAt (fun Z => P (x Z)) (-Q (x Y)*A (x Y)*(s*x Y)) Y at hp
  have hfirst : HasDerivAt (fun Z => h Z*A (x Z))
      (s*h Y*(x Y*P (x Y)-A (x Y)/2)) Y := by
    convert hh.mul ha using 1
    ring
  have hsecond : HasDerivAt (fun Z => s*h Z*(x Z*P (x Z)-A (x Z)/2))
      (-(x Y^2*Q (x Y)-1/4)*(h Y*A (x Y))) Y := by
    have hD := (hh.const_mul s).mul ((hx.mul hp).sub (ha.div_const 2))
    apply (hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    simp only [Pi.mul_apply,Pi.sub_apply]
    linear_combination (-(x Y)^2 * Q (x Y) + 1/4)*h Y*A (x Y)*hs
  exact hfirst.prodMk hsecond

theorem infinity_q (M m E S : ℝ) (ζ Y : ℂ) :
    endpointPosition 1 Y ^ 2 * Endpoint.potential ζ (2*M*ζ) (kappa M m ζ)
        (angularValue M m E S ζ) (endpointPosition 1 Y) - 1/4 =
      logQ M m E S ζ Y := by
  rw [Endpoint.infinity_potential M m E S ζ (endpointPosition 1 Y) (exp_ne_zero _)]
  simp [logQ, endpointPosition]

theorem horizon_q (M m E S : ℝ) (ζ Y : ℂ) :
    endpointPosition (-1) Y ^ 2 * Endpoint.potential (kappa M m ζ) (2*M*ζ) ζ
        (angularValue M m E S ζ) (endpointPosition (-1) Y) - 1/4 =
      logQ M m E S ζ Y := by
  rw [Endpoint.horizon_potential M m E S ζ (endpointPosition (-1) Y) (exp_ne_zero _)]
  simp [logQ,endpointPosition,Complex.exp_neg]

theorem infinity_state {A P : ℂ → ℂ} (M m E S : ℝ) (ζ Y : ℂ)
    (hA : HasDerivAt A (P (endpointPosition 1 Y)) (endpointPosition 1 Y))
    (hP : HasDerivAt P (-(Endpoint.potential ζ (2*M*ζ) (kappa M m ζ)
      (angularValue M m E S ζ) (endpointPosition 1 Y))*A (endpointPosition 1 Y))
      (endpointPosition 1 Y)) :
    HasDerivAt (endpointState 1 A P)
      (rhs (logQ M m E S ζ) Y (endpointState 1 A P Y)) Y := by
  have h := endpointState_deriv (s := 1) (by norm_num) hA hP
  exact h.congr_deriv (congrArg (fun v => ((endpointState 1 A P Y).2,
    -v*(endpointState 1 A P Y).1)) (infinity_q M m E S ζ Y))

theorem horizon_state {A P : ℂ → ℂ} (M m E S : ℝ) (ζ Y : ℂ)
    (hA : HasDerivAt A (P (endpointPosition (-1) Y)) (endpointPosition (-1) Y))
    (hP : HasDerivAt P (-(Endpoint.potential (kappa M m ζ) (2*M*ζ) ζ
      (angularValue M m E S ζ) (endpointPosition (-1) Y))*A (endpointPosition (-1) Y))
      (endpointPosition (-1) Y)) :
    HasDerivAt (endpointState (-1) A P)
      (rhs (logQ M m E S ζ) Y (endpointState (-1) A P Y)) Y := by
  have h := endpointState_deriv (s := (-1:ℂ)) (by norm_num) hA hP
  exact h.congr_deriv (congrArg (fun v => ((endpointState (-1) A P Y).2,
    -v*(endpointState (-1) A P Y).1)) (horizon_q M m E S ζ Y))

end
end ExtremalKerr.Radial.Entire
