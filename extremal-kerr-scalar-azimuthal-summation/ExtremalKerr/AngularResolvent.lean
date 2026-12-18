import ExtremalKerr.SphericalResolvent
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Bounded perturbations of the spherical angular operator. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set
open scoped Topology

def neumannFactor (m : ℤ) (V : CoefficientEnd) (ν : ℂ) : CoefficientEnd :=
  1-V*freeResolvent m ν

def angularResolvent (m : ℤ) (V : CoefficientEnd) (ν : ℂ) : CoefficientEnd :=
  freeResolvent m ν * Ring.inverse (neumannFactor m V ν)

def angularPencil (m : ℤ) (V : CoefficientEnd) (ν : ℂ) (u : AngularCoefficients)
    (hu : SphericalDomain m u) : AngularCoefficients :=
  ν • u - sphericalOperator m u hu - V u

theorem neumannFactor_unit {m : ℤ} {V : CoefficientEnd} {ν : ℂ}
    (h : ‖V*freeResolvent m ν‖ < 1) : IsUnit (neumannFactor m V ν) :=
  (Units.oneSub (V*freeResolvent m ν) h).isUnit

theorem angularResolvent_domain {m : ℤ} {V : CoefficientEnd} {ν : ℂ}
    (h : uniformlySeparated m ν) (f : AngularCoefficients) :
    SphericalDomain m (angularResolvent m V ν f) :=
  freeResolvent_domain h (Ring.inverse (neumannFactor m V ν) f)

theorem angularResolvent_right {m : ℤ} {V : CoefficientEnd} {ν : ℂ}
    (h : uniformlySeparated m ν) (hU : IsUnit (neumannFactor m V ν)) (f : AngularCoefficients) :
    angularPencil m V ν (angularResolvent m V ν f) (angularResolvent_domain h f) = f := by
  let N := Ring.inverse (neumannFactor m V ν)
  change ν • freeResolvent m ν (N f) -
    sphericalOperator m (freeResolvent m ν (N f)) (freeResolvent_domain h _) -
    V (freeResolvent m ν (N f)) = f
  rw [freeResolvent_right h]
  change (neumannFactor m V ν * N) f = f
  rw [Ring.mul_inverse_cancel _ hU]
  rfl

theorem angularResolvent_left {m : ℤ} {V : CoefficientEnd} {ν : ℂ}
    (h : uniformlySeparated m ν) (hU : IsUnit (neumannFactor m V ν))
    (u : AngularCoefficients) (hu : SphericalDomain m u) :
    angularResolvent m V ν (angularPencil m V ν u hu) = u := by
  let f := ν • u - sphericalOperator m u hu
  have hf : neumannFactor m V ν f = f - V u := by
    change f - V (freeResolvent m ν f) = f - V u
    rw [freeResolvent_left h u hu]
  change freeResolvent m ν (Ring.inverse (neumannFactor m V ν) (f - V u)) = u
  rw [← hf]
  change freeResolvent m ν ((Ring.inverse (neumannFactor m V ν) * neumannFactor m V ν) f) = u
  rw [Ring.inverse_mul_cancel _ hU]
  exact freeResolvent_left h u hu

theorem angularResolvent_identity {m : ℤ} {V : CoefficientEnd} {ν μ : ℂ}
    (hν : uniformlySeparated m ν) (hμ : uniformlySeparated m μ)
    (hV : IsUnit (neumannFactor m V ν)) (hW : IsUnit (neumannFactor m V μ)) :
    angularResolvent m V ν - angularResolvent m V μ =
      (μ-ν) • (angularResolvent m V ν * angularResolvent m V μ) := by
  apply ContinuousLinearMap.ext
  intro f
  let u := angularResolvent m V μ f
  have hu : SphericalDomain m u := angularResolvent_domain hμ f
  have he : angularPencil m V ν u hu = f + (ν-μ) • u := by
    rw [← angularResolvent_right hμ hW f]
    change ν • u - sphericalOperator m u hu - V u =
      μ • u - sphericalOperator m u hu - V u + (ν-μ) • u
    rw [sub_smul]
    abel
  have hi := angularResolvent_left hν hV u hu
  rw [he,map_add,map_smul] at hi
  change angularResolvent m V ν f - u = (μ-ν) • angularResolvent m V ν u
  have hh := congrArg (fun q => angularResolvent m V ν f-q) hi
  calc
    _ = angularResolvent m V ν f-
        (angularResolvent m V ν f+(ν-μ) • angularResolvent m V ν u) := hh.symm
    _ = _ := by rw [sub_smul,sub_smul]; abel

theorem angularResolvent_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {ν : E → ℂ} {V : E → CoefficientEnd} {p : E}
    (hν : DifferentiableAt ℂ ν p) (hV : DifferentiableAt ℂ V p)
    (hSep : uniformlySeparated m (ν p)) (hU : IsUnit (neumannFactor m (V p) (ν p))) :
    DifferentiableAt ℂ (fun z => angularResolvent m (V z) (ν z)) p := by
  have hR := (freeResolvent_differentiableAt hSep).comp p hν
  have hB : DifferentiableAt ℂ (fun z => neumannFactor m (V z) (ν z)) p :=
    (differentiableAt_const _).sub (hV.mul hR)
  have hInv : DifferentiableAt ℂ (@Ring.inverse CoefficientEnd _) (neumannFactor m (V p) (ν p)) :=
    differentiableAt_inverse (𝕜 := ℂ) hU
  have hI := hInv.comp p hB
  have hP := hR.mul hI
  exact hP

theorem angularResolvent_perturbation {m : ℤ} {V : CoefficientEnd} {ν : ℂ}
    (h : ‖V*freeResolvent m ν‖ ≤ 1/2) :
    ‖angularResolvent m V ν-freeResolvent m ν‖ ≤ 2*‖V‖*‖freeResolvent m ν‖^2 := by
  let R := freeResolvent m ν
  let T := V*R
  let N := Ring.inverse (1-T)
  have ht : ‖T‖ < 1 := h.trans_lt (by norm_num)
  have hN : ‖N‖ ≤ 2 := by
    have hs : N = ∑' i : ℕ, T^i := by
      unfold N
      rw [NormedRing.inverse_one_sub T ht]
      rfl
    rw [hs]
    apply (tsum_geometric_le_of_norm_lt_one T ht).trans
    have hh : (1/2:ℝ) ≤ 1-‖T‖ := by linarith
    have h2 : (1-‖T‖)⁻¹ ≤ 2 := by
      simpa using inv_anti₀ (by norm_num : 0 < (1/2:ℝ)) hh
    have hOne : ‖(1:CoefficientEnd)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hn : N = 1+T*N := by
    have he := Ring.mul_inverse_cancel (1-T) (Units.oneSub T ht).isUnit
    change (1-T)*N = 1 at he
    rw [one_sub_mul] at he
    exact (sub_eq_iff_eq_add.mp he)
  have hEq : angularResolvent m V ν-R = R*(T*N) := by
    change R*N-R = _
    rw [show R*N = R*(1+T*N) from congrArg (fun U => R*U) hn,mul_add,mul_one]
    abel
  rw [hEq]
  calc
    ‖R*(T*N)‖ ≤ ‖R‖*(‖T‖*‖N‖) := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖R‖*((‖V‖*‖R‖)*2) := by
      gcongr
      exact norm_mul_le V R
    _ = 2*‖V‖*‖R‖^2 := by ring

/-- The bounded angular term is `-M²ζ² cos² θ`, in any fixed harmonic basis. -/
def kerrAngularPerturbation (M : ℝ) (cosSquared : CoefficientEnd) (ζ : ℂ) : CoefficientEnd :=
  (-(M:ℂ)^2*ζ^2) • cosSquared

theorem kerrAngularPerturbation_hol (M : ℝ) (cosSquared : CoefficientEnd) :
    Differentiable ℂ (kerrAngularPerturbation M cosSquared) := by
  exact ((differentiable_id.pow 2).const_mul (-(M:ℂ)^2)).smul (differentiable_const cosSquared)

theorem kerrAngularPerturbation_bound (M : ℝ) {cosSquared : CoefficientEnd}
    (hc : ‖cosSquared‖ ≤ 1) (ζ : ℂ) :
    ‖kerrAngularPerturbation M cosSquared ζ‖ ≤ M^2*‖ζ‖^2 := by
  rw [kerrAngularPerturbation,norm_smul,norm_mul,norm_neg,norm_pow,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  exact mul_le_of_le_one_right (by positivity) hc

end
end ExtremalKerr.AngularSpectral
