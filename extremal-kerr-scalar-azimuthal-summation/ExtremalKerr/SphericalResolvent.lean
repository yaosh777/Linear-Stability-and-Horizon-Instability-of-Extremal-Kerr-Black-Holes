import ExtremalKerr.AngularDiagonal
import Mathlib.Analysis.Normed.Operator.Banach

/-! The resolvent of the spherical angular operator in its countable spectral representation. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open scoped Classical
open Complex Filter Set
open scoped Topology

def reciprocalValues (m : ℤ) (ν : ℂ) (n : ℕ) : ℂ :=
  (ν-(sphericalValue m n : ℂ))⁻¹

theorem reciprocalValues_bound {m : ℤ} {ν : ℂ} {d : ℝ} (hd : 0 < d)
    (h : ∀ n, d ≤ ‖ν-(sphericalValue m n : ℂ)‖) (n : ℕ) :
    ‖reciprocalValues m ν n‖ ≤ d⁻¹ := by
  rw [reciprocalValues,norm_inv]
  exact inv_anti₀ hd (h n)

def freeResolvent (m : ℤ) (ν : ℂ) : CoefficientEnd :=
  if h : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖reciprocalValues m ν n‖ ≤ B then
    multiplier (reciprocalValues m ν) h.choose_spec.1 h.choose_spec.2
  else 0

theorem freeResolvent_eq {m : ℤ} {ν : ℂ} {d : ℝ} (hd : 0 < d)
    (h : ∀ n, d ≤ ‖ν-(sphericalValue m n : ℂ)‖) :
    freeResolvent m ν =
      multiplier (reciprocalValues m ν) (inv_nonneg.mpr hd.le) (reciprocalValues_bound hd h) := by
  unfold freeResolvent
  rw [dite_eq_left ⟨d⁻¹,inv_nonneg.mpr hd.le,reciprocalValues_bound hd h⟩]
  exact coefficientEnd_ext (fun _ _ => rfl)

theorem freeResolvent_apply {m : ℤ} {ν : ℂ} (h : uniformlySeparated m ν)
    (u : AngularCoefficients) (n : ℕ) :
    freeResolvent m ν u n = (ν-(sphericalValue m n : ℂ))⁻¹*u n := by
  obtain ⟨d,hd,hdm⟩ := h
  rw [freeResolvent_eq hd hdm]
  rfl

theorem freeResolvent_bound {m : ℤ} {ν : ℂ} {d : ℝ} (hd : 0 < d)
    (h : ∀ n, d ≤ ‖ν-(sphericalValue m n : ℂ)‖) :
    ‖freeResolvent m ν‖ ≤ d⁻¹ := by
  rw [freeResolvent_eq hd h]
  exact multiplier_norm_le _ (inv_nonneg.mpr hd.le) _

theorem freeResolvent_domain {m : ℤ} {ν : ℂ} (h : uniformlySeparated m ν)
    (f : AngularCoefficients) : SphericalDomain m (freeResolvent m ν f) := by
  let u := freeResolvent m ν f
  have he (n : ℕ) : (ν-(sphericalValue m n : ℂ))*u n = f n := by
    dsimp [u]
    rw [freeResolvent_apply h,← mul_assoc,mul_inv_cancel₀
      (sub_ne_zero.mpr ((separated_iff m ν).mp h n)),one_mul]
  have heq : (fun n => (sphericalValue m n : ℂ)*u n) = (ν • u - f : AngularCoefficients) := by
    funext n
    rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← he n]
    ring
  unfold SphericalDomain
  rw [heq]
  exact lp.memℓp _

theorem freeResolvent_right {m : ℤ} {ν : ℂ} (h : uniformlySeparated m ν)
    (f : AngularCoefficients) :
    ν • freeResolvent m ν f - sphericalOperator m (freeResolvent m ν f) (freeResolvent_domain h f) = f := by
  apply lp.ext
  funext n
  rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,sphericalOperator_apply,
    ← sub_mul,freeResolvent_apply h,← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr ((separated_iff m ν).mp h n)),one_mul]

theorem freeResolvent_left {m : ℤ} {ν : ℂ} (h : uniformlySeparated m ν)
    (u : AngularCoefficients) (hu : SphericalDomain m u) :
    freeResolvent m ν (ν • u - sphericalOperator m u hu) = u := by
  apply lp.ext
  funext n
  rw [freeResolvent_apply h,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    sphericalOperator_apply,← sub_mul,← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr ((separated_iff m ν).mp h n)),one_mul]

theorem freeResolvent_identity {m : ℤ} {ν μ : ℂ}
    (hν : uniformlySeparated m ν) (hμ : uniformlySeparated m μ) :
    freeResolvent m ν - freeResolvent m μ =
      (μ-ν) • (freeResolvent m ν * freeResolvent m μ) := by
  apply coefficientEnd_ext
  intro u n
  change ((freeResolvent m ν u - freeResolvent m μ u : AngularCoefficients) : ℕ → ℂ) n =
    ((μ-ν) • freeResolvent m ν (freeResolvent m μ u) : AngularCoefficients) n
  rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  simp only [freeResolvent_apply hν,freeResolvent_apply hμ]
  field_simp [sub_ne_zero.mpr ((separated_iff m ν).mp hν n),
    sub_ne_zero.mpr ((separated_iff m μ).mp hμ n)]
  ring

theorem freeResolvent_differentiableAt {m : ℤ} {ν : ℂ} (hν : uniformlySeparated m ν) :
    DifferentiableAt ℂ (freeResolvent m) ν := by
  let R := freeResolvent m ν
  let B := fun w : ℂ => (1:CoefficientEnd)+(w-ν) • R
  have hB : DifferentiableAt ℂ B ν := by
    unfold B
    fun_prop
  have hBν : B ν = 1 := by
    apply coefficientEnd_ext
    intro u n
    change (u + (ν-ν) • R u : AngularCoefficients) n = u n
    simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,sub_self,zero_mul,add_zero]
  have hBn : IsUnit (B ν) := hBν ▸ isUnit_one
  have hc : DifferentiableAt ℂ (fun w => R * Ring.inverse (B w)) ν :=
    ((differentiableAt_inverse (𝕜 := ℂ) hBn).comp ν hB).const_mul R
  apply hc.congr_of_eventuallyEq
  have hW : ∀ᶠ w in 𝓝 ν, uniformlySeparated m w :=
    (uniformlySeparated_open m).mem_nhds hν
  have hU : ∀ᶠ w in 𝓝 ν, IsUnit (B w) :=
    hB.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hBn)
  filter_upwards [hW,hU] with w hw hu
  have hfac : freeResolvent m w * B w = R := by
    apply coefficientEnd_ext
    intro u n
    change freeResolvent m w (u+(w-ν) • R u) n = R u n
    rw [freeResolvent_apply hw,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    dsimp only [R]
    rw [freeResolvent_apply hν]
    field_simp [sub_ne_zero.mpr ((separated_iff m ν).mp hν n),
      sub_ne_zero.mpr ((separated_iff m w).mp hw n)]
    ring
  rw [← hfac]
  exact (Ring.mul_inverse_cancel_right _ _ hu).symm

theorem freeResolvent_hol (m : ℤ) :
    DifferentiableOn ℂ (freeResolvent m) {ν | uniformlySeparated m ν} :=
  fun _ h => (freeResolvent_differentiableAt h).differentiableWithinAt

end
end ExtremalKerr.AngularSpectral
