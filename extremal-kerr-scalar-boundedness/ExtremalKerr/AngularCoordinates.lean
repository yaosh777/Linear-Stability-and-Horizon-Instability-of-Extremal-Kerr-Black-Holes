import ExtremalKerr.Angular
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The fixed-mode angular equation and its measure in the cosine coordinate. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set MeasureTheory
open scoped Real

def cosineMeasure : Measure ℝ := volume.restrict (Ioo (-1) 1)
def polarArea : Measure ℝ :=
  Radial.polarMeasure.withDensity (fun θ => ENNReal.ofReal (Real.sin θ))

theorem cos_measurePreserving : MeasurePreserving Real.cos polarArea cosineMeasure := by
  have hi : InjOn Real.cos (Ioo 0 π) :=
    Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar volume
    (measurableSet_Ioo.nullMeasurableSet : NullMeasurableSet (Ioo 0 π) volume)
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt.hasFDerivWithinAt) hi
  rw [show Real.cos '' Ioo 0 π = Ioo (-1) 1 from Real.cosPartialHomeomorph.image_source_eq_target] at hm
  simp only [ContinuousLinearMap.det_toSpanSingleton, abs_neg] at hm
  have he : (fun θ => ENNReal.ofReal |Real.sin θ|) =ᵐ[Radial.polarMeasure]
      (fun θ => ENNReal.ofReal (Real.sin θ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with θ hθ
    rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
  exact ⟨Real.continuous_cos.measurable,by
    unfold polarArea cosineMeasure
    rw [← withDensity_congr_ae he]
    exact hm⟩

/-- Remove the regular factor at the poles in a mode of order `k`. -/
def polarLift (k : ℕ) (p : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ)^k * p (Real.cos θ)

def polarSlope (k : ℕ) (p q : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (k:ℂ)*(Real.sin θ:ℂ)^(k-1)*(Real.cos θ:ℂ)*p (Real.cos θ) -
    (Real.sin θ:ℂ)^(k+1)*q (Real.cos θ)

theorem polarLift_deriv {k : ℕ} {p q : ℝ → ℂ} {θ : ℝ}
    (hp : HasDerivAt p (q (Real.cos θ)) (Real.cos θ)) :
    HasDerivAt (polarLift k p) (polarSlope k p q θ) θ := by
  have hSin := ((Real.hasDerivAt_sin θ).ofReal_comp).pow k
  have hP := hp.scomp θ (Real.hasDerivAt_cos θ)
  apply ((hSin.mul hP).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
  simp only [polarSlope,Function.comp_apply,Complex.real_smul,ofReal_neg,pow_succ,Pi.pow_apply]
  ring

theorem polarFlux_closed_form (k : ℕ) (p q : ℝ → ℂ) (θ : ℝ) :
    Radial.angularMomentum (polarSlope k p q) θ =
      (Real.sin θ:ℂ)^k*((k:ℂ)*(Real.cos θ:ℂ)*p (Real.cos θ) -
        (Real.sin θ:ℂ)^2*q (Real.cos θ)) := by
  cases k with
  | zero => simp [Radial.angularMomentum,polarSlope]; ring
  | succ k =>
    simp only [Radial.angularMomentum,polarSlope,Nat.succ_sub_one,pow_succ,Nat.cast_succ]
    ring

/-- The differential expression after the pole factor and cosine change of variables. -/
def jacobiExpression (k : ℕ) (p q w : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1-(x:ℂ)^2)*w x+2*((k:ℂ)+1)*(x:ℂ)*q x+(k:ℂ)*((k:ℂ)+1)*p x

theorem polarFlux_deriv {k : ℕ} {p q w : ℝ → ℂ} {θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hp : HasDerivAt p (q (Real.cos θ)) (Real.cos θ))
    (hq : HasDerivAt q (w (Real.cos θ)) (Real.cos θ)) :
    HasDerivAt (Radial.angularMomentum (polarSlope k p q))
      (((k:ℂ)^2/(Real.sin θ:ℂ))*polarLift k p θ -
        (Real.sin θ:ℂ)^(k+1)*jacobiExpression k p q w (Real.cos θ)) θ := by
  have hn : (Real.sin θ:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hTrig : (Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hSin := (Real.hasDerivAt_sin θ).ofReal_comp
  have hCos := (Real.hasDerivAt_cos θ).ofReal_comp
  have hP := hp.scomp θ (Real.hasDerivAt_cos θ)
  have hQ := hq.scomp θ (Real.hasDerivAt_cos θ)
  have hD := (hSin.pow k).mul (((hCos.const_mul (k:ℂ)).mul hP).sub ((hSin.pow 2).mul hQ))
  apply (hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y =>
    polarFlux_closed_form k p q Y)).congr_deriv
  have hK : (k:ℂ)*(Real.sin θ:ℂ)^(k-1) = (k:ℂ)*(Real.sin θ:ℂ)^k/(Real.sin θ:ℂ) := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one,pow_succ]
      field_simp [hn]
  simp only [polarLift,jacobiExpression,Function.comp_apply,Complex.real_smul,ofReal_neg,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  rw [hK,pow_succ]
  field_simp [hn]
  linear_combination
    ((k:ℂ)^2*(Real.sin θ:ℂ)^k*p (Real.cos θ) +
      (Real.sin θ:ℂ)^2*(Real.sin θ:ℂ)^k*w (Real.cos θ))*hTrig

theorem polarLift_kerr_equation {M : ℝ} {m : ℤ} {ζ ν : ℂ}
    {p q w : ℝ → ℂ} {θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hp : HasDerivAt p (q (Real.cos θ)) (Real.cos θ))
    (hq : HasDerivAt q (w (Real.cos θ)) (Real.cos θ))
    (he : jacobiExpression m.natAbs p q w (Real.cos θ) -
       (M:ℂ)^2*ζ^2*(Real.cos θ:ℂ)^2*p (Real.cos θ) = ν*p (Real.cos θ)) :
    HasDerivAt (Radial.angularMomentum (polarSlope m.natAbs p q))
      (Radial.angularRhs M (m:ℝ) ζ (ν+(M:ℂ)^2*ζ^2-2*M*(m:ℝ)*ζ) θ *
        polarLift m.natAbs p θ) θ := by
  have hT : (Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hM : (m.natAbs:ℂ)^2 = (m:ℂ)^2 := by
    calc
      _ = (((m.natAbs:ℤ)^2:ℤ):ℂ) := by rw [Int.cast_pow,Int.cast_natCast]
      _ = _ := by rw [Int.natAbs_sq,Int.cast_pow]
  have hE : jacobiExpression m.natAbs p q w (Real.cos θ) =
      ν*p (Real.cos θ)+(M:ℂ)^2*ζ^2*(Real.cos θ:ℂ)^2*p (Real.cos θ) :=
    sub_eq_iff_eq_add.mp he
  apply (polarFlux_deriv hθ hp hq).congr_deriv
  rw [hE,hM]
  simp only [Radial.angularRhs,polarLift,ofReal_div,ofReal_pow,ofReal_intCast]
  rw [show (Real.cos θ:ℂ)^2 = 1-(Real.sin θ:ℂ)^2 by linear_combination hT,
    pow_succ (Real.sin θ:ℂ) m.natAbs]
  ring

end
end ExtremalKerr.AngularSpectral
