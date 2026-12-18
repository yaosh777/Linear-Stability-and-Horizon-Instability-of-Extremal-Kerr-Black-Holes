import ExtremalKerr.AngularCoordinates
import ExtremalKerr.AngularHilbertSpace

/-! The pole factor identifies the polar square norm with the Jacobi square norm. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex MeasureTheory Set
open scoped Real

def polarUnlift (k : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f (Real.arccos x)/(Real.sin (Real.arccos x):ℂ)^k

theorem polarLift_unlift (k : ℕ) (f : ℝ → ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    polarLift k (polarUnlift k f) θ = f θ := by
  have hn : (Real.sin θ:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  unfold polarLift polarUnlift
  rw [Real.arccos_cos hθ.1.le hθ.2.le,mul_div_left_comm,div_self (pow_ne_zero _ hn),mul_one]

theorem polarUnlift_lift (k : ℕ) (p : ℝ → ℂ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    polarUnlift k (polarLift k p) x = p x := by
  have hθ : Real.arccos x ∈ Ioo 0 π := ⟨Real.arccos_pos.mpr hx.2,Real.arccos_lt_pi.mpr hx.1⟩
  have hn : (Real.sin (Real.arccos x):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  unfold polarUnlift polarLift
  rw [Real.cos_arccos hx.1.le hx.2.le,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

theorem polarLift_normSq (m : ℤ) (p : ℝ → ℂ) (θ : ℝ) :
    normSq (polarLift m.natAbs p θ) = weightReal m (Real.cos θ)*normSq (p (Real.cos θ)) := by
  unfold polarLift weightReal
  rw [normSq_mul,map_pow,normSq_ofReal]
  rw [show Real.sin θ*Real.sin θ = 1-Real.cos θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ]]

theorem polarLift_mass (m : ℤ) (p : ℝ → ℂ) :
    (∫ θ, Radial.mass (polarLift m.natAbs p) θ ∂Radial.polarMeasure) =
      ∫ x in (-1:ℝ)..1, weightReal m x*normSq (p x) := by
  have hi : InjOn Real.cos (Ioo 0 π) :=
    Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt) hi
    (fun x => weightReal m x*normSq (p x))
  rw [show Real.cos '' Ioo 0 π = Ioo (-1) 1 from Real.cosPartialHomeomorph.image_source_eq_target] at h
  rw [intervalIntegral.integral_of_le (by norm_num),← setIntegral_congr_set Ioo_ae_eq_Ioc,h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [abs_neg,abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2),smul_eq_mul,Radial.mass,polarLift_normSq]

theorem polarLift_mass_jacobi (m : ℤ) (p : ℝ → ℂ) :
    (∫ θ, Radial.mass (polarLift m.natAbs p) θ ∂Radial.polarMeasure) =
      ∫ x : ClosedCosineInterval, normSq (p x) ∂jacobiMeasure m := by
  rw [integral_jacobiMeasure m (fun x => normSq (p x)),polarLift_mass]
  rfl

theorem polarSlope_continuous_of_cosine (k : ℕ) {p q : ℝ → ℂ}
    (hp : Continuous (fun θ => p (Real.cos θ))) (hq : Continuous (fun θ => q (Real.cos θ))) :
    Continuous (polarSlope k p q) := by
  have hSin := continuous_ofReal.comp Real.continuous_sin
  have hCos := continuous_ofReal.comp Real.continuous_cos
  unfold polarSlope
  exact (((continuous_const.mul (hSin.pow _)).mul hCos).mul hp).sub ((hSin.pow _).mul hq)

theorem polarLift_finite_energy_of_cosine (m : ℤ) {p q : ℝ → ℂ}
    (hp : Continuous (fun θ => p (Real.cos θ))) (hq : Continuous (fun θ => q (Real.cos θ))) :
    Integrable (Radial.density (m:ℝ) (polarLift m.natAbs p) (polarSlope m.natAbs p q))
      Radial.polarMeasure := by
  have hSlope := polarSlope_continuous_of_cosine m.natAbs hp hq
  let f := fun θ => Real.sin θ*normSq (polarSlope m.natAbs p q θ)+
    (m:ℝ)^2*Real.sin θ^(2*m.natAbs-1)*normSq (p (Real.cos θ))
  have hf : Continuous f :=
    (Real.continuous_sin.mul (continuous_normSq.comp hSlope)).add
      ((continuous_const.mul (Real.continuous_sin.pow _)).mul (continuous_normSq.comp hp))
  apply (hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with θ hθ
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  change f θ = _
  unfold Radial.density f
  have hm : m.natAbs = 0 → m = 0 := Int.natAbs_eq_zero.mp
  by_cases hk : m.natAbs = 0
  · simp [hm hk]
  · have he : (Real.sin θ)^ (2*m.natAbs-1) = (Real.sin θ)^(2*m.natAbs)/Real.sin θ := by
      rw [eq_div_iff hs.ne',← pow_succ,show 2*m.natAbs-1+1 = 2*m.natAbs by omega]
    rw [he,polarLift_normSq]
    rw [weightReal,show 1-Real.cos θ^2 = Real.sin θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ],← pow_mul]
    ring

theorem polarLift_finite_energy (m : ℤ) {p q : ℝ → ℂ} (hp : Continuous p) (hq : Continuous q) :
    Integrable (Radial.density (m:ℝ) (polarLift m.natAbs p) (polarSlope m.natAbs p q))
      Radial.polarMeasure :=
  polarLift_finite_energy_of_cosine m (hp.comp Real.continuous_cos) (hq.comp Real.continuous_cos)

end
end ExtremalKerr.AngularSpectral
