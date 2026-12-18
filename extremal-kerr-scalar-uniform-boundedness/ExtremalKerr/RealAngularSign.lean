import ExtremalKerr.Pairing

/-! The scalar separation value is nonnegative for each real-frequency eigenfunction. -/

namespace ExtremalKerr.Radial
noncomputable section
open Set Complex MeasureTheory

theorem Eigenfunction.real_separation_nonneg {M m ω : ℝ} {Λ : ℂ} {f df : ℝ → ℂ}
    (h : Eigenfunction M m (ω:ℂ) Λ f df) :
    0 ≤ Λ.re := by
  let A := M*ω
  let g := fun t => density m f df t+A^2*moment f t-(2*A*m)*mass f t
  have hm := h.mass_int.const_mul (2*A*m)
  have hs := h.moment_int.const_mul (A^2)
  have hsum := h.finite.add hs
  have hn : 0 ≤ ∫ t, g t ∂polarMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [show ∀ᵐ t ∂polarMeasure, t ∈ Ioo 0 Real.pi from ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := (sin_range ht).1
    have he : g t = Real.sin t*normSq (df t) +
        (m-A*Real.sin t^2)^2/Real.sin t*normSq (f t) := by
      dsimp [g,density,mass,moment]
      field_simp [ht'.ne']
      ring
    rw [he]
    positivity [normSq_nonneg (df t),normSq_nonneg (f t)]
  have hv : (∫ t, g t ∂polarMeasure) = energy m f df+A^2*sineMoment f-2*A*m := by
    have hsub := integral_sub hsum hm
    have hadd := integral_add h.finite hs
    simp only [Pi.add_apply] at hsub hadd
    dsimp only [g]
    rw [hsub,hadd,integral_const_mul,integral_const_mul,h.normalized,mul_one]
    rfl
  have hval : Λ = ((energy m f df + A^2*sineMoment f - 2*A*m : ℝ):ℂ) := by
    rw [h.eigenvalue,angularValue]
    dsimp [A]
    push_cast
    ring
  rw [hval,ofReal_re,← hv]
  exact hn

end
end ExtremalKerr.Radial
