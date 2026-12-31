import ExtremalKerr.Boundary

/-! Conditional scalar estimate with an upper half-plane response. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory

variable {M N₀ N : ℝ} {F : Field} {A E : ℤ → ℝ}
  {W : ℤ → Point M → ℂ → ℂ} {U : ℤ → Point M → ℂ} {d : Point M → ℝ}

/-- d is the Boyer–Lindquist time relative to t₀. The phase-independent
normalizations and changes of azimuth are absorbed in W. -/
structure AnalyticInput (M : ℝ) (F : Field) (A E : ℤ → ℝ)
    (W : ℤ → Point M → ℂ → ℂ) (U : ℤ → Point M → ℂ) (d : Point M → ℝ) : Prop where
  early_time : ∀ m (x : Point M), M < x.r → x.r * ‖U m x‖ ≤ A m
  analytic : ∀ m (x : Point M), M < x.r → UpperResponse m (E m) (W m x)
  identification : ∀ m (x : Point M), M < x.r →
    coeff (ringAt F x) m = U m x + (Real.sqrt (x.r^2 + M^2))⁻¹ •
      (∫ ω, integrand (d x) (W m x) (line 0 ω))

theorem AnalyticInput.resolve (h : AnalyticInput M F A E W U d) :
    Resolved M F A E (fun m x ω => integrand (d x) (W m x) (line 0 ω)) U :=
  ⟨h.early_time, fun m x hx => (h.analytic m x hx).trace_meas (d x),
    fun m x hx => (h.analytic m x hx).trace_bound (d x), h.identification⟩

theorem AnalyticInput.before_source (h : AnalyticInput M F A E W U d)
    (m : ℤ) (x : Point M) (hx : M < x.r) (ht : d x < 0) :
    coeff (ringAt F x) m = U m x := by
  rw [h.identification m x hx, ((h.analytic m x hx).retarded ht).2, smul_zero, add_zero]

theorem scalar_estimate (h : AnalyticInput M F A E W U d)
    (hM : 0 < M) (hreg : RegularTrace M F)
    (hA : InitialBudget A N₀) (hE : SquareBudget E N) :
    AbsoluteBound M F (inversionBound N₀ N) ∧
    (∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
      sSup (exteriorValues M δ F) ≤ inversionBound N₀ N / (M+δ)) ∧
    (∀ m (x : Point M), M < x.r → d x < 0 → coeff (ringAt F x) m = U m x) := by
  have ha := h.resolve.absolute hM hreg hA hE
  exact ⟨ha,fun _ hδ => ha.supremum hM hδ,h.before_source⟩

end
end ExtremalKerr

