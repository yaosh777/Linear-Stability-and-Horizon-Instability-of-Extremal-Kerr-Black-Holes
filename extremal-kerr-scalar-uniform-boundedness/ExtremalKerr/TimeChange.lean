import ExtremalKerr.Imaginary

/-! Converting the imaginary-axis test to the original Cauchy time τ. -/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
attribute [local instance] positivePeriod

/-- At fixed radius the original azimuthal coefficient is switched
before the change to dimensionless relative time. -/
def switchedMode (F : Field) (χ : ℝ → ℂ) (m : ℤ) (r θ t : ℝ) :=
  χ t * coeff (F t r θ) m

def timeFactor (M t₀ r a : ℝ) : ℂ :=
  (radiusNorm M r : ℂ) * (Real.exp (a * offsetTime M t₀ r) : ℂ)

theorem damp_change {M : ℝ} (hM : 0 < M) (t₀ r θ a d : ℝ)
    (F : Field) (χ : ℝ → ℂ) (m : ℤ) :
    damp a (signal M t₀ F χ m r θ) d =
      timeFactor M t₀ r a * damp (a/M) (switchedMode F χ m r θ) (ingoingTime M t₀ r d) := by
  have he : -a*d = a * offsetTime M t₀ r + -(a/M) * ingoingTime M t₀ r d := by
    unfold ingoingTime
    field_simp
    ring
  simp only [damp, signal, timeFactor, switchedMode]
  rw [he, Real.exp_add, Complex.ofReal_mul]
  ring

theorem integral_change {M : ℝ} (hM : 0 < M) (t₀ r : ℝ) (g : ℝ → ℂ) :
    (∫ d, g (ingoingTime M t₀ r d)) =
      (M : ℂ)⁻¹ * (∫ t, g t) := by
  unfold ingoingTime
  rw [integral_add_right_eq_self (fun t => g (M*t)) (offsetTime M t₀ r),
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hM),
    Complex.real_smul, Complex.ofReal_inv]

theorem transform_change {M : ℝ} (hM : 0 < M) (t₀ r θ a : ℝ)
    (F : Field) (χ : ℝ → ℂ) (m : ℤ) :
    (∫ d, damp a (signal M t₀ F χ m r θ) d) =
      timeFactor M t₀ r a * ((M : ℂ)⁻¹ *
        ∫ t, damp (a/M) (switchedMode F χ m r θ) t) := by
  simp_rw [damp_change hM]
  rw [integral_const_mul, integral_change hM]

variable {M γ b t₀ : ℝ} {χ : ℝ → ℂ} {F : Field} {E : ℤ → ℝ}

theorem switched_order (hf : Joint F) (hc : Switch χ b) (hg : Growth M γ F)
    (m : ℤ) {r θ : ℝ} (hr : M < r) (hθ : θ ∈ Icc 0 π) :
    ∃ B, ExponentialOrder (switchedMode F χ m r θ) B γ 0 := by
  obtain ⟨B,_,hB⟩ := hg r hr θ hθ
  have ht : Continuous (fun t => F t r θ) :=
    Continuous.comp hf (continuous_id'.prodMk (continuous_const.prodMk continuous_const))
  refine ⟨B,hc.cont.mul ((coeff_lipschitz m).continuous.comp ht),?_,?_⟩
  · intro t hh
    rw [switchedMode,hc.before t hh,zero_mul]
  · intro t hh
    rw [switchedMode,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc.size t)).trans
      ((coeff_le (F t r θ) m).trans (hB t hh.le))

/-- The direct transform to be compared with the stationary response.
The time variable here is precisely the ingoing time on the Cauchy slices. -/
def directValue (M t₀ : ℝ) (F : Field) (χ : ℝ → ℂ) (m : ℤ) (r θ a : ℝ) :=
  ((2*π : ℝ):ℂ)⁻¹ * (timeFactor M t₀ r a * ((M : ℂ)⁻¹ *
    ∫ t, damp (a/M) (switchedMode F χ m r θ) t))

def StationaryTest (M t₀ : ℝ) (χ : ℝ → ℂ) (F : Field) (E : ℤ → ℝ) : Prop :=
  ∀ m r, M < r → ∀ θ ∈ Icc 0 π, ∃ W : ℂ → ℂ,
    UpperResponse m (E m) W ∧
      ∀ᶠ a : ℝ in atTop, W (line a 0) = directValue M t₀ F χ m r θ a

theorem StationaryTest.imaginary (h : StationaryTest M t₀ χ F E) (hM : 0 < M) :
    ImaginaryMatch M t₀ χ F E := by
  intro m r hr θ hθ
  obtain ⟨W,hw,hd⟩ := h m r hr θ hθ
  refine ⟨W,hw,?_⟩
  filter_upwards [hd] with a ha
  rw [ha,transform_change hM]
  rfl

end
end ExtremalKerr

