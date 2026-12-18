import ExtremalKerr.Signal
import ExtremalKerr.AxialEnergy
import ExtremalKerr.Scalar

/-!
# From the forward transform of the switched field to closed-exterior bounds

This reduction no longer has a real-axis identification, a short-time
summability hypothesis, or a modal square-summability hypothesis. It
still needs a continuation theorem and finite-time Cauchy theory.
-/

namespace ExtremalKerr
noncomputable section
open Real MeasureTheory Set

/-- A continuation at each spatial point. The height may depend on the
point and the azimuthal number. The source coefficient E m is uniform
in space. -/
def Continuation (M γ t₀ : ℝ) (χ : ℝ → ℂ) (F : Field) (E : ℤ → ℝ) : Prop :=
  ∀ m r, M < r → ∀ θ ∈ Icc 0 π, ∃ W : ℂ → ℂ,
    UpperResponse m (E m) W ∧ ∃ a : ℝ, 0 < a ∧ γ*M < a ∧
      ∀ ω, W (line a ω) = laplace a (signal M t₀ F χ m r θ) ω

variable {M b L γ t₀ : ℝ} {χ : ℝ → ℂ} {F G H : Field} {E : ℤ → ℝ}

theorem Continuation.invert (hs : Continuation M γ t₀ χ F E)
    (hM : 0 < M) (hc : Switch χ b) (hf : Joint F) (hg : Growth M γ F) :
    ∀ m r θ, ∃ W : ℂ → ℂ, M < r → θ ∈ Icc 0 π →
      UpperResponse m (E m) W ∧ ∀ d,
      (∫ ω, integrand d W (line 0 ω)) = signal M t₀ F χ m r θ d := by
  intro m r θ
  by_cases hr : M < r
  · by_cases hθ : θ ∈ Icc 0 π
    · obtain ⟨W,hw,a,ha,hγ,he⟩ := hs m r hr θ hθ
      obtain ⟨B,ho⟩ := signal_order hM hf hc hg t₀ m hr hθ
      exact ⟨W,fun _ _ => ⟨hw,hw.identify_of_order ho ha hγ he⟩⟩
    · exact ⟨0,fun _ h => False.elim (hθ h)⟩
  · exact ⟨0,fun h => False.elim (hr h)⟩

theorem Continuation.to_input (hs : Continuation M γ t₀ χ F E)
    (hM : 0 < M) (hc : Switch χ b) (hf : Joint F) (hg : Growth M γ F)
    {A : ℤ → ℝ} (hA : ∀ m (x : Point M), x.r * ‖shortPart F χ m x‖ ≤ A m) :
    ∃ W : ℤ → ℝ → ℝ → ℂ → ℂ,
      AnalyticInput M F A E (fun m x => W m x.r x.θ)
        (shortPart F χ) (relativeTime t₀) := by
  choose W hw using hs.invert hM hc hf hg
  refine ⟨W,fun m x _ => hA m x,fun m x hx => (hw m _ _ hx x.polar).1,?_⟩
  intro m x hx
  rw [(hw m _ _ hx x.polar).2]
  exact signal_split hM t₀ F χ m x

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : X → RingField} {C : ℝ}

/-- Qualitative form of the original question. The hypotheses concern
finite-time regularity, exponential growth, the squared norm of a family
of source components J, and the continuation of the forward transform.
The closed-exterior estimate includes uniform absolute modal summability. -/
theorem bounded_of_continuation
    (hM : 0 < M) (hc : Switch χ b)
    (hearly : EarlyRegular M b L F G H) (hg : Growth M γ F)
    (hJ : FiniteEnergy μ J) (hC : 0 ≤ C)
    (hs : Continuation M γ t₀ χ F (fun m => C * axialSize μ J m)) :
    ∃ K : ℝ, 0 ≤ K ∧ AbsoluteBound M F (inversionBound (shortBudget K) (C*fullSize μ J)) ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ inversionBound (shortBudget K) (C*fullSize μ J) / (M+δ) := by
  obtain ⟨K,hK,hshort⟩ := hearly.short hM hc
  obtain ⟨W,hi⟩ := hs.to_input hM hc hearly.field hg hshort
  have hb := scalar_estimate hi hM (hearly.field.trace M) (short_initial hK)
    (hJ.budget.const_mul hC)
  exact ⟨K,hK,hb.1,hb.2.1⟩

end
end ExtremalKerr

