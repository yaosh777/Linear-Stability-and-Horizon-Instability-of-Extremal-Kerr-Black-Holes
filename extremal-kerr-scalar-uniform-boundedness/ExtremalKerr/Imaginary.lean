import ExtremalKerr.Holomorphic
import ExtremalKerr.Continuation

/-!
# Identification by testing only imaginary frequencies

A positive imaginary parameter in the original transform is a real
exponential weight in physical time. The identity theorem propagates
agreement from the imaginary half-line throughout the common domain.
-/

namespace ExtremalKerr
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology Real

variable {B γ t₀ C : ℝ} {m : ℤ} {W : ℂ → ℂ} {f : ℝ → ℂ}

theorem timeTransform_imag (f : ℝ → ℂ) (a : ℝ) :
    timeTransform f (line a 0) = ((2*Real.pi : ℝ):ℂ)⁻¹ * ∫ t, damp a f t := by
  rw [timeTransform_line, laplace,forward]
  simp

theorem UpperResponse.match_high (h : UpperResponse m C W)
    (hf : ExponentialOrder f B γ t₀)
    (he : ∀ᶠ a : ℝ in atTop, W (line a 0) = timeTransform f (line a 0)) :
    EqOn W (timeTransform f) {z : ℂ | max 0 γ < z.im} := by
  let s := {z : ℂ | max 0 γ < z.im}
  have hs : IsOpen s := isOpen_lt continuous_const continuous_im
  have hc : Convex ℝ s := convex_halfSpace_gt Complex.imLm.isLinear _ 
  have h1 : DifferentiableOn ℂ W s :=
    h.hol.mono (fun z hz => show 0 < z.im from lt_of_le_of_lt (le_max_left 0 γ) hz)
  have h2 : DifferentiableOn ℂ (timeTransform f) s := fun _ hz =>
    (hf.transform_diff (lt_of_le_of_lt (le_max_right 0 γ) hz)).differentiableWithinAt
  obtain ⟨a,ha⟩ := eventually_atTop.1 he
  let b := max a (max 0 γ) + 1
  have hb : max 0 γ < b := by unfold b; linarith [le_max_right a (max 0 γ)]
  have hba : a < b := by unfold b; linarith [le_max_left a (max 0 γ)]
  have hz : line b 0 ∈ s := by change max 0 γ < (line b 0).im; rwa [line_im]
  refine (h1.analyticOnNhd hs).eqOn_of_preconnected_of_mem_closure
    (h2.analyticOnNhd hs) hc.isPreconnected hz ?_
  have hl : Continuous (fun y : ℝ => line y 0) := by unfold line; fun_prop
  have ht : Tendsto (fun y : ℝ => line y 0) (𝓝[>] b) (𝓝 (line b 0)) :=
    hl.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : b < y := hy
  refine ⟨ha y (hba.trans hy').le, ?_⟩
  intro heq
  have hh : line y 0 = line b 0 := heq
  have := congrArg Complex.im hh
  rw [line_im,line_im] at this
  exact hy'.ne this.symm

/-- Matching on the positive imaginary axis only, for sufficiently
large heights. There is no oscillatory integral in this hypothesis. -/
def ImaginaryMatch (M t₀ : ℝ) (χ : ℝ → ℂ) (F : Field) (E : ℤ → ℝ) : Prop :=
  ∀ m r, M < r → ∀ θ ∈ Icc 0 Real.pi, ∃ W : ℂ → ℂ,
    UpperResponse m (E m) W ∧
      ∀ᶠ a : ℝ in atTop, W (line a 0) =
        ((2*Real.pi : ℝ):ℂ)⁻¹ * ∫ t, damp a (signal M t₀ F χ m r θ) t

variable {M b L : ℝ} {χ : ℝ → ℂ} {F G H : Field} {E : ℤ → ℝ}

theorem ImaginaryMatch.continuation (h : ImaginaryMatch M t₀ χ F E)
    (hM : 0 < M) (hc : Switch χ b) (hf : Joint F) (hg : Growth M γ F) :
    Continuation M γ t₀ χ F E := by
  intro m r hr θ hθ
  obtain ⟨W,hw,hi⟩ := h m r hr θ hθ
  obtain ⟨K,ho⟩ := signal_order hM hf hc hg t₀ m hr hθ
  have he := hw.match_high ho (by simpa only [timeTransform_imag] using hi)
  let a := max 0 (γ*M) + 1
  have ha : max 0 (γ*M) < a := lt_add_one _
  refine ⟨W,hw,a,(le_max_left _ _).trans_lt ha,(le_max_right _ _).trans_lt ha,?_⟩
  intro ω
  rw [← timeTransform_line]
  exact he (by change max 0 (γ*M) < (line a ω).im; rwa [line_im])

end
end ExtremalKerr

