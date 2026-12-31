import ExtremalKerr.KerrNearRealEdges
import ExtremalKerr.KerrSpatialInversion

/-! Contour inversion with a lower height that can approach the real axis
while the frequency interval and common angular cutoff expand. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set AngularSpectral Chart
open scoped Topology InnerProductSpace Real
attribute [local instance] positivePeriod

set_option maxHeartbeats 850000 in
/-- The tested Cauchy inversion remains valid along varying positive lower
heights. The angular cutoff is admissible on the enlarged rectangle,
including both side neighborhoods down to the real axis. -/
theorem CauchyEstimates.varyingHeight_spatialCauchySignal_inversion
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M) (hF : FrameSmooth M F)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ {b : ℝ}, σ < b → ∀ (d : ℝ) (m : ℤ) (N : ℝ → ℕ) (a : ℝ → ℝ),
      Tendsto N atTop atTop →
      (∀ᶠ R in atTop, a R ∈ Ioc 0 b) →
      (∀ᶠ R : ℝ in atTop, ∀ ζ ∈ Complex.reProdIm (Icc (-R-1) (R+1)) (Icc 0 (max 1 b)),
        8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)) →
      let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
      Tendsto (fun R => ((2*π:ℝ):ℂ)⁻¹ * ∫ x in -R..R, oscillate d (ExtremalKerr.line (a R) x) *
        kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line (a R) x))
        atTop (𝓝 (kerrSpatialCauchySignal M h.cont timeCutoff m ψ d)) := by
  obtain ⟨σ,hσ,hInv⟩ := h.positiveLine_spatialCauchySignal_inversion hM hF hψ hψc
  refine ⟨σ,hσ,?_⟩
  intro b hb d m N a hN ha hGap
  have hb₀ : 0 < b := hσ.trans_lt hb
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let V := fun R ζ => oscillate d ζ*kerrExtendedSpatialPairing hM m (N R) L ψ ζ
  let G := fun R ζ => oscillate d ζ*kerrCumulativeSpatialPairing hM m (N R) L ψ ζ
  let Bottom := fun R : ℝ => ∫ x in -R..R, G R (ExtremalKerr.line (a R) x)
  let Top := fun R : ℝ => ∫ x in -R..R, G R (ExtremalKerr.line b x)
  let k : ℂ := ((2*π:ℝ):ℂ)⁻¹
  have hTopGap : ∀ᶠ R : ℝ in atTop,
      ∀ ζ ∈ Complex.reProdIm (uIcc (-R) R) (uIcc b b),
        8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R) := by
    filter_upwards [hGap,eventually_ge_atTop (0:ℝ)] with R hR hR₀ ζ hz
    have hx : ζ.re ∈ Icc (-R) R := by
      simpa only [uIcc_of_le (neg_le_self hR₀)] using (Complex.mem_reProdIm.mp hz).1
    have hhb : ζ.im = b := by simpa only [uIcc_self,mem_singleton_iff] using
      (Complex.mem_reProdIm.mp hz).2
    exact hR ζ (Complex.mem_reProdIm.mpr
      ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,by rw [hhb]; exact ⟨hb₀.le,le_max_right _ _⟩⟩)
  have hTop : Tendsto (fun R => k*Top R) atTop (𝓝 (kerrSpatialCauchySignal M h.cont timeCutoff m ψ d)) :=
    hInv hb₀ hb d m N hN hTopGap
  have hBounds : ∀ᶠ R in atTop, a R ∈ Icc 0 b ∧ b ∈ Icc 0 b :=
    ha.mono fun R hR => ⟨⟨hR.1.le,hR.2⟩,⟨hb₀.le,le_rfl⟩⟩
  have hEnds {x : ℝ → ℝ} (hX : ∀ᶠ R : ℝ in atTop, x R ∈ Icc (-R) R) :
      ∀ᶠ R : ℝ in atTop,
        ∀ ζ ∈ Complex.reProdIm (Icc (x R-1) (x R+1)) (Icc 0 (max 1 b)),
          8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R) := by
    filter_upwards [hGap,hX] with R hR hx ζ hz
    have hh := Complex.mem_reProdIm.mp hz
    exact hR ζ (Complex.mem_reProdIm.mpr
      ⟨⟨by linarith [hh.1.1,hx.1],by linarith [hh.1.2,hx.2]⟩,hh.2⟩)
  have hRight := h.extendedSpatialPairing_vertical_zero_varying hM hF hb₀.le d m N
    (x := id) (a := a) (b := fun _ => b) tendsto_abs_atTop_atTop hBounds
    (hEnds ((eventually_ge_atTop (0:ℝ)).mono fun R hR => ⟨neg_le_self hR,le_rfl⟩)) hψ hψc
  have hLeft := h.extendedSpatialPairing_vertical_zero_varying hM hF hb₀.le d m N
    (x := fun R => -R) (a := a) (b := fun _ => b) (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot)
    hBounds (hEnds ((eventually_ge_atTop (0:ℝ)).mono fun R hR => ⟨le_rfl,neg_le_self hR⟩)) hψ hψc
  have hSides : Tendsto (fun R => I*(∫ η in a R..b, V R (ExtremalKerr.line η (-R))) -
      I*(∫ η in a R..b, V R (ExtremalKerr.line η R))) atTop (𝓝 0) := by
    simpa only [id_eq,mul_zero,sub_zero] using (hLeft.const_mul I).sub (hRight.const_mul I)
  have hDiff : Tendsto (fun R => Bottom R-Top R) atTop (𝓝 0) := by
    apply hSides.congr'
    filter_upwards [ha,hGap,eventually_ge_atTop (0:ℝ)] with R haR hR hR₀
    let Ω := {ζ : ℂ | 0 < ζ.im} ∩
      {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)}
    have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
    have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const)
    have hEq (ζ : ℂ) (hζ : ζ ∈ Ω) : V R ζ = G R ζ := by
      change oscillate d ζ*kerrExtendedSpatialPairing hM m (N R) L ψ ζ =
        oscillate d ζ*kerrCumulativeSpatialPairing hM m (N R) L ψ ζ
      rw [h.extendedSpatialPairing_eq_upper hM m (N R) hζ.1 hζ.2 hψ hψc]
    have hD : DifferentiableOn ℂ (V R) Ω := by
      have hp : Differentiable ℂ (oscillate d) := by unfold oscillate; fun_prop
      exact (hp.differentiableOn.mul (h.cumulativeSpatialPairing_hol hM m (N R) hΩ
        (fun ζ hζ => hζ) hψ hψc)).congr hEq
    have hSub : Complex.reProdIm (uIcc (-R) R) (uIcc (a R) b) ⊆ Ω := by
      intro ζ hζ
      have hξ := Complex.mem_reProdIm.mp hζ
      have hxx : ζ.re ∈ Icc (-R) R := by simpa only [uIcc_of_le (neg_le_self hR₀)] using hξ.1
      have hη : ζ.im ∈ Icc (a R) b := by simpa only [uIcc_of_le haR.2] using hξ.2
      exact ⟨haR.1.trans_le hη.1,hR ζ (Complex.mem_reProdIm.mpr
        ⟨⟨by linarith [hxx.1],by linarith [hxx.2]⟩,
          ⟨haR.1.le.trans hη.1,hη.2.trans (le_max_right _ _)⟩⟩)⟩
    have he := integral_boundary_rect_eq_zero_of_differentiableOn (V R)
      (ExtremalKerr.line (a R) (-R)) (ExtremalKerr.line b R)
      (hD.mono (by simpa only [line_re,line_im] using hSub))
    simp only [line_re,line_im,smul_eq_mul] at he
    have haEq : (∫ x in -R..R, V R (ExtremalKerr.line (a R) x)) = Bottom R :=
      intervalIntegral.integral_congr fun x hx => hEq _ (hSub (Complex.mem_reProdIm.mpr
        ⟨by simpa only [line_re] using hx,by simp only [line_im,left_mem_uIcc]⟩))
    have hbEq : (∫ x in -R..R, V R (ExtremalKerr.line b x)) = Top R :=
      intervalIntegral.integral_congr fun x hx => hEq _ (hSub (Complex.mem_reProdIm.mpr
        ⟨by simpa only [line_re] using hx,by simp only [line_im,right_mem_uIcc]⟩))
    change (∫ x in -R..R, V R (ExtremalKerr.line (a R) x)) -
      (∫ x in -R..R, V R (ExtremalKerr.line b x)) +
      I*(∫ η in a R..b, V R (ExtremalKerr.line η R)) -
      I*(∫ η in a R..b, V R (ExtremalKerr.line η (-R))) = 0 at he
    rw [haEq,hbEq] at he
    linear_combination -he
  simpa only [mul_zero,zero_add,mul_sub,sub_add_cancel] using (hDiff.const_mul k).add hTop

end
end ExtremalKerr

