import ExtremalKerr.KerrCauchyMode
import ExtremalKerr.KerrStrongMode
import ExtremalKerr.KerrProjectedIdentification

/-! The strong stationary equation and Green identification for the actual high-line transform. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Set MeasureTheory Metric AngularSpectral Radial.Entire Chart
open scoped Topology
attribute [local instance] positivePeriod

/-- The high-line Cauchy transform solves the equation with values in the
complete angular coefficient space, in the domain of the angular operator. -/
theorem CauchyEstimates.highLineStrong {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, 0 < s ∧ ∀ m : ℤ,
      let ζ : ℂ := (s:ℂ)*I
      let R := kerrLaplaceState M h.cont χ ζ m
      let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
      Integrable (fun y => ‖(kerrAxisWeight M s y:ℂ) • R y‖^2) ∧
      ∃ (V₁ : ℝ → AngularCoefficients) (hDom : ∀ y, SphericalDomain m (R y)),
        (∀ y, HasDerivAt R (V₁ y) y) ∧
        ∀ y, HasDerivAt V₁ (L y - kerrModeAxisQ M (m:ℝ) (ζ,0) y • R y +
          (sphericalOperator m (R y) (hDom y) + kerrModePotential M m ζ (R y))) y := by
  filter_upwards [h.highLineMode hM,eventually_gt_atTop (0:ℝ)] with s hs hs₀
  obtain ⟨U,V,hUV,hS,hW⟩ := hs
  refine ⟨hs₀,?_⟩
  intro m
  let ζ : ℂ := (s:ℂ)*I
  let R := kerrLaplaceState M h.cont χ ζ m
  let P := logarithmicModeCoefficients M s m U V
  let r := fun y => M+Real.exp y
  let T := kerrRadialFactor M (m:ℝ) ζ
  obtain ⟨hI,hRep⟩ := hW m
  have hr (y : ℝ) : M < r y := lt_add_of_pos_right _ (Real.exp_pos _)
  have hProfile := profileMode_continuous m U.u V.u
  have hEq (y : ℝ) : polarCoefficients m (polarCurve hProfile (r y)) =
      laplaceAngularCoefficients h.cont χ ζ m (r y) := by
    apply (polarFourier m).symm.injective
    exact Lp.ext ((polarCoefficients_polarCurve_ae m hProfile (r y)).trans (hRep _ (hr y)).symm)
  have hVal (y : ℝ) : P y = R y := by
    have he : polarCurve (logarithmicModeValue_continuous M s m U V) y =
        T y • polarCurve hProfile (r y) := by
      ext θ
      rfl
    change polarCoefficients m (polarCurve (logarithmicModeValue_continuous M s m U V) y) =
      T y • laplaceAngularCoefficients h.cont χ ζ m (r y)
    rw [he,map_smul,hEq]
  have heq : P = R := funext hVal
  refine ⟨hI,?_⟩
  change ∃ (V₁ : ℝ → AngularCoefficients) (hDom : ∀ y, SphericalDomain m (R y)),
    (∀ y, HasDerivAt R (V₁ y) y) ∧
    ∀ y, HasDerivAt V₁ (logarithmicSourceCoefficients M b s (h.components.continuous 0) m y -
      kerrModeAxisQ M (m:ℝ) (ζ,0) y • R y +
      (sphericalOperator m (R y) (hDom y) + kerrModePotential M m ζ (R y))) y
  rw [← heq]
  exact hUV.strongMode hS h.components h.switch m

/-- For radially compact forcing separated from both ends, the high-line
transform agrees with the Green response on every regular angular contour. -/
theorem CauchyEstimates.highLine_matchesGreen {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (c : ℂ) (r : ℝ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
      let V := kerrModePotential M m ζ
      let P := normalizedCircle (angularResolvent m V) c r
      0 < r →
      (∀ ν ∈ closedBall c r, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ)) →
      (∀ ν ∈ sphere c r, uniformlySeparated m ν) →
      (∀ ν ∈ sphere c r, IsUnit (neumannFactor m V ν)) →
      P*P = P → FiniteDimensional ℂ (LinearMap.range P.toLinearMap) →
      (∃ a b : ℝ, ∀ y ∉ Icc a b, L y = 0) →
      ∀ y, P (kerrLaplaceState M h.cont χ ζ m y) = kerrContourSource hM m c r ζ L y := by
  filter_upwards [h.highLineStrong hM] with s hs
  intro m c r
  dsimp only
  intro hr hReg hSep hUnit hP hFin hS
  obtain ⟨a,d,hSupport⟩ := hS
  obtain ⟨hI,V₁,hDom,hR,hV⟩ := hs.2 m
  let ζ : ℂ := (s:ℂ)*I
  have hIm : ζ.im = s := by simp [ζ,mul_im]
  have hζ : 0 < ζ.im := hIm.symm ▸ hs.1
  have hL := logarithmicSourceCoefficients_continuous M b s (h.components.continuous 0) m
  have hMatch := kerrContourSource_matches_projection hM m hr hζ hReg hSep hUnit hP hFin
    hL (a := a) (b := d) hSupport hR hDom hV (by simpa only [hIm] using hI)
  exact fun y => (hMatch y).1

end
end ExtremalKerr

