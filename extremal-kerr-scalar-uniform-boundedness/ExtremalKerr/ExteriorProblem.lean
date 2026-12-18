import ExtremalKerr.CanonicalSwitch
import ExtremalKerr.AxialTraces
import ExtremalKerr.SliceEnergy
import ExtremalKerr.CauchyReduction

/-!
# Reduction for the geometric Cauchy problem with a fixed smooth cutoff

The data specify a scalar field and a normal derivative. We use the
actual real and imaginary derivatives of the original solution. The
assumptions below contain no Laplace-integrability conditions on any
time derivatives, and no separately supplied azimuthal derivative fields.
-/

namespace ExtremalKerr
noncomputable section
open Set Real
open Chart.Energy
attribute [local instance] positivePeriod

variable {M R₀ t₀ : ℝ} {f g : Datum} {F : Field} {U V : Scalar}
  {J : Fin 7 → Field}

/-- The real and imaginary parts have a joint energy estimate on every
finite interval. No transform or growth assumption occurs here. -/
theorem Chart.Classical.energy (h : Chart.Classical M F U V)
    (hc : Chart.CauchySolution M f g F) (hM : 0 < M) (hR : M ≤ R₀)
    (hs : Localized M R₀ f g) {t L : ℝ} (ht : 0 ≤ t) (hL : R₀+128*t < L) :
    exp (-(64/M)*t) * (U.slice M L t + V.slice M L t) +
      (U.horizonLoss M t + V.horizonLoss M t) ≤ U.slice M R₀ 0 + V.slice M R₀ 0 ∧
    (∫ r in M..L, avg 0 U.firstDensity t r) + (∫ r in M..L, avg 0 V.firstDensity t r) ≤
      8 * exp (64/M*t) * (U.slice M R₀ 0 + V.slice M R₀ 0) := by
  obtain ⟨su,sv⟩ := h.solutions hc.equation
  obtain ⟨hu,hv⟩ := h.initial_support hc hM hs
  constructor
  · linarith only [su.finite_energy hM hu hR ht hL,sv.finite_energy hM hv hR ht hL]
  · linarith only [su.first_derivatives hM hu hR ht hL,sv.first_derivatives hM hv hR ht hL]

theorem Chart.Classical.support (h : Chart.Classical M F U V)
    (hM : 0 < M) (hs : Localized M R₀ f g) (hc : Chart.CauchySolution M f g F) :
    SpatialSupport M R₀ U ∧ SpatialSupport M R₀ V := by
  have he (t) (ht : 0 < t) (r) (hr : M < r) (ha : R₀+128*t < r)
      (θ) (hθ : θ ∈ Ioo 0 π) (a) : U.u (t,r,θ,a) = 0 ∧ V.u (t,r,θ,a) = 0 := by
    apply Chart.combine_zero
    rw [← h.values t ht.le r hr.le θ (Ioo_subset_Icc_self hθ),Chart.lift,
      hc.front hM hs ht.le hr ha (Ioo_subset_Icc_self hθ)]
    rfl
  exact ⟨fun t ht r hr ha θ hθ a => (he t ht r hr ha θ hθ a).1,
    fun t ht r hr ha θ hθ a => (he t ht r hr ha θ hθ a).2⟩

theorem Chart.Classical.cut_values (h : Chart.Classical M F U V)
    (t : ℝ) {r θ : ℝ} (hr : M < r) (hθ : θ ∈ Icc 0 π) (a : ℝ) :
    Chart.cut timeCutoff (Chart.lift F) t r θ a =
      Chart.combine ((U.switched M t).u (r,θ,a)) ((V.switched M t).u (r,θ,a)) := by
  simp only [Chart.cut,timeCutoff,Scalar.switched,clipped,ContinuousMap.coe_mk,
    clip,max_eq_right hr.le,max_eq_right hθ.1,min_eq_right hθ.2]
  rcases le_or_gt 0 t with ht|ht
  · rw [h.values t ht r hr.le θ hθ a]
    unfold Chart.combine
    push_cast
    ring
  · simp [ramp_off (by linarith : t ≤ 1),Chart.combine]

theorem Chart.Classical.switched_estimates (h : Chart.Classical M F U V)
    (hM : 0 < M) (hs : Localized M R₀ f g) (hc : Chart.CauchySolution M f g F)
    {k k' : ℝ} (hu : DerivativeGrowth M k U) (hv : DerivativeGrowth M k' V) :
    SpatialEstimates M timeCutoff F := by
  obtain ⟨hs₁,hs₂⟩ := h.support hM hs hc
  refine ⟨⟨k+1,U.switched M,Scalar.switched_evolution hM hu hs₁ h.left,?_⟩,
    ⟨k'+1,V.switched M,Scalar.switched_evolution hM hv hs₂ h.right,?_⟩⟩
  · intro t r hr θ hθ a
    rw [h.cut_values t hr hθ a]
    exact (Chart.combine_re _ _).symm
  · intro t r hr θ hθ a
    rw [h.cut_values t hr hθ a]
    exact (Chart.combine_im _ _).symm

/-- Physical-space regularity and growth still needed from Cauchy theory. -/
def ClassicalGrowth (M : ℝ) (F : Field) : Prop :=
  ∃ (U V : Scalar) (k k' : ℝ), Chart.Classical M F U V ∧
    DerivativeGrowth M k U ∧ DerivativeGrowth M k' V

theorem ClassicalGrowth.estimates (he : ClassicalGrowth M F)
    (hM : 0 < M) (hs : Localized M R₀ f g) (hc : Chart.CauchySolution M f g F)
    (hf : Joint F) (hj : Chart.SourceComponents M timeCutoff F J) :
    ∃ G H, EvolutionEstimates M 2 timeCutoff F G H J := by
  obtain ⟨U,V,k,k',h,hu,hv⟩ := he
  obtain ⟨G,H,_,hH,ha⟩ := h.axial
  exact ⟨G,H,cutoff_switch,cutoff_first,cutoff_second,hf,hH,
    fun t ht => ha t ht.1,hj,h.switched_estimates hM hs hc hu hv⟩

theorem scalar_exterior_reduction (hM : 0 < M) (hs : Localized M R₀ f g)
    (hc : Chart.CauchySolution M f g F) (hf : Joint F) (he : ClassicalGrowth M F)
    (hj : Chart.SourceComponents M timeCutoff F J) {C : ℝ} (hC : 0 ≤ C)
    (hr : RegularResponse M t₀ J (sourceCost M R₀ 128 2 C J)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) := by
  obtain ⟨G,H,h⟩ := he.estimates hM hs hc hf hj
  exact scalar_cauchy_reduction hM hs hc h hC hr

end
end ExtremalKerr

