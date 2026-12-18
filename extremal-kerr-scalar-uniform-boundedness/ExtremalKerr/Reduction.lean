import ExtremalKerr.DirectEquation

/-!
# Reduction of the scalar bound to Cauchy and stationary estimates

The spectral hypothesis below is a statement about a fixed source J
and spatial solutions. It makes no reference to an inverse integral,
a time-dependent field, or the desired bound. Existence of a member of
the spatial comparison class for high damping is proved from Cauchy data
estimates before that hypothesis is applied.
-/

namespace ExtremalKerr
noncomputable section
open Real Set Filter MeasureTheory
attribute [local instance] positivePeriod

def staticCoefficient (M t₀ a : ℝ) (Z : ℝ → ℝ → RingField) (m : ℤ) (r θ : ℝ) :=
  ((2*π : ℝ):ℂ)⁻¹ * (timeFactor M t₀ r a * ((M : ℂ)⁻¹ * coeff (Z r θ) m))

/-- The substantive frequency estimate and high-parameter spatial
comparison that remain to be derived from the Green operator. -/
def StationaryEstimate (M t₀ : ℝ) (J : Fin 7 → Field) (A : ℤ → ℝ) : Prop :=
  ∀ m r, M < r → ∀ θ ∈ Icc 0 π, ∃ W : ℂ → ℂ,
    UpperResponse m (A m) W ∧
      ∀ᶠ a : ℝ in atTop, ∀ u Z, Chart.StationaryState M (a/M) J u Z →
        W (line a 0) = staticCoefficient M t₀ a Z m r θ

structure CauchyEstimates (M R₀ v γ b : ℝ) (χ : ℝ → ℂ) (F G H : Field)
    (J : Fin 7 → Field) (E : ℝ → ℝ) : Prop where
  equation : Chart.Homogeneous M F
  switch : Switch χ b
  first : Differentiable ℝ χ
  second : Differentiable ℝ (deriv χ)
  cont : Joint F
  axial_cont : Joint H
  axial : ∀ t ∈ Icc 0 b, ∀ r, M ≤ r → ∀ θ ∈ Icc 0 π,
    AzDerivative (F t r θ) (G t r θ) ∧ AzDerivative (G t r θ) (H t r θ)
  components : Chart.SourceComponents M χ F J
  energy : EnergyInequality E γ
  slices : SliceEstimate M R₀ v F E
  spatial : SpatialEstimates M χ F

variable {M R₀ v γ b t₀ : ℝ} {χ : ℝ → ℂ} {F G H : Field}
  {J : Fin 7 → Field} {E : ℝ → ℝ}

def outerRadius (M R₀ v b : ℝ) := max M (R₀+v*b)

theorem CauchyEstimates.early (h : CauchyEstimates M R₀ v γ b χ F G H J E) :
    EarlyRegular M b (outerRadius M R₀ v b) F G H := by
  refine ⟨h.cont,h.axial_cont,fun t ht r hr θ hθ => (h.axial t ht r hr.1 θ hθ).1,
    fun t ht r hr θ hθ => (h.axial t ht r hr.1 θ hθ).2,?_⟩
  intro t ht r hr θ hθ
  have h1 := lt_of_le_of_lt (le_max_left M (R₀+v*b)) hr
  have h2 := lt_of_le_of_lt (le_max_right M (R₀+v*b)) hr
  have h3 := mul_le_mul_of_nonneg_left ht.2 h.slices.speed
  exact h.slices.front t ht.1 r h1 (by linarith) θ hθ

theorem CauchyEstimates.test (h : CauchyEstimates M R₀ v γ b χ F G H J E)
    (hM : 0 < M) {cost : ℤ → ℝ} (hs : StationaryEstimate M t₀ J cost) :
    StationaryTest M t₀ χ F cost := by
  intro m r hr θ hθ
  obtain ⟨W,hw,hcompare⟩ := hs m r hr θ hθ
  refine ⟨W,hw,?_⟩
  have ha : Tendsto (fun a : ℝ => a/M) atTop atTop := tendsto_id.atTop_div_const hM
  have states := h.spatial.states h.cont h.switch h.first h.second h.equation h.components h.energy h.slices
  filter_upwards [hcompare,ha.eventually states,
      ha.eventually (eventually_ge_atTop (γ+v+1))] with a hu hstate hbound
  have hγ : γ < a/M := by change γ+v+1 ≤ a/M at hbound; linarith [h.slices.speed]
  have hi := switchedRing_int h.cont h.switch (h.energy.growth h.slices.control) hγ hr hθ
  rw [hu _ _ hstate, staticCoefficient, directRing_coeff hi]
  rfl

def sourceCost (M R₀ v b C : ℝ) (J : Fin 7 → Field) (m : ℤ) :=
  C * axialSize (cylinderMeasure M b (outerRadius M R₀ v b)) (weightedComponents J) m

theorem CauchyEstimates.bound_of_test (h : CauchyEstimates M R₀ v γ b χ F G H J E)
    (hM : 0 < M)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : StationaryTest M t₀ χ F (sourceCost M R₀ v b C J)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) := by
  have hg := h.energy.growth h.slices.control
  have hi := (hs.imaginary hM).continuation hM h.switch h.cont hg
  have hj := component_energy M b (outerRadius M R₀ v b) h.components.continuous
  obtain ⟨K,_,hb,he⟩ := bounded_of_continuation hM h.switch h.early hg hj hC hi
  exact ⟨_,hb,he⟩

/-- No assumption of a finite angular expansion or a vanishing horizon
trace. The statement is conditional on the indicated PDE estimates. -/
theorem scalar_reduction (hM : 0 < M) (h : CauchyEstimates M R₀ v γ b χ F G H J E)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : StationaryEstimate M t₀ J (sourceCost M R₀ v b C J)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) :=
  h.bound_of_test hM hC (h.test hM hs)

end
end ExtremalKerr

