import ExtremalKerr.AngularTail
import ExtremalKerr.RegularReduction

/-!
# The regularity of the direct transform from time-domain estimates

The extra estimates here concern continuous spatial derivatives of the
switched field, including the regularized azimuthal derivative. They
only ask for growth at an unspecified exponential rate. The support
estimate for the derivatives follows from the support of the field.
-/

namespace ExtremalKerr
noncomputable section
open Real Set Filter MeasureTheory
open Chart.Energy
attribute [local instance] positivePeriod

variable {M R₀ v γ b t₀ : ℝ} {χ : ℝ → ℂ} {F G H : Field}
  {J : Fin 7 → Field} {E : ℝ → ℝ}

theorem SwitchedJets.components {p : ℂ →L[ℝ] ℝ} (h : SwitchedJets M χ F p)
    (hc : CauchyEstimates M R₀ v γ b χ F G H J E) :
    ∀ᶠ s : ℝ in atTop, ∃ V, Chart.Component M
      (Chart.transformed s (Chart.cut χ (Chart.lift F))) p V := by
  obtain ⟨k,U,hu,hval⟩ := h
  have hf : Front M R₀ v (fun t => (U t).u) := by
    intro t ht r hr hx θ hθ a
    rw [hval t r hr θ (Ioo_subset_Icc_self hθ) a,Chart.cut,Chart.lift,
      hc.slices.front t ht r hr hx θ (Ioo_subset_Icc_self hθ)]
    simp
  have hp : PeriodicValues M (fun t => (U t).u) := by
    intro t r hr θ hθ a
    simp only [hval t r hr θ (Ioo_subset_Icc_self hθ),Chart.cut,Chart.lift,
      AddCircle.coe_add_period]
  filter_upwards [eventually_gt_atTop k, eventually_gt_atTop γ, eventually_ge_atTop (k+v+1)]
    with s hs hγ hd
  refine ⟨hu.transform hs, hu.regular hf hp hs hd, ?_⟩
  intro r hr θ ht a
  have hi := switchedRing_int hc.cont hc.switch (hc.energy.growth hc.slices.control) hγ hr ht
  have hi' : Integrable (damp s (Chart.atSpace (Chart.cut χ (Chart.lift F)) r θ a)) :=
    (ContinuousMap.evalCLM ℝ (a : Azimuth)).integrable_comp hi
  change (∫ t, exp (-s*t)*(U t).u (r,θ,a)) = p (∫ t,
    damp s (Chart.atSpace (Chart.cut χ (Chart.lift F)) r θ a) t)
  rw [← p.integral_comp_comm hi']
  apply integral_congr_ae
  filter_upwards with t
  rw [hval t r hr θ ht a, damp, ← Complex.real_smul, map_smul, smul_eq_mul]
  rfl

theorem SpatialEstimates.regular_transform (he : SpatialEstimates M χ F)
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) : RegularTransform M χ F :=
  (he.1.components h).and (he.2.components h)

/-- Uniform boundedness in the exterior, conditional on time-domain
Cauchy estimates and a frequency estimate with one spatial witness. -/
theorem scalar_jet_reduction (hM : 0 < M) (h : CauchyEstimates M R₀ v γ b χ F G H J E)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : RegularResponse M t₀ J (sourceCost M R₀ v b C J)) :
    ∃ B : ℝ, AbsoluteBound M F B ∧
      ∀ δ : ℝ, 0 < δ → BddAbove (exteriorValues M δ F) ∧
        sSup (exteriorValues M δ F) ≤ B/(M+δ) :=
  scalar_regular_reduction hM h (h.spatial.regular_transform h) hC hs

end
end ExtremalKerr

