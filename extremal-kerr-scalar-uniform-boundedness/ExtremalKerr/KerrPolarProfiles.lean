import ExtremalKerr.KerrLaplaceWeighted
import ExtremalKerr.KerrModeDifferentiation

/-! Radial differentiation of continuous polar profiles and their angular coefficients. -/

namespace ExtremalKerr
noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology
attribute [local instance] positivePeriod

/-- The azimuthal coefficient depends continuously on the remaining variables
when the unprojected profile is jointly continuous. -/
theorem chartMode_continuous_parameter {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] (m : ℤ)
    {f : X → ℝ → ℂ} (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) :
    Continuous (fun x => chartMode m (f x)) := by
  let W := fun a : ℝ => fourier (-m) (a : Azimuth)
  have hW : Continuous W := (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  have hJ : Continuous (fun p : X × ℝ => W p.2 • f p.1 p.2) :=
    (hW.comp continuous_snd).smul hf
  have hi : Continuous (fun x => ∫ a in Icc (0:ℝ) (2*Real.pi), W a • f x a) :=
    continuous_parametric_integral_of_continuous hJ isCompact_Icc
  have he (x : X) : chartMode m (f x) =
      (1/(2*Real.pi):ℝ) • (∫ a in Icc (0:ℝ) (2*Real.pi), W a • f x a) := by
    rw [chartMode,fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le Real.two_pi_pos.le,
      sub_zero,setIntegral_congr_set Ioc_ae_eq_Icc]
  simp_rw [he]
  exact (continuous_const : Continuous (fun _ : X => (1/(2*Real.pi):ℝ))).smul hi

/-- A jointly continuous profile, viewed as a continuous curve in the
supremum norm on the closed polar interval. -/
def polarCurve {f : ℝ → ℝ → ℂ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    C(ℝ, C(PolarInterval,ℂ)) :=
  ContinuousMap.curry ⟨fun p : ℝ × PolarInterval => f p.1 p.2,
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

@[simp] theorem polarCurve_apply {f : ℝ → ℝ → ℂ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (x : ℝ) (θ : PolarInterval) :
    polarCurve hf x θ = f x θ := rfl

private theorem polarProfile_ext {f g : C(PolarInterval,ℂ)}
    (h : ∀ θ : PolarInterval, (θ:ℝ) ∈ Ioo 0 Real.pi → f θ = g θ) : f = g := by
  let p := projIcc (0:ℝ) Real.pi Real.pi_pos.le
  have hp : Continuous p := continuous_projIcc
  have hEq : EqOn (f ∘ p) (g ∘ p) (Ioo 0 Real.pi) := by
    intro θ hθ
    have hI := Ioo_subset_Icc_self hθ
    change f (p θ) = g (p θ)
    rw [show p θ = ⟨θ,hI⟩ from projIcc_of_mem _ hI]
    exact h _ hθ
  have hClose := hEq.closure (f.continuous.comp hp) (g.continuous.comp hp)
  ext θ
  have hθ : (θ:ℝ) ∈ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact θ.property
  have h' := hClose hθ
  change f (p θ) = g (p θ) at h'
  simpa only [p,projIcc_of_mem _ θ.property,Subtype.coe_eta] using h'

/-- Jointly continuous polar traces of the first radial derivative give a
strong derivative, even when the pointwise equation is given on the open
polar interval. -/
theorem polarCurve_hasDerivAt {f df : ℝ → ℝ → ℂ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hd : Continuous (fun p : ℝ × ℝ => df p.1 p.2))
    {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x)
    (h : ∀ y ∈ U, ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt (f · θ) (df y θ) y) :
    HasDerivAt (polarCurve hf) (polarCurve hd x) x := by
  let D := polarCurve hd
  let G := fun y => (∫ t in x..y, D t) + polarCurve hf x
  have hG : HasDerivAt G (D x) x :=
    (intervalIntegral.integral_hasDerivAt_right (D.continuous.intervalIntegrable x x)
      D.continuous.stronglyMeasurable.stronglyMeasurableAtFilter D.continuous.continuousAt).add_const _
  apply hG.congr_of_eventuallyEq
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply polarProfile_ext
  intro θ hθ
  have hConv : Convex ℝ (Metric.ball x δ) := convex_ball x δ
  have hab : uIcc x y ⊆ Metric.ball x δ :=
    hConv.ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hy
  have hD : Continuous (fun t => df t θ) :=
    hd.comp (continuous_id.prodMk continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => h t (hδU (hab ht)) θ hθ) (hD.intervalIntegrable x y)
  change (∫ t in x..y, df t θ) = f y θ - f x θ at hFTC
  change polarCurve hf y θ = ((∫ t in x..y, D t) + polarCurve hf x) θ
  rw [ContinuousMap.add_apply,polarCurve_apply,polarCurve_apply]
  let L : C(PolarInterval,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ θ
  have hInt : IntervalIntegrable D volume x y := D.continuous.intervalIntegrable x y
  have hL := L.intervalIntegral_comp_comm hInt
  change (∫ t in x..y, df t θ) = (∫ t in x..y, D t) θ at hL
  rw [← hL,hFTC,sub_add_cancel]

end
end ExtremalKerr

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set MeasureTheory
open scoped Topology

def polarCoefficients (m : ℤ) : C(PolarInterval,ℂ) →L[ℂ] AngularCoefficients :=
  (polarFourier m).toContinuousLinearEquiv.toContinuousLinearMap.comp continuousPolarToLp

theorem polarCoefficients_ae (m : ℤ) (f : C(PolarInterval,ℂ)) :
    ∀ᵐ θ ∂polarArea, ∃ hθ : θ ∈ Icc (0:ℝ) Real.pi,
      (polarFourier m).symm (polarCoefficients m f) θ = f ⟨θ,hθ⟩ := by
  change ∀ᵐ θ ∂polarArea, ∃ hθ : θ ∈ Icc (0:ℝ) Real.pi,
    (polarFourier m).symm (polarFourier m (continuousPolarToLp f)) θ = f ⟨θ,hθ⟩
  rw [LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [continuousPolarToLp_ae f,polarArea_ae_polarInterval] with θ h hθ
  have ht := Ioo_subset_Icc_self hθ
  refine ⟨ht,?_⟩
  rw [h]
  exact congrArg f (projIcc_of_mem Real.pi_pos.le ht)

theorem polarCoefficients_polarCurve_ae (m : ℤ) {f : ℝ → ℝ → ℂ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (x : ℝ) :
    (polarFourier m).symm (polarCoefficients m (polarCurve hf x)) =ᵐ[polarArea] f x := by
  filter_upwards [polarCoefficients_ae m (polarCurve hf x)] with θ hθ
  obtain ⟨ht,he⟩ := hθ
  exact he

/-- Projecting a strong polar derivative onto the complete angular Hilbert
basis preserves the radial derivative. -/
theorem polarCoefficients_hasDerivAt (m : ℤ) {f df : ℝ → ℝ → ℂ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hd : Continuous (fun p : ℝ × ℝ => df p.1 p.2))
    {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x)
    (h : ∀ y ∈ U, ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt (f · θ) (df y θ) y) :
    HasDerivAt (fun y => polarCoefficients m (polarCurve hf y))
      (polarCoefficients m (polarCurve hd x)) x :=
  ((polarCoefficients m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
    (polarCurve_hasDerivAt hf hd hU h)

end
end ExtremalKerr.AngularSpectral
