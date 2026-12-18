import ExtremalKerr.AngularPointwise
import ExtremalKerr.KerrCumulativeFrequency
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Continuous polar reconstruction of the actual high imaginary-frequency responses. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set Metric AngularSpectral Radial.Entire Chart
open scoped Topology
attribute [local instance] positivePeriod

/-- A continuous polar profile is determined by its weighted angular class. -/
theorem continuousPolarToLp_injective :
    Function.Injective continuousPolarToLp := by
  intro f g he
  let p := projIcc (0:ℝ) Real.pi Real.pi_pos.le
  have hp : Continuous p := continuous_projIcc
  have hg := continuousPolarToLp_ae g
  rw [← he] at hg
  have h : (f ∘ p) =ᵐ[polarArea] (g ∘ p) := (continuousPolarToLp_ae f).symm.trans hg
  have hv : (f ∘ p) =ᵐ[Radial.polarMeasure] (g ∘ p) := by
    unfold polarArea at h
    have hw := Real.continuous_sin.measurable.ennreal_ofReal
    have h' := (ae_withDensity_iff hw).1 h
    filter_upwards [h',ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ hI
    exact hθ (ne_of_gt (ENNReal.ofReal_pos.mpr (Radial.sin_range hI).1))
  unfold Radial.polarMeasure at hv
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hv
  have hEq := Measure.eqOn_Icc_of_ae_eq volume Real.pi_pos.ne hv
    (f.continuous.comp hp).continuousOn (g.continuous.comp hp).continuousOn
  ext θ
  simpa only [Function.comp_apply,p,projIcc_of_mem _ θ.property,Subtype.coe_eta] using hEq θ.property

theorem continuousPolarToLp_mode (m : ℤ) (n : ℕ) :
    continuousPolarToLp (polarModeContinuous m n) = sphericalPolarBasis m n := by
  apply Lp.ext
  filter_upwards [continuousPolarToLp_ae (polarModeContinuous m n),sphericalPolarBasis_ae m n,
    polarArea_ae_polarInterval] with θ hu hv ht
  rw [hu,hv]
  change sphericalPolarMode m n ↑(projIcc 0 Real.pi Real.pi_pos.le θ) = sphericalPolarMode m n θ
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]

private theorem polarGraphObservation_recovers (m : ℤ) (f : C(PolarInterval,ℂ))
    (hu : SphericalDomain m (polarCoefficients m f)) :
    polarGraphObservation m (polarCoefficients m f+sphericalOperator m (polarCoefficients m f) hu) = f := by
  apply continuousPolarToLp_injective
  have h := polarGraphObservation_hasSum m (polarCoefficients m f) hu
  have hh := continuousPolarToLp.hasSum h
  simp only [map_smul,continuousPolarToLp_mode] at hh
  exact hh.unique ((sphericalPolarBasis m).hasSum_repr (continuousPolarToLp f))

set_option maxHeartbeats 400000 in
/-- For each azimuthal mode and exterior radial point, the finite cumulative
responses at high imaginary frequency converge uniformly on the full closed
polar interval to the corresponding conjugated Cauchy transform. -/
theorem CauchyEstimates.highLine_frequencyResponse_polar_tendsto
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (y : ℝ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicFrequencySource M b (h.components.continuous 0) m ζ
      Tendsto (fun n => ∑' j, kerrCumulativeResponse hM m n ζ L y j • polarModeContinuous m j) atTop
        (𝓝 (kerrRadialFactor M (m:ℝ) ζ y • laplacePolar h.cont χ ζ m (M+Real.exp y))) := by
  filter_upwards [h.highLine_cumulativeResponse_graph_tendsto hM] with s hs
  intro m y
  let ζ : ℂ := (s:ℂ)*I
  let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
  let R := fun n => kerrCumulativeResponse hM m n ζ L y
  let f := kerrRadialFactor M (m:ℝ) ζ y • laplacePolar h.cont χ ζ m (M+Real.exp y)
  let u := kerrLaplaceState M h.cont χ ζ m y
  have hGraph :
      ∃ (hu : SphericalDomain m u) (a : ℕ → AngularCoefficients),
        (∀ᶠ n in atTop, ∃ hn : SphericalDomain m (R n), sphericalOperator m (R n) hn = a n) ∧
        Tendsto (fun n => (R n,a n)) atTop (𝓝 (u,sphericalOperator m u hu)) := hs m y
  obtain ⟨hu,a,ha,ht⟩ := hGraph
  have huEq : polarCoefficients m f = u := by
    rw [show f = kerrRadialFactor M (m:ℝ) ζ y • laplacePolar h.cont χ ζ m (M+Real.exp y) from rfl,map_smul]
    rfl
  let O := fun p : AngularCoefficients × AngularCoefficients => polarGraphObservation m (p.1+p.2)
  have hO : Continuous O :=
    (polarGraphObservation m).continuous.comp (continuous_fst.add continuous_snd)
  have ht₀ := (hO.continuousAt (x := (u,sphericalOperator m u hu))).tendsto.comp ht
  change Tendsto (fun n => polarGraphObservation m (R n+a n)) atTop
    (𝓝 (polarGraphObservation m (u+sphericalOperator m u hu))) at ht₀
  have hEq : polarGraphObservation m (u+sphericalOperator m u hu) = f := by
    have hf : SphericalDomain m (polarCoefficients m f) := huEq.symm ▸ hu
    have he : (⟨polarCoefficients m f,hf⟩ : {v // SphericalDomain m v}) = ⟨u,hu⟩ :=
      Subtype.ext huEq
    exact (congrArg (fun z : {v // SphericalDomain m v} =>
      polarGraphObservation m (z.val+sphericalOperator m z.val z.property)) he).symm.trans
      (polarGraphObservation_recovers m f hf)
  rw [hEq] at ht₀
  change Tendsto (fun n => ∑' j, kerrCumulativeResponse hM m n ζ
    (logarithmicFrequencySource M b (h.components.continuous 0) m ζ) y j • polarModeContinuous m j)
    atTop (𝓝 f)
  rw [show logarithmicFrequencySource M b (h.components.continuous 0) m ζ = L from
    logarithmicFrequencySource_imaginaryAxis _ _ _ _ _]
  apply ht₀.congr'
  filter_upwards [ha] with n hn
  obtain ⟨hDom,he⟩ := hn
  change polarGraphObservation m (R n+a n) = ∑' j, R n j • polarModeContinuous m j
  rw [← he]
  exact (polarGraphObservation_hasSum m (R n) hDom).tsum_eq.symm

end
end ExtremalKerr
