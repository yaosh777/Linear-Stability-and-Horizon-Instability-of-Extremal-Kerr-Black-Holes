import ExtremalKerr.KerrPolarProfiles
import ExtremalKerr.SourceMoment

/-! A continuous polar representative of the stationary source, including the axes. -/

namespace ExtremalKerr.Chart
noncomputable section
open Complex Filter Set MeasureTheory AngularSpectral Radial.Entire
open scoped Topology
attribute [local instance] positivePeriod

/-- The source moment over the closed switching interval. -/
def compactRhs (b s : ℝ) (J : Fin 7 → Field) (r θ a : ℝ) : ℂ :=
  ∫ t in Icc 0 b, damp s (atSpace (lift (J 0)) r θ a) t

theorem compactRhs_continuous {J : Fin 7 → Field} (hJ : Joint (J 0)) (b s : ℝ) :
    Continuous (fun x : ℝ × ℝ × ℝ => compactRhs b s J x.1 x.2.1 x.2.2) := by
  let j := fun (x : ℝ × ℝ × ℝ) (t : ℝ) => damp s (atSpace (lift (J 0)) x.1 x.2.1 x.2.2) t
  change Continuous (fun x => ∫ t in Icc 0 b, j x t)
  have hF : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ => J 0 x.2 x.1.1 x.1.2.1) :=
    hJ.comp (by fun_prop : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ => (x.2,x.1.1,x.1.2.1)))
  have ha : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1.2.2 : Azimuth)) :=
    (AddCircle.continuous_mk' _).comp (by fun_prop)
  have hj : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ => j x.1 x.2) := by
    change Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ => (Real.exp (-s*x.2):ℂ) * (J 0 x.2 x.1.1 x.1.2.1) (x.1.2.2 : Azimuth))
    exact (by fun_prop : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ => (Real.exp (-s*x.2):ℂ))).mul
      ((continuous_eval.comp (hF.prodMk ha)))
  exact continuous_parametric_integral_of_continuous hj isCompact_Icc

/-- Inside the regular chart the compact-interval representative is the actual
source moment used in the stationary equation. -/
theorem SourceComponents.rhs_eq_compact {M b : ℝ} {χ : ℝ → ℂ} {F : Field} {J : Fin 7 → Field}
    (h : SourceComponents M χ F J) (hc : Switch χ b) (s : ℝ) {r θ : ℝ}
    (hr : M < r) (hθ : θ ∈ Ioo 0 Real.pi) (a : ℝ) :
    rhs s J r θ a = compactRhs b s J r θ a := by
  let j := damp s (atSpace (lift (J 0)) r θ a)
  have he : (Ioi 0).indicator j =ᵐ[volume] (Icc 0 b).indicator j := by
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    rcases lt_or_gt_of_ne ht with hneg|hpos
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from not_lt_of_ge hneg.le),
        indicator_of_notMem (show t ∉ Icc (0:ℝ) b from fun hh => hneg.not_ge hh.1)]
    · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from hpos)]
      by_cases hb : t ≤ b
      · rw [indicator_of_mem (show t ∈ Icc (0:ℝ) b from ⟨hpos.le,hb⟩)]
      · rw [indicator_of_notMem (show t ∉ Icc (0:ℝ) b from fun hh => hb hh.2)]
        have hv : χ =ᶠ[𝓝 t] fun _ => (1:ℂ) := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge hb)] with d hd
          exact hc.after d hd.le
        have hz : lift (J 0) t r θ a = 0 := by
          rw [h.values 0 t r θ a hpos hr hθ]
          exact source_cut_constant hv
        simp only [j,damp,atSpace,hz,mul_zero]
  unfold rhs compactRhs
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Icc]
  exact integral_congr_ae he

def stationaryModeSource (b s : ℝ) (J : Fin 7 → Field) (m : ℤ) (r θ : ℝ) : ℂ :=
  chartMode m (compactRhs b s J r θ)

theorem stationaryModeSource_continuous {J : Fin 7 → Field} (hJ : Joint (J 0))
    (b s : ℝ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ => stationaryModeSource b s J m p.1 p.2) :=
  chartMode_continuous_parameter m ((compactRhs_continuous hJ b s).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))

def logarithmicModeSource (M b s : ℝ) (J : Fin 7 → Field) (m : ℤ) (y θ : ℝ) : ℂ :=
  kerrRadialFactor M (m:ℝ) ((s:ℂ)*I) y * stationaryModeSource b s J m (M+Real.exp y) θ

theorem logarithmicModeSource_continuous (M b s : ℝ) {J : Fin 7 → Field}
    (hJ : Joint (J 0)) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ => logarithmicModeSource M b s J m p.1 p.2) := by
  have hT : Continuous (kerrRadialFactor M (m:ℝ) ((s:ℂ)*I)) :=
    continuous_iff_continuousAt.mpr fun y => (kerrRadialFactor_deriv M _ _ y).continuousAt
  have hMap : Continuous (fun p : ℝ × ℝ => (M+Real.exp p.1,p.2)) := by fun_prop
  have hF := (stationaryModeSource_continuous hJ b s m).comp hMap
  exact (hT.comp continuous_fst).mul hF

def logarithmicSourceCoefficients (M b s : ℝ) {J : Fin 7 → Field}
    (hJ : Joint (J 0)) (m : ℤ) (y : ℝ) : AngularCoefficients :=
  polarCoefficients m (polarCurve (logarithmicModeSource_continuous M b s hJ m) y)

theorem logarithmicSourceCoefficients_continuous (M b s : ℝ) {J : Fin 7 → Field}
    (hJ : Joint (J 0)) (m : ℤ) :
    Continuous (logarithmicSourceCoefficients M b s hJ m) :=
  (polarCoefficients m).continuous.comp (polarCurve (logarithmicModeSource_continuous M b s hJ m)).continuous

end
end ExtremalKerr.Chart
