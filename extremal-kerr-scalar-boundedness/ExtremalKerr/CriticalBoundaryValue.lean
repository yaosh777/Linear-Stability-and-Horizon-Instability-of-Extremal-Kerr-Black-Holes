import ExtremalKerr.CriticalHalfDisk

/-! Local L¹ convergence as the inverse contour reaches a critical frequency. -/

namespace ExtremalKerr.Projection
noncomputable section
open Complex Set Filter MeasureTheory Topology
open scoped Topology

variable {R B : ℝ} {f : ℂ → ℂ}

private theorem criticalLog_sq_le_kernel {w : ℝ} {z : ℂ} (hR : R ≤ 1)
    (hw : 0 < |w|) (hwd : |w| ≤ ‖z‖) (hzR : ‖z‖ ≤ R) :
    (criticalLog R ‖z‖)^2 ≤ 256*kernel w := by
  have hL := criticalLog_one (hw.trans_le hwd) hzR
  have hu : |w| ≤ 1 := hwd.trans (hzR.trans hR)
  have hMax : 0 ≤ logPlusInv |w| := le_max_left _ _
  have hTop : criticalLog R ‖z‖ ≤ 1 + logPlusInv |w| + logPlusInv |w| := by
    have hLog := Real.log_le_log hw hwd
    have hLogR := Real.log_nonpos ((norm_nonneg z).trans hzR) hR
    have hPos : -Real.log |w| ≤ logPlusInv |w| := le_max_right _ _
    unfold criticalLog
    linarith
  calc
    _ ≤ (1 + logPlusInv |w| + logPlusInv |w|)^2 :=
      pow_le_pow_left₀ (zero_le_one.trans hL) hTop 2
    _ ≤ 256*|w|^(-1/4:ℝ) := logPlusInv_small hw hu
    _ ≤ 256*kernel w := by
      rw [kernel_near hw hu]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hw hu (by norm_num)) (by norm_num)

private theorem line_mem_punctured_cap {ω η : ℝ} (hω : ω ∈ Icc (-(R/2)) (R/2) \ {0})
    (hη : η ∈ Icc 0 (R/2)) : ExtremalKerr.line η ω ∈ cap R \ {0} := by
  let w := ExtremalKerr.line η ω
  have hRe : w.re = ω := by simp [w,ExtremalKerr.line,add_re,mul_re]
  have hIm : w.im = η := by simp [w,ExtremalKerr.line,add_im,mul_im]
  have hNorm : ‖w‖ ≤ R := by
    apply (norm_le_abs_re_add_abs_im w).trans
    rw [hRe,hIm,abs_of_nonneg hη.1]
    linarith [(abs_le.mpr hω.1 : |ω| ≤ R/2),hη.2]
  refine ⟨⟨hIm.symm ▸ hη.1,hNorm⟩,?_⟩
  intro he
  have hh : ω = 0 := by rw [← hRe, show w = 0 from he,zero_re]
  exact hω.2 hh

/-- A squared logarithmic bound on the punctured cap gives a common
integrable majorant for the horizontal traces. The value at the center
has no effect on the real-frequency integral. -/
theorem criticalBoundaryValue_L1
    (hR : 0 < R) (hR₁ : R ≤ 1) (hB : 0 ≤ B)
    (hcont : ContinuousOn f (cap R \ {0}))
    (hlog : ∀ z ∈ cap R \ {0}, ‖f z‖ ≤ B*(criticalLog R ‖z‖)^2) :
    let K := Icc (-(R/2)) (R/2)
    (∀ η ∈ Icc 0 (R/2), IntegrableOn (fun ω => f (ExtremalKerr.line η ω)) K) ∧
    Tendsto (fun η : ℝ => ∫ ω in K,
      ‖f (ExtremalKerr.line η ω)-f (ω:ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
  let K := Icc (-(R/2)) (R/2)
  let J := K \ ({0} : Set ℝ)
  let μ : Measure ℝ := volume.restrict J
  have hJ : MeasurableSet J := measurableSet_Icc.diff (measurableSet_singleton _)
  have hAE : ∀ᵐ ω ∂μ, ω ∈ J := ae_restrict_mem hJ
  have hμ : μ = volume.restrict K := by
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ ω : ℝ ∂volume, ω ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with ω hω
    simp [J,hω]
  let U := fun η ω => f (ExtremalKerr.line η ω)
  have hm (η : ℝ) (hη : η ∈ Icc 0 (R/2)) : AEStronglyMeasurable (U η) μ := by
    have hc : Continuous (ExtremalKerr.line η) := by unfold ExtremalKerr.line; fun_prop
    exact (hcont.comp hc.continuousOn (fun ω hω => line_mem_punctured_cap hω hη)).aestronglyMeasurable hJ
  have hUB (η : ℝ) (hη : η ∈ Icc 0 (R/2)) (ω : ℝ) (hω : ω ∈ J) :
      ‖U η ω‖ ≤ (256*B)*kernel ω := by
    have hz := line_mem_punctured_cap hω hη
    have hwd : |ω| ≤ ‖ExtremalKerr.line η ω‖ := by
      simpa [ExtremalKerr.line,add_re,mul_re] using abs_re_le_norm (ExtremalKerr.line η ω)
    refine (hlog _ hz).trans ?_
    exact (mul_le_mul_of_nonneg_left (criticalLog_sq_le_kernel hR₁ (abs_pos.mpr hω.2) hwd hz.1.2) hB).trans_eq
      (by ring)
  have hρ : Integrable (fun ω => (256*B)*kernel ω) μ :=
    (kernel_integrable.const_mul _).restrict
  have hzero : (0:ℝ) ∈ Icc 0 (R/2) := ⟨le_rfl,(half_pos hR).le⟩
  have hNear : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Icc 0 (R/2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hR))] with η hη₀ hηR
    exact ⟨hη₀.le,hηR.le⟩
  have hLimit (ω : ℝ) (hω : ω ∈ J) : Tendsto (fun η => U η ω) (𝓝[>] 0) (𝓝 (U 0 ω)) := by
    have he : Continuous (fun η : ℝ => ExtremalKerr.line η ω) := by unfold ExtremalKerr.line; fun_prop
    have hz := line_mem_punctured_cap hω hzero
    exact (hcont _ hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨he.continuousAt.continuousWithinAt.tendsto,
        hNear.mono fun η hη => line_mem_punctured_cap hω hη⟩)
  have hLim : Tendsto (fun η : ℝ => ∫ ω, ‖U η ω-U 0 ω‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    suffices Tendsto (fun η : ℝ => ∫ ω, ‖U η ω-U 0 ω‖ ∂μ) (𝓝[>] 0)
        (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) by simpa only [integral_zero] using this
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (fun ω => 2*((256*B)*kernel ω)) ?_ ?_ (hρ.const_mul 2) ?_
    · exact hNear.mono fun η hη => ((hm η hη).sub (hm 0 hzero)).norm
    · refine hNear.mono fun η hη => hAE.mono fun ω hω => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _),two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hUB η hη ω hω) (hUB 0 hzero ω hω))
    · refine hAE.mono fun ω hω => ?_
      simpa only [sub_self,norm_zero] using ((hLimit ω hω).sub
        (tendsto_const_nhds (x := U 0 ω))).norm
  constructor
  · intro η hη
    rw [IntegrableOn,← hμ]
    exact hρ.mono' (hm η hη) (hAE.mono (hUB η hη))
  · rw [hμ] at hLim
    simpa [U,ExtremalKerr.line] using hLim

/-- The polynomial estimate for a separated complex response suffices for
local L¹ convergence once its real trace has the logarithmic bound. -/
theorem criticalHalfDisk_L1 {A C : ℝ} {N : ℕ}
    (hR : 0 < R) (hR₁ : R ≤ 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hhol : DifferentiableOn ℂ f (disk R)) (hcont : ContinuousOn f (cap R \ {0}))
    (hpoly : ∀ z ∈ cap R \ {0}, ‖f z‖ ≤ A/‖z‖^N)
    (hreal : ∀ z ∈ cap R \ {0}, z.im = 0 → ‖f z‖ ≤ C*(criticalLog R ‖z‖)^2) :
    let K := Icc (-(R/2)) (R/2)
    (∀ η ∈ Icc 0 (R/2), IntegrableOn (fun ω => f (ExtremalKerr.line η ω)) K) ∧
    Tendsto (fun η : ℝ => ∫ ω in K,
      ‖f (ExtremalKerr.line η ω)-f (ω:ℂ)‖) (𝓝[>] 0) (𝓝 0) :=
  criticalBoundaryValue_L1 hR hR₁ (mul_nonneg (hC.trans (le_max_left _ _)) (sq_nonneg _))
    hcont (criticalHalfDisk_log_bound hA hC hhol hcont hpoly hreal)

end
end ExtremalKerr.Projection
