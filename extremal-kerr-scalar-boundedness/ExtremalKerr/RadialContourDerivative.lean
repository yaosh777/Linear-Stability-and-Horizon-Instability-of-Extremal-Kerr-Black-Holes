import ExtremalKerr.AngularContourDomain

/-! Differentiation in the real radial variable under a fixed complex contour. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem normalizedCircle_radial_deriv {F D : ℝ → ℂ → E} {y : ℝ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Icc (y-1) (y+1) ×ˢ sphere c r))
    (hD : ContinuousOn (fun p : ℝ × ℂ => D p.1 p.2) (Icc (y-1) (y+1) ×ˢ sphere c r))
    (hd : ∀ s ∈ Ioo (y-1) (y+1), ∀ z ∈ sphere c r, HasDerivAt (F · z) (D s z) s) :
    HasDerivAt (fun s => normalizedCircle (F s) c r) (normalizedCircle (D y) c r) y := by
  let U := Ioo (y-1) (y+1)
  let L := Icc (y-1) (y+1)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  let g := fun (s t : ℝ) => deriv (circleMap c r) t • F s (circleMap c r t)
  let d := fun (s t : ℝ) => deriv (circleMap c r) t • D s (circleMap c r t)
  have hy : y ∈ U := ⟨by linarith,by linarith⟩
  have hv : ∀ᶠ s in 𝓝 y, s ∈ U := isOpen_Ioo.mem_nhds hy
  have hC : Continuous (fun t : ℝ => deriv (circleMap c r) t) := by
    simp_rw [deriv_circleMap]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hg (s : ℝ) (hs : s ∈ L) : Continuous (g s) :=
    hC.smul (hF.comp_continuous (continuous_const.prodMk (continuous_circleMap c r))
      (fun t => ⟨hs,circleMap_mem_sphere c hr t⟩))
  have hd' (s : ℝ) (hs : s ∈ L) : Continuous (d s) :=
    hC.smul (hD.comp_continuous (continuous_const.prodMk (continuous_circleMap c r))
      (fun t => ⟨hs,circleMap_mem_sphere c hr t⟩))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_sphere c r)).exists_bound_of_continuousOn hD
  have hBound (s : ℝ) (hs : s ∈ U) (t : ℝ) : ‖d s t‖ ≤ r*B := by
    dsimp [d]
    rw [norm_smul,deriv_circleMap,norm_mul,norm_I,mul_one,norm_circleMap_zero,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hB (s,circleMap c r t) ⟨Ioo_subset_Icc_self hs,circleMap_mem_sphere c hr t⟩) hr
  have hMeas : ∀ᶠ s in 𝓝 y, AEStronglyMeasurable (g s) μ :=
    hv.mono fun s hs => (hg s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
  have hInt : Integrable (g y) μ := (hg y (Ioo_subset_Icc_self hy)).integrableOn_Ioc
  have hDer := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hv hMeas hInt
    ((hd' y (Ioo_subset_Icc_self hy)).aestronglyMeasurable)
    (Eventually.of_forall (fun t s hs => hBound s hs t))
    (integrable_const (r*B))
    (Eventually.of_forall fun t s hs =>
      (hd s hs _ (circleMap_mem_sphere c hr t)).const_smul (deriv (circleMap c r) t))).2
  have he (s : ℝ) : normalizedCircle (F s) c r = (2*π*Complex.I : ℂ)⁻¹ • ∫ t, g s t ∂μ := by
    unfold normalizedCircle circleIntegral
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have he' : normalizedCircle (D y) c r = (2*π*I : ℂ)⁻¹ • ∫ t, d y t ∂μ := by
    unfold normalizedCircle circleIntegral
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [he,he']
  exact hDer.const_smul _

end
end ExtremalKerr.AngularSpectral
