import ExtremalKerr.AzimuthalProjection
import ExtremalKerr.SourceAlgebra
import ExtremalKerr.SmoothPartial

/-! The scalar equation and geometric normal commute with axial projection. -/

namespace ExtremalKerr.Chart
noncomputable section
open Real Filter Set Energy Energy.Frame
open scoped ContDiff Topology

/-- Axial projection of a chart function, in the angle-shift representation. -/
def project (m : ℤ) (f : Function4) : Function4 :=
  fun t r θ a => chartMode m (fun b => f t r θ (b+a))

private def shiftAngle (b : ℝ) (x : Event) : Event :=
  (x.1,x.2.1,x.2.2.1,b+x.2.2.2)

private theorem shiftAngle_smooth :
    ContDiff ℝ ∞ (fun p : Event × ℝ => shiftAngle p.2 p.1) := by
  unfold shiftAngle
  fun_prop

private theorem shiftAngle_add_smul (b : ℝ) (x w : Event) (s : ℝ) :
    shiftAngle b (x+s•w) = shiftAngle b x+s•w := by
  rcases x with ⟨t,r,θ,a⟩
  rcases w with ⟨v₀,v₁,v₂,v₃⟩
  simp [shiftAngle,Prod.smul_mk,Prod.mk_add_mk,add_assoc]

theorem project_smooth (m : ℤ) {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) :
    ContDiff ℝ ∞ (packed (project m f)) :=
  chartMode_smooth_parameter m (hf.comp shiftAngle_smooth)

private theorem deriv_along {f : Event → ℂ} (hf : ContDiff ℝ ∞ f) (x w : Event) (s : ℝ) :
    HasDerivAt (fun y : ℝ => f (x+y•w)) (fderiv ℝ f (x+s•w) w) s := by
  have h : HasDerivAt (fun y : ℝ => x+y•w) w s := by
    have hm : HasDerivAt (fun y : ℝ => y•w) ((1:ℝ)•w) s :=
      (hasDerivAt_id' s).smul_const w
    have ha : HasDerivAt (fun y : ℝ => x+y•w) (0+(1:ℝ)•w) s :=
      (hasDerivAt_const s x).add hm
    rwa [one_smul,zero_add] at ha
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h)

private theorem fderiv_project (m : ℤ) {f : Function4} (hf : ContDiff ℝ ∞ (packed f))
    (x w : Event) :
    fderiv ℝ (packed (project m f)) x w =
      chartMode m (fun b => fderiv ℝ (packed f) (shiftAngle b x) w) := by
  let g (s b : ℝ) : ℂ := packed f (shiftAngle b (x+s•w))
  let dg (s b : ℝ) : ℂ := fderiv ℝ (packed f) (shiftAngle b (x+s•w)) w
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => shiftAngle p.2 (x+p.1•w)) :=
    shiftAngle_smooth.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  have hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := (hf.comp hs).continuous
  have hdg : Continuous (fun p : ℝ × ℝ => dg p.1 p.2) :=
    (((hf.fderiv_right (by simp)).comp hs).clm_apply contDiff_const).continuous
  have hd (s b : ℝ) : HasDerivAt (g · b) (dg s b) s := by
    unfold g dg
    simp only [shiftAngle_add_smul]
    exact deriv_along hf (shiftAngle b x) w s
  have h := chartMode_spatial_deriv m hg hdg (x := 0) univ_mem (fun y _ b _ => hd y b)
  have hproj := deriv_along (project_smooth m hf) x w 0
  change HasDerivAt (fun s => chartMode m (g s))
    (fderiv ℝ (packed (project m f)) (x+0•w) w) 0 at hproj
  simpa only [dg,zero_smul,add_zero] using hproj.unique h

theorem packed_T {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) :
    packed (T f) = fun x => fderiv ℝ (packed f) x Smooth.eT := by
  funext x
  have h : HasDerivAt (fun s => (s,x.2)) Smooth.eT x.1 :=
    (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact (((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt x.1 h).deriv

theorem packed_R {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) :
    packed (R f) = fun x => fderiv ℝ (packed f) x Smooth.eR := by
  funext x
  have h : HasDerivAt (fun s => (x.1,s,x.2.2)) Smooth.eR x.2.1 :=
    (hasDerivAt_const x.2.1 x.1).prodMk
      ((hasDerivAt_id' x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
  exact (((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt x.2.1 h).deriv

theorem packed_D {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) :
    packed (D f) = fun x => fderiv ℝ (packed f) x Smooth.eD := by
  funext x
  have h : HasDerivAt (fun s => (x.1,x.2.1,s,x.2.2.2)) Smooth.eD x.2.2.1 :=
    (hasDerivAt_const x.2.2.1 x.1).prodMk
      ((hasDerivAt_const x.2.2.1 x.2.1).prodMk ((hasDerivAt_id' x.2.2.1).prodMk
        (hasDerivAt_const x.2.2.1 x.2.2.2)))
  exact (((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt x.2.2.1 h).deriv

theorem packed_P {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) :
    packed (P f) = fun x => fderiv ℝ (packed f) x Smooth.eA := by
  funext x
  have h : HasDerivAt (fun s => (x.1,x.2.1,x.2.2.1,s)) Smooth.eA x.2.2.2 :=
    (hasDerivAt_const x.2.2.2 x.1).prodMk
      ((hasDerivAt_const x.2.2.2 x.2.1).prodMk ((hasDerivAt_const x.2.2.2 x.2.2.1).prodMk
        (hasDerivAt_id' x.2.2.2)))
  exact (((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt x.2.2.2 h).deriv

theorem derivative_smooth {d : Function4 → Function4} {w : Event}
    (hd : ∀ {k}, ContDiff ℝ ∞ (packed k) → packed (d k) = fun x => fderiv ℝ (packed k) x w)
    {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) : ContDiff ℝ ∞ (packed (d f)) := by
  rw [hd hf]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- A smooth coordinate derivative commutes with the azimuthal projection. -/
theorem project_derivative (m : ℤ) {d : Function4 → Function4} {w : Event}
    (hd : ∀ {k}, ContDiff ℝ ∞ (packed k) → packed (d k) = fun x => fderiv ℝ (packed k) x w)
    {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) : d (project m f) = project m (d f) := by
  funext t r θ a
  let x : Event := (t,r,θ,a)
  change packed (d (project m f)) x = chartMode m (fun b => packed (d f) (shiftAngle b x))
  simp only [hd (project_smooth m hf),fderiv_project m hf,hd hf]

private theorem axial_line_continuous {f : Function4} (hf : ContDiff ℝ ∞ (packed f))
    (t r θ a : ℝ) : Continuous (fun b => f t r θ (b+a)) :=
  hf.continuous.comp (by
    show Continuous (fun b : ℝ => (t,r,θ,b+a))
    fun_prop)

/-- Azimuthal projection commutes with the scalar wave operator. -/
theorem project_wave (m : ℤ) (M : ℝ) {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) :
    wave M (project m f) = project m (wave M f) := by
  have ht := derivative_smooth packed_T hf
  have hr := derivative_smooth packed_R hf
  have hd := derivative_smooth packed_D hf
  have hp := derivative_smooth packed_P hf
  funext t r θ a
  have hT := axial_line_continuous ht t r θ a
  have hR := axial_line_continuous hr t r θ a
  have hD := axial_line_continuous hd t r θ a
  have hTT := axial_line_continuous (derivative_smooth packed_T ht) t r θ a
  have hTR := axial_line_continuous (derivative_smooth packed_T hr) t r θ a
  have hRR := axial_line_continuous (derivative_smooth packed_R hr) t r θ a
  have hRP := axial_line_continuous (derivative_smooth packed_R hp) t r θ a
  have hDD := axial_line_continuous (derivative_smooth packed_D hd) t r θ a
  have hPP := axial_line_continuous (derivative_smooth packed_P hp) t r θ a
  simp (disch := fun_prop) only [wave,project_derivative m packed_T hf,project_derivative m packed_R hf,
    project_derivative m packed_D hf,project_derivative m packed_P hf,project_derivative m packed_T ht,
    project_derivative m packed_T hr,project_derivative m packed_R hr,project_derivative m packed_R hp,
    project_derivative m packed_D hd,project_derivative m packed_P hp,
    project,chartMode_add,chartMode_mul_left,chartMode_div_const]

/-- Azimuthal projection commutes with taking the geometric unit-normal
derivative on a time slice. -/
theorem project_normal (m : ℤ) (M : ℝ) {f : Function4} (hf : ContDiff ℝ ∞ (packed f)) :
    normal M (project m f) = project m (normal M f) := by
  funext t r θ a
  have hT := axial_line_continuous (derivative_smooth packed_T hf) t r θ a
  have hR := axial_line_continuous (derivative_smooth packed_R hf) t r θ a
  simp (disch := fun_prop) only [normal,project_derivative m packed_T hf,project_derivative m packed_R hf,
    project,chartMode_sub,chartMode_mul_left,chartMode_div_const]

end
end ExtremalKerr.Chart
