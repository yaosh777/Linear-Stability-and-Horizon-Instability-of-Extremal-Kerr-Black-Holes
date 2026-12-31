import ExtremalKerr.SpatialMoments
import ExtremalKerr.KerrModeDifferentiation
import ExtremalKerr.AxialTraces

/-! The time-transformed spatial jets projected onto every azimuthal mode. -/

namespace ExtremalKerr.Chart
noncomputable section
open Complex Filter Set
open scoped Topology
attribute [local instance] positivePeriod

def profileMode (m : ℤ) (U V : C(Energy.Point,ℝ)) (r θ : ℝ) : ℂ :=
  chartMode m (fun a => combine (U (r,θ,a)) (V (r,θ,a)))

private theorem profile_complex_cont (U V : C(Energy.Point,ℝ)) :
    Continuous (fun p : Energy.Point => combine (U p) (V p)) := by
  unfold combine
  fun_prop

set_option maxHeartbeats 900000 in
/-- Coordinate projection of the paired real jets, with the mixed azimuthal
derivative expressed through the radial derivative of the same mode. -/
theorem PairAt.modeJet {M t : ℝ} {u : Function4} {U V : Energy.Profile}
    (h : PairAt M t u U V)
    (hp : ∀ r, M < r → ∀ θ ∈ Ioo 0 Real.pi,
      Function.Periodic (fun a => u t r θ a) (2*Real.pi))
    (m : ℤ) {r θ : ℝ} (hr : M < r) (hθ : θ ∈ Ioo 0 Real.pi) :
    let F := profileMode m U.u V.u
    let Fr := profileMode m U.v V.v
    let Fθ := profileMode m U.q V.q
    let Frr := profileMode m U.rr V.rr
    let Fθθ := profileMode m U.dd V.dd
    HasDerivAt (fun x => F x θ) (Fr r θ) r ∧
      HasDerivAt (fun x => Fr x θ) (Frr r θ) r ∧
      HasDerivAt (F r) (Fθ r θ) θ ∧
      HasDerivAt (Fθ r) (Fθθ r θ) θ ∧
      profileMode m U.p V.p r θ = I*(m:ℂ)*F r θ ∧
      profileMode m U.pp V.pp r θ = (I*(m:ℂ))^2*F r θ ∧
      profileMode m U.rp V.rp r θ = I*(m:ℂ)*Fr r θ := by
  let F := profileMode m U.u V.u
  let Fr := profileMode m U.v V.v
  let P := profileMode m U.p V.p
  have hrc (A B : C(Energy.Point,ℝ)) :
      Continuous (fun p : ℝ × ℝ => combine (A (p.1,θ,p.2)) (B (p.1,θ,p.2))) :=
    (profile_complex_cont A B).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hθc (A B : C(Energy.Point,ℝ)) :
      Continuous (fun p : ℝ × ℝ => combine (A (r,p.1,p.2)) (B (r,p.1,p.2))) :=
    (profile_complex_cont A B).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hc (A B : C(Energy.Point,ℝ)) (x : ℝ) :
      Continuous (fun a => combine (A (x,θ,a)) (B (x,θ,a))) :=
    (hrc A B).comp (continuous_const.prodMk continuous_id)
  have hFr : HasDerivAt (fun x => F x θ) (Fr r θ) r :=
    chartMode_spatial_deriv m (hrc U.u V.u) (hrc U.v V.v) (Ioi_mem_nhds hr)
      (fun _ hy a _ => combine_deriv (h.left hy hθ a).ur (h.right hy hθ a).ur)
  have hFrr : HasDerivAt (fun x => Fr x θ) (profileMode m U.rr V.rr r θ) r :=
    chartMode_spatial_deriv m (hrc U.v V.v) (hrc U.rr V.rr) (Ioi_mem_nhds hr)
      (fun _ hy a _ => combine_deriv (h.left hy hθ a).vr (h.right hy hθ a).vr)
  have hFθ : HasDerivAt (F r) (profileMode m U.q V.q r θ) θ :=
    chartMode_spatial_deriv m (hθc U.u V.u) (hθc U.q V.q) (isOpen_Ioo.mem_nhds hθ)
      (fun _ hy a _ => combine_deriv (h.left hr hy a).uθ (h.right hr hy a).uθ)
  have hFθθ : HasDerivAt (profileMode m U.q V.q r) (profileMode m U.dd V.dd r θ) θ :=
    chartMode_spatial_deriv m (hθc U.q V.q) (hθc U.dd V.dd) (isOpen_Ioo.mem_nhds hθ)
      (fun _ hy a _ => combine_deriv (h.left hr hy a).qθ (h.right hr hy a).qθ)
  have hP (x : ℝ) (hx : M < x) : P x θ = I*(m:ℂ)*F x θ := by
    unfold P F profileMode
    apply chartMode_azimuth_deriv m
    · exact fun a _ => combine_deriv (h.left hx hθ a).ua (h.right hx hθ a).ua
    · exact hc U.p V.p x
    · rw [← h.values hx hθ _,← h.values hx hθ _]
      simpa only [zero_add] using hp x hx θ hθ 0
  have hPperiod : combine (U.p (r,θ,2*Real.pi)) (V.p (r,θ,2*Real.pi)) =
      combine (U.p (r,θ,0)) (V.p (r,θ,0)) := by
    have hq := periodic_slope (hp r hr θ hθ) (fun a => h.azimuth hr hθ a)
    simpa only [zero_add] using hq 0
  have hPP : profileMode m U.pp V.pp r θ = (I*(m:ℂ))^2*F r θ := by
    have he := chartMode_azimuth_deriv m (f := fun a => combine (U.p (r,θ,a)) (V.p (r,θ,a)))
      (df := fun a => combine (U.pp (r,θ,a)) (V.pp (r,θ,a)))
      (fun a _ => combine_deriv (h.left hr hθ a).pa (h.right hr hθ a).pa)
      (hc U.pp V.pp r) hPperiod
    change profileMode m U.pp V.pp r θ = I*(m:ℂ)*P r θ at he
    rw [he,hP r hr,pow_two]
    ring
  have hRP : profileMode m U.rp V.rp r θ = I*(m:ℂ)*Fr r θ := by
    have he : HasDerivAt (fun x => P x θ) (profileMode m U.rp V.rp r θ) r :=
      chartMode_spatial_deriv m (hrc U.p V.p) (hrc U.rp V.rp) (Ioi_mem_nhds hr)
        (fun _ hy a _ => combine_deriv (h.left hy hθ a).pr (h.right hy hθ a).pr)
    have heq : (fun x => P x θ) =ᶠ[𝓝 r] (fun x => I*(m:ℂ)*F x θ) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact hP x hx
    exact he.unique ((hFr.const_mul (I*(m:ℂ))).congr_of_eventuallyEq heq)
  exact ⟨hFr,hFrr,hFθ,hFθθ,hP r hr,hPP,hRP⟩

/-- The existing spatial-estimate construction gives actual paired spatial
profiles for the high imaginary-axis transform. -/
theorem _root_.ExtremalKerr.SpatialEstimates.highPair {M : ℝ} {χ : ℝ → ℂ} {F : Field}
    (h : SpatialEstimates M χ F) :
    ∀ᶠ s : ℝ in atTop, ∃ U V : Energy.Profile,
      PairAt M 0 (transformed s (cut χ (lift F))) U V := by
  obtain ⟨⟨k,U,hu,h₁⟩,⟨k',V,hv,h₂⟩⟩ := h
  have he (t) : PairAt M t (cut χ (lift F)) (U t) (V t) := by
    refine ⟨fun hr ht a => hu.jet t _ hr _ ht a,fun hr ht a => hv.jet t _ hr _ ht a,?_⟩
    intro r θ hr ht a
    apply Complex.ext
    · rw [combine_re,h₁ t r hr θ (Ioo_subset_Icc_self ht) a]
      rfl
    · rw [combine_im,h₂ t r hr θ (Ioo_subset_Icc_self ht) a]
      rfl
  filter_upwards [eventually_gt_atTop k,eventually_gt_atTop k'] with s hs hs'
  exact ⟨hu.transform hs,hv.transform hs',paired_transform hu hv he hs hs'⟩

end
end ExtremalKerr.Chart
