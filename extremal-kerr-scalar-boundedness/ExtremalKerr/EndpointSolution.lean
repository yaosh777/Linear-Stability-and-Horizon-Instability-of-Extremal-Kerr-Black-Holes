import ExtremalKerr.EndpointAnalytic

/-! # The complex radial endpoint equation and the normalized solution -/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set Filter
open scoped BoundedContinuousFunction Topology

variable {s : ℝ} {b c lam : ℂ} {z : region s}

theorem outward_interior (hz : z.val ∈ openRegion s) (t : ℝ) :
    (outward z t).val ∈ openRegion s :=
  shift_open hz (le_max_left _ _)

theorem interior_anchor (hz : z.val ∈ openRegion s) :
    ∃ p : region s, p.val ∈ openRegion s ∧ ∃ t > (0:ℝ), outward p t = z := by
  let t := min z.val.re (‖z.val‖-s) / 2
  have ht : 0 < t := half_pos (lt_min hz.1 (sub_pos.mpr hz.2))
  have h₁ : t < z.val.re := by unfold t; linarith [min_le_left z.val.re (‖z.val‖-s),hz.1]
  have h₂ : t < ‖z.val‖-s := by unfold t; linarith [min_le_right z.val.re (‖z.val‖-s),hz.2]
  let p := z.val-(t:ℂ)
  have hp : p ∈ openRegion s := by
    constructor
    · change 0 < (z.val-(t:ℂ)).re
      simpa only [sub_re,ofReal_re] using sub_pos.mpr h₁
    · have hnorm := norm_sub_norm_le z.val (t:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hnorm
      change s < ‖z.val-(t:ℂ)‖
      linarith
  refine ⟨⟨p,openRegion_subset s hp⟩,hp,t,ht,Subtype.ext ?_⟩
  change shift p (max 0 t) = z.val
  unfold shift p
  rw [max_eq_right ht.le,sub_add_cancel]

theorem deriv_along {F : ℂ → ℂ} {D : ℂ} (p : region s) {t : ℝ} (ht : 0 < t)
    (hF : HasDerivAt F D (outward p t).val) :
    HasDerivAt (fun u => F (outward p u).val) D t := by
  have ho : HasDerivAt (fun u : ℝ => shift p.val u) (1:ℂ) t :=
    Complex.ofRealCLM.hasDerivAt.const_add p.val
  have he : shift p.val t = (outward p t).val := by simp [outward,max_eq_right ht.le]
  rw [← he] at hF
  have hh := hF.scomp t ho
  rw [one_smul] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  simp [outward,max_eq_right hu.le]

theorem complex_first (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    {f : Amplitude s} (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z)
    (hd : DifferentiableOn ℂ (extended f) (openRegion s)) (hz : z.val ∈ openRegion s) :
    HasDerivAt (extended f) (tail b c lam f z) z.val := by
  obtain ⟨p,_,t,ht,rfl⟩ := interior_anchor hz
  have hF := (hd.differentiableAt ((openRegion_open s).mem_nhds hz)).hasDerivAt
  have hh := (deriv_along p ht hF).congr_of_eventuallyEq
    (f₁ := fun u => f (outward p u))
    (Eventually.of_forall fun u => (extended_apply f (outward p u)).symm)
  exact hF.congr_deriv (hh.unique (amplitude_first hs hb hf p ht))

theorem complex_second (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    {f : Amplitude s} (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z)
    (hd : DifferentiableOn ℂ (extended f) (openRegion s)) (hz : z.val ∈ openRegion s) :
    HasDerivAt (deriv (extended f))
      (-(2*slope I b z.val)*tail b c lam f z - residual I b c lam z.val*f z) z.val := by
  obtain ⟨p,hp,t,ht,rfl⟩ := interior_anchor hz
  have hF := ((hd.deriv (openRegion_open s)).differentiableAt
    ((openRegion_open s).mem_nhds hz)).hasDerivAt
  have hh := (deriv_along p ht hF).congr_of_eventuallyEq
    (f₁ := fun u => tail b c lam f (outward p u))
    (Eventually.of_forall fun u => (complex_first hs hb hf hd (outward_interior hp u)).deriv.symm)
  exact hF.congr_deriv (hh.unique (amplitude_second hs hb f p ht))

def normalizedField (b : ℂ) (f : Amplitude s) (z : ℂ) :=
  phase I b z * extended f z

theorem normalized_solves (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    {f : Amplitude s} (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z)
    (hd : DifferentiableOn ℂ (extended f) (openRegion s)) (hz : z.val ∈ openRegion s) :
    let A := normalizedField b f
    let P := fun w => phase I b w * (slope I b w*extended f w+deriv (extended f) w)
    HasDerivAt A (P z.val) z.val ∧
      HasDerivAt P (-potential I b c lam z.val * A z.val) z.val := by
  have hslit : z.val ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz.1)
  have h1 := complex_first hs hb hf hd hz
  have h2 := complex_second hs hb hf hd hz
  rw [← h1.deriv, ← extended_apply f z] at h2
  exact restore_phase hslit (h1.congr_deriv h1.deriv.symm) h2

theorem normalized_fixed_properties (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    (hc : integralCost b c lam ≤ s) {f : Amplitude s}
    (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z) :
    ‖f‖ ≤ 2 ∧
      (∀ z, ‖f z-1‖ ≤ 4 * (ratioBound b * residualBound I b c lam) / ‖z.val‖) ∧
      DifferentiableOn ℂ (extended f) (openRegion s) ∧
      (∀ z : region s, z.val ∈ openRegion s →
        ‖deriv (extended f) z.val‖ ≤ (ratioBound b * residualBound I b c lam)/‖z.val‖^2) ∧
      ∀ z : region s, z.val ∈ openRegion s →
        let A := normalizedField b f
        let P := fun w => phase I b w * (slope I b w*extended f w+deriv (extended f) w)
        HasDerivAt A (P z.val) z.val ∧
          HasDerivAt P (-potential I b c lam z.val * A z.val) z.val := by
  have hn := amplitude_norm hs hb hc hf
  have hd := hol_fixed hs hb hc hf
  have hp : 0 ≤ ratioBound b * residualBound I b c lam := by unfold ratioBound residualBound; positivity
  refine ⟨hn,?_,hd,?_,fun z hz => normalized_solves hs hb hf hd hz⟩
  · intro z
    apply (amplitude_error hs hb hf z).trans
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    unfold tailCost
    nlinarith [mul_le_mul_of_nonneg_left hn hp]
  · intro z hz
    rw [(complex_first hs hb hf hd hz).deriv]
    apply (tail_bound hs hb f z).trans
    have hz' := (one_pos.trans_le hs).trans_le z.property.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold tailCost
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hp) (sq_nonneg ‖z.val‖)]

theorem normalized_exists (hb : -1 ≤ b.im) :
    ∃ f : Amplitude (radius b c lam), ‖f‖ ≤ 2 ∧
      (∀ z, ‖f z-1‖ ≤ 4 * (ratioBound b * residualBound I b c lam) / ‖z.val‖) ∧
      DifferentiableOn ℂ (extended f) (openRegion (radius b c lam)) ∧
      (∀ z : region (radius b c lam), z.val ∈ openRegion (radius b c lam) →
        ‖deriv (extended f) z.val‖ ≤ (ratioBound b * residualBound I b c lam)/‖z.val‖^2) ∧
      ∀ z : region (radius b c lam), z.val ∈ openRegion (radius b c lam) →
        let A := normalizedField b f
        let P := fun w => phase I b w * (slope I b w*extended f w+deriv (extended f) w)
        HasDerivAt A (P z.val) z.val ∧
          HasDerivAt P (-potential I b c lam z.val * A z.val) z.val := by
  obtain ⟨f,hf,_⟩ := volterra_exists (c := c) (lam := lam) hb
  exact ⟨f,normalized_fixed_properties (le_max_left _ _) hb (le_max_right _ _) hf⟩

end
end ExtremalKerr.Radial.Endpoint
