import ExtremalKerr.EndpointExistence

/-! # The first Volterra integral and its decay along the translated ray -/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set MeasureTheory Filter
open scoped BoundedContinuousFunction

variable {s : ℝ} {b c lam : ℂ}

def outward (z : region s) (t : ℝ) : region s :=
  ⟨shift z.val (max 0 t),shift_mem z.property (le_max_left _ _)⟩

theorem continuous_outward (s : ℝ) : Continuous (fun x : region s × ℝ => outward x.1 x.2) := by
  apply Continuous.subtype_mk
  unfold shift
  fun_prop

def tailIntegrand (b c lam : ℂ) (f : Amplitude s) (z : region s) (t : ℝ) :=
  ratio b z.val (max 0 t) * residual I b c lam (outward z t).val * f (outward z t)

def tail (b c lam : ℂ) (f : Amplitude s) (z : region s) :=
  ∫ t in Ioi (0:ℝ), tailIntegrand b c lam f z t

def tailCost (b c lam : ℂ) (f : Amplitude s) :=
  ratioBound b * residualBound I b c lam * ‖f‖

theorem tailCost_nonneg (b c lam : ℂ) (f : Amplitude s) : 0 ≤ tailCost b c lam f := by
  unfold tailCost ratioBound residualBound
  positivity

theorem tailIntegrand_bound (hs : 1 ≤ s) (hb : 0 ≤ b.im) (f : Amplitude s)
    (z : region s) {t : ℝ} (ht : 0 ≤ t) :
    ‖tailIntegrand b c lam f z t‖ ≤
      (tailCost b c lam f / ‖z.val‖^2) * Real.exp (-2*t) := by
  have hv := residual_estimate (k := I) (b := b) (c := c) (lam := lam)
    (hs.trans (outward z t).property.2)
  have hQ := ratio_estimate hb z.property.1 (region_ne (one_pos.trans_le hs) z) (le_max_left 0 t)
  rw [max_eq_right ht] at hQ
  have hC : 0 ≤ residualBound I b c lam := by unfold residualBound; positivity
  have hR := (shift_lower z.property.1 (le_max_left 0 t)).1
  have hV := hv.trans (div_le_div_of_nonneg_left hC
    (sq_pos_of_pos ((one_pos.trans_le hs).trans_le z.property.2))
    (pow_le_pow_left₀ (norm_nonneg _) hR 2))
  unfold tailIntegrand
  rw [norm_mul,norm_mul,max_eq_right ht]
  apply (mul_le_mul (mul_le_mul hQ hV (norm_nonneg _) (by unfold ratioBound; positivity))
    (f.norm_coe_le_norm _) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (div_nonneg hC (sq_nonneg _)))).trans_eq
  unfold tailCost
  ring

theorem continuous_tailIntegrand (hs : 1 ≤ s) (f : Amplitude s) :
    Continuous (fun x : region s × ℝ => tailIntegrand b c lam f x.1 x.2) := by
  let g : region s × ℝ → region s × (ℝ × ℝ) := fun x => (x.1,(s,x.2))
  have hg : Continuous g := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have he (z : region s) : inner z s = z := by ext1; simp [inner,shift]
  have h : Continuous (fun x : region s × (ℝ × ℝ) => integrand b c lam f x.1 x.2) :=
    continuous_integrand hs f
  have hh := h.comp hg
  refine hh.congr ?_
  intro x
  change integrand b c lam f x.1 (s,x.2) = tailIntegrand b c lam f x.1 x.2
  have ho (z : region s) (a t : ℝ) : outer z (a,t) = outward (inner z a) t := rfl
  simp only [integrand,ho,he,tailIntegrand]

theorem tail_integrable (hs : 1 ≤ s) (hb : 0 ≤ b.im) (f : Amplitude s) (z : region s) :
    IntegrableOn (tailIntegrand b c lam f z) (Ioi (0:ℝ)) := by
  have he := (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
    (tailCost b c lam f / ‖z.val‖^2)
  refine he.mono' ?_ ?_
  · have h : Continuous (fun x : region s × ℝ => tailIntegrand b c lam f x.1 x.2) :=
      continuous_tailIntegrand hs f
    exact (h.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact tailIntegrand_bound hs hb f z ht.le

theorem tail_bound (hs : 1 ≤ s) (hb : 0 ≤ b.im) (f : Amplitude s) (z : region s) :
    ‖tail b c lam f z‖ ≤ tailCost b c lam f / (2*‖z.val‖^2) := by
  unfold tail
  have he := (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
    (tailCost b c lam f / ‖z.val‖^2)
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖tailIntegrand b c lam f z t‖ ≤ (tailCost b c lam f / ‖z.val‖^2) * Real.exp (-2*t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact tailIntegrand_bound hs hb f z ht.le
  apply (norm_integral_le_of_norm_le he hbnd).trans_eq
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
  norm_num
  ring

theorem tail_continuous (hs : 1 ≤ s) (hb : 0 ≤ b.im) (f : Amplitude s) :
    Continuous (tail b c lam f) := by
  unfold tail
  refine continuous_of_dominated (μ := volume.restrict (Ioi (0:ℝ)))
    (F := tailIntegrand b c lam f)
    (bound := fun t => (tailCost b c lam f / s^2) * Real.exp (-2*t))
    (fun z => (tail_integrable hs hb f z).aestronglyMeasurable) ?_
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _) ?_
  · intro z
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (tailIntegrand_bound hs hb f z ht.le).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (tailCost_nonneg b c lam f)
        (sq_pos_of_pos (one_pos.trans_le hs))
        (pow_le_pow_left₀ (by linarith) z.property.2 2)) (Real.exp_pos _).le)
  · apply Eventually.of_forall
    intro t
    let embedding : region s → region s × ℝ := fun z => (z,t)
    have he : Continuous embedding := continuous_id.prodMk continuous_const
    change Continuous ((fun x : region s × ℝ => tailIntegrand b c lam f x.1 x.2) ∘ embedding)
    exact (continuous_tailIntegrand hs f).comp he

theorem integral_tail (hs : 1 ≤ s) (hb : 0 ≤ b.im) (f : Amplitude s) (z : region s) :
    solutionIntegral b c lam f z =
      ∫ a in Ioi s, tail b c lam f (inner z a) := by
  unfold solutionIntegral rayMeasure
  rw [integral_prod (integrand b c lam f z) (integrand_integrable hs hb f z)]
  rfl

end
end ExtremalKerr.Radial.Endpoint
