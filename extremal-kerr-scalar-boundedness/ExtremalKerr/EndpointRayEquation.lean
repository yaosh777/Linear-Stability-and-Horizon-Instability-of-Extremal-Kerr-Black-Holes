import ExtremalKerr.EndpointTail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differentiating the fixed point along an outward integration ray -/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set MeasureTheory Filter
open scoped BoundedContinuousFunction Topology

variable {s : ℝ} {b c lam : ℂ}

theorem translated_Ioi (F : ℝ → ℂ) (a d : ℝ) :
    (∫ t in Ioi a, F (t+d)) = ∫ u in Ioi (a+d), F u := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) d).setIntegral_preimage_emb
    (MeasurableEquiv.addRight d).measurableEmbedding F (Ioi (a+d))
  have he : (fun t : ℝ => t+d) ⁻¹' Ioi (a+d) = Ioi a := by
    ext t
    simp
  rw [he] at h
  exact h

theorem moving_tail_deriv {F : ℝ → ℂ} (hF : Continuous F)
    (hi : IntegrableOn F (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => ∫ x in Ioi u, F x) (-F t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hh := h.const_sub (∫ x in Ioi (0:ℝ), F x)
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hu.le,sub_sub_cancel]

theorem outward_add (z : region s) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    outward (outward z t) a = outward z (t+a) := by
  apply Subtype.ext
  simp only [outward,max_eq_right ht,max_eq_right ha,max_eq_right (add_nonneg ht ha),shift,
    ofReal_add,add_assoc]

theorem inner_eq (z : region s) {a : ℝ} :
    inner z a = outward z (a-s) := rfl

def qPhase (b z : ℂ) := Complex.exp (-2*z + 2*I*b*Complex.log z)

theorem qPhase_ne (b z : ℂ) : qPhase b z ≠ 0 := Complex.exp_ne_zero _

theorem ratio_quotient (b z : ℂ) (t : ℝ) :
    ratio b z t = qPhase b (shift z t) / qPhase b z := by
  rw [ratio,qPhase,qPhase,← Complex.exp_sub,shift]
  congr 1
  push_cast
  ring

theorem qPhase_deriv {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (qPhase b) (2*slope I b z*qPhase b z) z := by
  have hh := (((hasDerivAt_id z).const_mul (-2:ℂ)).add
    ((Complex.hasDerivAt_log hz).const_mul (2*I*b)))
  have h' : HasDerivAt (fun w : ℂ => -2*w + 2*I*b*log w) (-2+2*I*b*z⁻¹) z := by
    rw [mul_one] at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  change HasDerivAt (fun w => exp (-2*w + 2*I*b*log w)) _ z
  convert h'.cexp using 1
  unfold qPhase slope
  rw [div_eq_mul_inv,neg_mul]
  linear_combination (2 * exp (-(2*z) + 2*I*b*log z)) * Complex.I_sq

def qSource (b c lam : ℂ) (f : Amplitude s) (z : region s) (t : ℝ) :=
  qPhase b (outward z t).val * residual I b c lam (outward z t).val * f (outward z t)

theorem qSource_formula (f : Amplitude s) (z : region s) (t : ℝ) :
    qSource b c lam f z t = qPhase b z.val * tailIntegrand b c lam f z t := by
  unfold qSource tailIntegrand
  rw [ratio_quotient]
  change qPhase b (outward z t).val * _ * _ =
    qPhase b z.val * (qPhase b (outward z t).val / qPhase b z.val * _ * _)
  field_simp [qPhase_ne b z.val]

theorem qSource_integrable (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s) (z : region s) :
    IntegrableOn (qSource b c lam f z) (Ioi 0) := by
  have he : qSource b c lam f z = fun t => qPhase b z.val * tailIntegrand b c lam f z t :=
    funext (qSource_formula f z)
  rw [he]
  exact (tail_integrable hs hb f z).const_mul _

theorem qSource_continuous (hs : 1 ≤ s) (f : Amplitude s) (z : region s) :
    Continuous (qSource b c lam f z) := by
  have he : qSource b c lam f z = fun t => qPhase b z.val * tailIntegrand b c lam f z t :=
    funext (qSource_formula f z)
  rw [he]
  have hh : Continuous (fun x : region s × ℝ => tailIntegrand b c lam f x.1 x.2) :=
    continuous_tailIntegrand hs f
  let embedding : ℝ → region s × ℝ := fun t => (z,t)
  have he' : Continuous embedding := continuous_const.prodMk continuous_id
  change Continuous (fun t => qPhase b z.val * ((fun x : region s × ℝ =>
    tailIntegrand b c lam f x.1 x.2) ∘ embedding) t)
  exact continuous_const.mul (hh.comp he')

theorem tail_outward (f : Amplitude s) (z : region s) {t : ℝ} (ht : 0 ≤ t) :
    tail b c lam f (outward z t) =
      (qPhase b (outward z t).val)⁻¹ * (∫ x in Ioi t, qSource b c lam f z x) := by
  have he := translated_Ioi (qSource b c lam f z) 0 t
  rw [zero_add] at he
  rw [← he, ← integral_const_mul]
  unfold tail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  have ha' : 0 ≤ a := le_of_lt ha
  change tailIntegrand b c lam f (outward z t) a = _ * qSource b c lam f z (a+t)
  rw [tailIntegrand,ratio_quotient,add_comm a t]
  unfold qSource
  rw [← outward_add z ht ha']
  change qPhase b (outward (outward z t) a).val / qPhase b (outward z t).val * _ * _ =
    (qPhase b (outward z t).val)⁻¹ * (qPhase b (outward (outward z t) a).val * _ * _)
  ring

theorem volterra_outward (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    {f : Amplitude s} (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z)
    (z : region s) {t : ℝ} (ht : 0 ≤ t) :
    f (outward z t) = 1 - ∫ a in Ioi t, tail b c lam f (outward z a) := by
  rw [hf,integral_tail hs hb]
  congr 1
  have he := translated_Ioi (fun a => tail b c lam f (outward z a)) s (t-s)
  rw [show s+(t-s) = t by ring] at he
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  change tail b c lam f (inner (outward z t) a) = tail b c lam f (outward z (a+(t-s)))
  rw [inner_eq,outward_add z ht (sub_nonneg.mpr ha.le)]
  congr 2
  ring

theorem outward_tail_integrable (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    (f : Amplitude s) (z : region s) :
    IntegrableOn (fun a => tail b c lam f (outward z a)) (Ioi 0) := by
  have h := (integrand_integrable (c := c) (lam := lam) hs hb f z).integral_prod_left
  change IntegrableOn (fun a => tail b c lam f (inner z a)) (Ioi s) at h
  have he := (measurePreserving_add_right (volume : Measure ℝ) (-s)).integrableOn_comp_preimage
    (MeasurableEquiv.addRight (-s)).measurableEmbedding
    (f := fun a => tail b c lam f (outward z a)) (s := Ioi 0)
  have hh : (fun a : ℝ => a + -s) ⁻¹' Ioi (0:ℝ) = Ioi s := by
    ext a
    simp [← sub_eq_add_neg]
  rw [hh] at he
  exact he.mp h

theorem outward_continuous (z : region s) : Continuous (outward z) :=
  (continuous_outward s).comp (continuous_const.prodMk continuous_id)

theorem amplitude_first (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    {f : Amplitude s} (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z)
    (z : region s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => f (outward z u)) (tail b c lam f (outward z t)) t := by
  have h := (moving_tail_deriv ((tail_continuous (c := c) (lam := lam) hs hb f).comp (outward_continuous z))
    (outward_tail_integrable hs hb f z) ht).const_sub (1:ℂ)
  rw [neg_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  exact volterra_outward hs hb hf z hu.le

theorem qPhase_outward_deriv (hs : 1 ≤ s) (z : region s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => qPhase b (outward z u).val)
      (2*slope I b (outward z t).val * qPhase b (outward z t).val) t := by
  let hz' := outward z t
  have hd := qPhase_deriv (b := b) (Projection.right_slit hz'.property.1
    (region_ne (one_pos.trans_le hs) hz'))
  have ho : HasDerivAt (fun u : ℝ => shift z.val u) (1:ℂ) t :=
    Complex.ofRealCLM.hasDerivAt.const_add z.val
  have he : shift z.val t = hz'.val := by simp [hz',outward,max_eq_right ht.le]
  rw [← he] at hd
  have h := hd.scomp t ho
  rw [one_smul] at h
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  simp [outward,max_eq_right hu.le]

theorem amplitude_second (hs : 1 ≤ s) (hb : -1 ≤ b.im)
    (f : Amplitude s) (z : region s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => tail b c lam f (outward z u))
      (-(2*slope I b (outward z t).val) * tail b c lam f (outward z t) -
        residual I b c lam (outward z t).val * f (outward z t)) t := by
  have hd := moving_tail_deriv (qSource_continuous (c := c) (lam := lam) hs f z) (qSource_integrable hs hb f z) ht
  have hq := qPhase_outward_deriv (b := b) hs z ht
  have hq' := qPhase_ne b (outward z t).val
  have h := hd.div hq hq'
  have h' := h.congr_of_eventuallyEq (f₁ := fun u => tail b c lam f (outward z u)) (by
    filter_upwards [lt_mem_nhds ht] with u hu
    change tail b c lam f (outward z u) = (∫ x in Ioi u, qSource b c lam f z x) / _
    rw [tail_outward f z hu.le, div_eq_mul_inv,mul_comm])
  convert h' using 1
  rw [tail_outward f z ht.le,qSource]
  field_simp [hq']
  ring

end
end ExtremalKerr.Radial.Endpoint
