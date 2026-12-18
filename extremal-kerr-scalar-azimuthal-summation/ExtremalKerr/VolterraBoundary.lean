import ExtremalKerr.ParametricEndpointState

/-! Continuous dependence of the normalized outgoing data up to the frequency boundary. -/

namespace ExtremalKerr.Radial.Endpoint.VolterraFamily
noncomputable section
open Complex Set Filter MeasureTheory Metric
open scoped BoundedContinuousFunction Topology

variable {X : Type*} [PseudoMetricSpace X] {S U : Set X} {s : ℝ} (F : VolterraFamily S s)

theorem path_kernel_continuous (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U)
    (hl : ContinuousOn F.lam U) {z : X → ℂ} (hZ : ContinuousOn z U)
    (hz : MapsTo z U (openRegion s)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun p => ratio (F.b p) (z p) t *
      residual I (F.b p) (F.c p) (F.lam p) (shift (z p) t)) U := by
  let w := fun p => shift (z p) t
  have hw : ContinuousOn w U := hZ.add continuousOn_const
  have hw' : MapsTo w U (openRegion s) := fun p hp => shift_open (hz hp) ht
  have slit {v : ℂ} (hv : v ∈ openRegion s) : v ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl hv.1)
  have hn (p : X) (hp : p ∈ U) : w p ≠ 0 := slitPlane_ne_zero (slit (hw' hp))
  have hlogz := hZ.clog (fun p hp => slit (hz hp))
  have hlogw := hw.clog (fun p hp => slit (hw' hp))
  have hR : ContinuousOn (fun p => ratio (F.b p) (z p) t) U := by
    unfold ratio
    exact (continuousOn_const.add ((continuousOn_const.mul hb).mul (hlogw.sub hlogz))).cexp
  have hV : ContinuousOn (fun p => residual I (F.b p) (F.c p) (F.lam p) (w p)) U := by
    unfold residual
    exact (((((continuousOn_const.mul hc).sub hl).sub (continuousOn_const.mul hb)).div
      (hw.pow 2) (fun p hp => pow_ne_zero _ (hn p hp))).add
      (((continuousOn_const.mul hb).mul hc).div (hw.pow 3) (fun p hp => pow_ne_zero _ (hn p hp)))).add
      ((hc.pow 2).div (hw.pow 4) (fun p hp => pow_ne_zero _ (hn p hp)))
  exact hR.mul hV

theorem ray_integral_continuous {f : S → Amplitude s} (hUS : U ⊆ S)
    (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U) (hl : ContinuousOn F.lam U)
    (hf : ∀ z : X → ℂ, ContinuousOn z U → MapsTo z U (openRegion s) → ContinuousOn (evaluate f z) U)
    {B : ℝ} (hB : ∀ p : S, ‖f p‖ ≤ B)
    {z : X → ℂ} (hZ : ContinuousOn z U) (hz : MapsTo z U (openRegion s)) :
    ContinuousOn (fun p => ∫ a, F.rayAt f z p a ∂rayMeasure s) U := by
  have hR (p : X) (hp : p ∈ U) : z p ∈ region s := openRegion_subset s (hz hp)
  have hAt (p : X) (hp : p ∈ U) :
      F.rayAt f z p = integrand (F.b p) (F.c p) (F.lam p) (f ⟨p,hUS hp⟩) ⟨z p,hR p hp⟩ := by
    funext a
    rw [rayAt,dite_eq_left (hUS hp),dite_eq_left (hR p hp)]
  have ha : ∀ᵐ a ∂rayMeasure s, a ∈ Ioi s ×ˢ Ioi (0:ℝ) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).2
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ h₁ =>
      (ae_restrict_mem measurableSet_Ioi).mono fun _ h₂ => ⟨h₁,h₂⟩
  refine continuousOn_of_dominated (F := F.rayAt f z) (bound := fun a => s*B*majorKernel a) ?_ ?_
    ((major_integrable (one_pos.trans_le F.cutoff)).const_mul (s*B)) ?_
  · intro p hp
    rw [hAt p hp]
    exact (integrand_integrable F.cutoff (F.damping p (hUS hp)) _ _).aestronglyMeasurable
  · intro p hp
    filter_upwards [ha] with a ha
    rw [hAt p hp]
    have he := integrand_bound (c := F.c p) (lam := F.lam p)
      F.cutoff (F.damping p (hUS hp)) (f ⟨p,hUS hp⟩) ⟨z p,hR p hp⟩ (p := a) ha.1.le ha.2.le
    have hu := mul_le_mul (F.cost p (hUS hp)) (hB ⟨p,hUS hp⟩) (norm_nonneg _) (zero_le_one.trans F.cutoff)
    have hk : 0 ≤ majorKernel a :=
      mul_nonneg (Real.rpow_nonneg ((zero_le_one.trans F.cutoff).trans ha.1.le) _) (Real.exp_pos _).le
    exact he.trans (mul_le_mul_of_nonneg_right hu hk)
  · filter_upwards [ha] with a ha
    let q := fun p => shift (z p) (max 0 (a.1-s))
    let w := fun p => shift (q p) (max 0 a.2)
    have hq : ContinuousOn q U := hZ.add continuousOn_const
    have hq' : MapsTo q U (openRegion s) := fun p hp => shift_open (hz hp) (le_max_left _ _)
    have hw : ContinuousOn w U := hq.add continuousOn_const
    have hw' : MapsTo w U (openRegion s) := fun p hp => shift_open (hq' hp) (le_max_left _ _)
    apply ((F.path_kernel_continuous hb hc hl hq hq' (le_max_left 0 a.2)).mul (hf w hw hw')).congr
    intro p hp
    dsimp only
    rw [hAt p hp,Pi.mul_apply,evaluate_at (hUS hp) (openRegion_subset s (hw' hp))]
    rfl

theorem approximant_continuous (hUS : U ⊆ S)
    (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U) (hl : ContinuousOn F.lam U) :
    ∀ n (z : X → ℂ), ContinuousOn z U → MapsTo z U (openRegion s) →
      ContinuousOn (evaluate (F.approximant n) z) U := by
  intro n
  induction n with
  | zero =>
    intro z _ hz
    apply (continuousOn_const (c := (0:ℂ))).congr
    intro p hp
    rw [evaluate_at (hUS hp) (openRegion_subset s (hz hp))]
    simp [approximant]
  | succ n ih =>
    intro z hZ hz
    have h := F.ray_integral_continuous hUS hb hc hl ih (fun p => F.approximant_norm_le p n) hZ hz
    apply (continuousOn_const.sub h).congr
    intro p hp
    have hS := hUS hp
    have hr := openRegion_subset s (hz hp)
    rw [evaluate_at hS hr,F.approximant_succ]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun a => by rw [rayAt,dite_eq_left hS,dite_eq_left hr]

theorem amplitude_continuous (hUS : U ⊆ S)
    (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U) (hl : ContinuousOn F.lam U)
    {z : X → ℂ} (hZ : ContinuousOn z U) (hz : MapsTo z U (openRegion s)) :
    ContinuousOn (evaluate F.amplitude z) U := by
  have ht := F.evaluate_converges hUS (fun p hp => openRegion_subset s (hz hp))
  exact ht.continuousOn (Eventually.of_forall fun n => F.approximant_continuous hUS hb hc hl n z hZ hz).frequently

theorem amplitude_tail_continuous (hUS : U ⊆ S)
    (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U) (hl : ContinuousOn F.lam U)
    {z : X → ℂ} (hZ : ContinuousOn z U) (hz : MapsTo z U (openRegion s)) :
    ContinuousOn (fun p => ∫ t in Ioi (0:ℝ), F.tailAt F.amplitude z p t) U := by
  let B := s/s^2
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hR (p : X) (hp : p ∈ U) : z p ∈ region s := openRegion_subset s (hz hp)
  have hAt (p : X) (hp : p ∈ U) :
      F.tailAt F.amplitude z p = tailIntegrand (F.b p) (F.c p) (F.lam p)
        (F.amplitude ⟨p,hUS hp⟩) ⟨z p,hR p hp⟩ := by
    funext a
    rw [tailAt,dite_eq_left (hUS hp),dite_eq_left (hR p hp)]
  have ha : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  refine continuousOn_of_dominated (F := F.tailAt F.amplitude z) (bound := fun t => B*Real.exp (-2*t)) ?_ ?_
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul B) ?_
  · intro p hp
    rw [hAt p hp]
    exact (tail_integrable F.cutoff (F.damping p (hUS hp)) _ _).aestronglyMeasurable
  · intro p hp
    filter_upwards [ha] with t ht
    rw [hAt p hp]
    have h := tailIntegrand_bound F.cutoff (F.damping p (hUS hp))
      (F.amplitude ⟨p,hUS hp⟩) ⟨z p,hR p hp⟩ (c := F.c p) (lam := F.lam p) ht.le
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have hK : tailCost (F.b p) (F.c p) (F.lam p) (F.amplitude ⟨p,hUS hp⟩) ≤ s := by
      have hC := F.cost p (hUS hp)
      unfold integralCost at hC
      unfold tailCost
      have hP : 0 ≤ ratioBound (F.b p)*residualBound I (F.b p) (F.c p) (F.lam p) := by
        unfold ratioBound residualBound; positivity
      linarith [mul_le_mul_of_nonneg_left (F.amplitude_norm_le ⟨p,hUS hp⟩) hP]
    exact div_le_div_of_nonneg_right hK (sq_nonneg _) |>.trans
      (div_le_div_of_nonneg_left (by linarith [F.cutoff]) (sq_pos_of_pos (by linarith [F.cutoff]))
        (pow_le_pow_left₀ (by linarith [F.cutoff]) (hR p hp).2 2))
  · filter_upwards [ha] with t ht
    let w := fun p => shift (z p) (max 0 t)
    have hw : ContinuousOn w U := hZ.add continuousOn_const
    have hw' : MapsTo w U (openRegion s) := fun p hp => shift_open (hz hp) (le_max_left _ _)
    apply ((F.path_kernel_continuous hb hc hl hZ hz (le_max_left 0 t)).mul
      (F.amplitude_continuous hUS hb hc hl hw hw')).congr
    intro p hp
    dsimp only
    rw [hAt p hp,Pi.mul_apply,evaluate_at (hUS hp) (openRegion_subset s (hw' hp))]
    rfl

theorem endpoint_continuous (hUS : U ⊆ S)
    (hb : ContinuousOn F.b U) (hc : ContinuousOn F.c U) (hl : ContinuousOn F.lam U)
    {k z : X → ℂ} (hk : ContinuousOn k U) (hZ : ContinuousOn z U)
    (hks : ∀ p ∈ U, -I*k p ∈ slitPlane)
    (hw : MapsTo (fun p => toRay (k p) (z p)) U (openRegion s)) :
    ContinuousOn (F.endpointAt k z) U := by
  let w := fun p => toRay (k p) (z p)
  have hW : ContinuousOn w U := (continuousOn_const.mul hk).mul hZ
  have hws (p : X) (hp : p ∈ U) : w p ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (hw hp).1)
  have hA := F.amplitude_continuous hUS hb hc hl hW hw
  have hD := F.amplitude_tail_continuous hUS hb hc hl hW hw
  have hLog := hW.clog hws
  have hPhase : ContinuousOn (fun p => phase I (F.b p) (w p)) U := by
    unfold phase
    exact ((continuousOn_const.mul hW).add ((continuousOn_const.mul hb).mul hLog)).cexp
  have hSlope : ContinuousOn (fun p => slope I (F.b p) (w p)) U := by
    unfold slope
    exact continuousOn_const.mul (continuousOn_const.add (hb.div hW (fun p hp => slitPlane_ne_zero (hws p hp))))
  have hLogK := (continuousOn_const.mul hk).clog hks
  have hNorm : ContinuousOn (fun p => phaseConstant (k p) (F.b p)) U := by
    unfold phaseConstant
    exact ((continuousOn_const.mul hb).mul hLogK).cexp.inv₀ (fun _ _ => exp_ne_zero _)
  exact (hNorm.mul (hPhase.mul hA)).prodMk
    ((hNorm.mul (continuousOn_const.mul hk)).mul (hPhase.mul ((hSlope.mul hA).add hD)))

end
end ExtremalKerr.Radial.Endpoint.VolterraFamily
