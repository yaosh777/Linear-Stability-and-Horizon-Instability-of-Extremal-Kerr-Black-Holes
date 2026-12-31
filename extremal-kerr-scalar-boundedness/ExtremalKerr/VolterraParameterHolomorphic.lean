import ExtremalKerr.VolterraParameter

/-! Holomorphy in the frequency and separation parameters on a common Volterra tail. -/

namespace ExtremalKerr.Radial.Endpoint.VolterraFamily
noncomputable section
open Complex Set Filter MeasureTheory Metric
open scoped BoundedContinuousFunction Topology Classical

section Parameters
variable {X : Type*} {S : Set X} {s : ℝ} (F : VolterraFamily S s)

def rayAt (f : S → Amplitude s) (z : X → ℂ) (p : X) (a : ℝ × ℝ) :=
  if hp : p ∈ S then
    if hz : z p ∈ region s then integrand (F.b p) (F.c p) (F.lam p) (f ⟨p,hp⟩) ⟨z p,hz⟩ a
    else 0
  else 0

def tailAt (f : S → Amplitude s) (z : X → ℂ) (p : X) (a : ℝ) :=
  if hp : p ∈ S then
    if hz : z p ∈ region s then tailIntegrand (F.b p) (F.c p) (F.lam p) (f ⟨p,hp⟩) ⟨z p,hz⟩ a
    else 0
  else 0

end Parameters

variable {S U : Set ℂ} {s : ℝ} (F : VolterraFamily S s)

/-- The same holomorphic kernel occurs in both Volterra integrals. -/
theorem path_kernel_hol (hb : DifferentiableOn ℂ F.b U)
    (hc : DifferentiableOn ℂ F.c U) (hl : DifferentiableOn ℂ F.lam U)
    {z : ℂ → ℂ} (hZ : DifferentiableOn ℂ z U) (hz : MapsTo z U (openRegion s))
    {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun p => ratio (F.b p) (z p) t *
      residual I (F.b p) (F.c p) (F.lam p) (shift (z p) t)) U := by
  let w := fun p => shift (z p) t
  have hw : DifferentiableOn ℂ w U := hZ.add_const _
  have hw' : MapsTo w U (openRegion s) := fun p hp => shift_open (hz hp) ht
  have slit {w : ℂ} (hw : w ∈ openRegion s) : w ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl hw.1)
  have hlogz : DifferentiableOn ℂ (fun p => Complex.log (z p)) U :=
    fun p hp => (hZ p hp).clog (slit (hz hp))
  have hlogw : DifferentiableOn ℂ (fun p => Complex.log (w p)) U :=
    fun p hp => (hw p hp).clog (slit (hw' hp))
  have hR : DifferentiableOn ℂ (fun p => ratio (F.b p) (z p) t) U := by
    unfold ratio
    exact ((differentiableOn_const _).add (((differentiableOn_const _).mul hb).mul (hlogw.sub hlogz))).cexp
  have hV : DifferentiableOn ℂ (fun p => residual I (F.b p) (F.c p) (F.lam p) (w p)) U := by
    have hn p hp : w p ≠ 0 := slitPlane_ne_zero (slit (hw' hp))
    unfold residual
    exact (((((differentiableOn_const _).mul hc).sub hl).sub ((differentiableOn_const _).mul hb)).div
      (hw.pow 2) (fun p hp => pow_ne_zero _ (hn p hp))).add
      ((((differentiableOn_const _).mul hb).mul hc).div (hw.pow 3) (fun p hp => pow_ne_zero _ (hn p hp))) |>.add
      ((hc.pow 2).div (hw.pow 4) (fun p hp => pow_ne_zero _ (hn p hp)))
  exact hR.mul hV

theorem ray_integral_hol {f : S → Amplitude s} (hUS : U ⊆ S) (hU : IsOpen U)
    (hb : DifferentiableOn ℂ F.b U) (hc : DifferentiableOn ℂ F.c U)
    (hl : DifferentiableOn ℂ F.lam U)
    (hf : ∀ z : ℂ → ℂ, DifferentiableOn ℂ z U → MapsTo z U (openRegion s) →
      DifferentiableOn ℂ (evaluate f z) U)
    {B : ℝ} (hB : ∀ p : S, 0 ≤ B ∧ ‖f p‖ ≤ B)
    {z : ℂ → ℂ} (hZ : DifferentiableOn ℂ z U) (hz : MapsTo z U (openRegion s)) :
    DifferentiableOn ℂ (fun p => ∫ a, F.rayAt f z p a ∂rayMeasure s) U := by
  have hm p : AEStronglyMeasurable (F.rayAt f z p) (rayMeasure s) := by
    by_cases hp : p ∈ S
    · by_cases hreg : z p ∈ region s
      · have he : F.rayAt f z p = integrand (F.b p) (F.c p) (F.lam p) (f ⟨p,hp⟩) ⟨z p,hreg⟩ := by
          funext a; rw [rayAt,dite_eq_left hp,dite_eq_left hreg]
        rw [he]
        exact (integrand_integrable F.cutoff (F.damping p hp) (f ⟨p,hp⟩) ⟨z p,hreg⟩).aestronglyMeasurable
      · rw [show F.rayAt f z p = fun _ => 0 by funext a; simp only [rayAt,dite_eq_left hp,dite_eq_right hreg]]
        exact aestronglyMeasurable_const
    · rw [show F.rayAt f z p = fun _ => 0 by funext a; simp only [rayAt,dite_eq_right hp]]
      exact aestronglyMeasurable_const
  apply differentiable_integral hU hm ((major_integrable (one_pos.trans_le F.cutoff)).const_mul (s*B))
  have hdom : ∀ᵐ a ∂rayMeasure s, a ∈ Ioi s ×ˢ Ioi (0:ℝ) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).2
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ h₁ =>
      (ae_restrict_mem measurableSet_Ioi).mono fun _ h₂ => ⟨h₁,h₂⟩
  filter_upwards [hdom] with a ha
  constructor
  · let q := fun p => shift (z p) (max 0 (a.1-s))
    let w := fun p => shift (q p) (max 0 a.2)
    have hq : DifferentiableOn ℂ q U := hZ.add_const _
    have hq' : MapsTo q U (openRegion s) := fun p hp => shift_open (hz hp) (le_max_left _ _)
    have hw : DifferentiableOn ℂ w U := hq.add_const _
    have hw' : MapsTo w U (openRegion s) := fun p hp => shift_open (hq' hp) (le_max_left _ _)
    apply ((F.path_kernel_hol hb hc hl hq hq' (le_max_left 0 a.2)).mul (hf w hw hw')).congr
    intro p hp
    have hS := hUS hp
    have hr := openRegion_subset s (hz hp)
    have hwr := openRegion_subset s (hw' hp)
    rw [rayAt,dite_eq_left hS,dite_eq_left hr,Pi.mul_apply,evaluate_at hS hwr]
    rfl
  · intro p hp
    let hS := hUS hp
    let hr := openRegion_subset s (hz hp)
    rw [rayAt,dite_eq_left hS,dite_eq_left hr]
    have he := integrand_bound (c := F.c p) (lam := F.lam p)
      F.cutoff (F.damping p hS) (f ⟨p,hS⟩) ⟨z p,hr⟩ ha.1.le ha.2.le
    have hu := mul_le_mul (F.cost p hS) (hB ⟨p,hS⟩).2 (norm_nonneg _) (zero_le_one.trans F.cutoff)
    exact he.trans (mul_le_mul_of_nonneg_right hu (by exact mul_nonneg (Real.rpow_nonneg ((zero_le_one.trans F.cutoff).trans ha.1.le) _) (Real.exp_pos _).le))

theorem approximant_hol (hUS : U ⊆ S) (hU : IsOpen U)
    (hb : DifferentiableOn ℂ F.b U) (hc : DifferentiableOn ℂ F.c U) (hl : DifferentiableOn ℂ F.lam U) :
    ∀ n (z : ℂ → ℂ), DifferentiableOn ℂ z U → MapsTo z U (openRegion s) →
      DifferentiableOn ℂ (evaluate (F.approximant n) z) U := by
  intro n
  induction n with
  | zero =>
    intro z _ hz
    apply (differentiableOn_const (0:ℂ)).congr
    intro p hp
    rw [evaluate_at (hUS hp) (openRegion_subset s (hz hp))]
    simp [approximant]
  | succ n ih =>
    intro z hZ hz
    have h := F.ray_integral_hol hUS hU hb hc hl ih
      (fun p => ⟨by norm_num,F.approximant_norm_le p n⟩) hZ hz
    apply ((differentiableOn_const (1:ℂ)).sub h).congr
    intro p hp
    have hS := hUS hp
    have hr := openRegion_subset s (hz hp)
    rw [evaluate_at hS hr,F.approximant_succ]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun a => by rw [rayAt,dite_eq_left hS,dite_eq_left hr]

theorem amplitude_hol (hUS : U ⊆ S) (hU : IsOpen U)
    (hb : DifferentiableOn ℂ F.b U) (hc : DifferentiableOn ℂ F.c U) (hl : DifferentiableOn ℂ F.lam U)
    {z : ℂ → ℂ} (hZ : DifferentiableOn ℂ z U) (hz : MapsTo z U (openRegion s)) :
    DifferentiableOn ℂ (evaluate F.amplitude z) U := by
  have ht := F.evaluate_converges hUS (fun p hp => openRegion_subset s (hz hp))
  exact ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => F.approximant_hol hUS hU hb hc hl n z hZ hz) hU

theorem amplitude_tail_hol (hUS : U ⊆ S) (hU : IsOpen U)
    (hb : DifferentiableOn ℂ F.b U) (hc : DifferentiableOn ℂ F.c U) (hl : DifferentiableOn ℂ F.lam U)
    {z : ℂ → ℂ} (hZ : DifferentiableOn ℂ z U) (hz : MapsTo z U (openRegion s)) :
    DifferentiableOn ℂ (fun p => ∫ t in Ioi (0:ℝ), F.tailAt F.amplitude z p t) U := by
  let B := (s:ℝ)/s^2
  have hdom := (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul B
  have hm p : AEStronglyMeasurable (F.tailAt F.amplitude z p) (volume.restrict (Ioi (0:ℝ))) := by
    by_cases hp : p ∈ S
    · by_cases hreg : z p ∈ region s
      · have he : F.tailAt F.amplitude z p = tailIntegrand (F.b p) (F.c p) (F.lam p)
            (F.amplitude ⟨p,hp⟩) ⟨z p,hreg⟩ := by
          funext a; rw [tailAt,dite_eq_left hp,dite_eq_left hreg]
        rw [he]
        exact (tail_integrable F.cutoff (F.damping p hp) (F.amplitude ⟨p,hp⟩) ⟨z p,hreg⟩).aestronglyMeasurable
      · rw [show F.tailAt F.amplitude z p = fun _ => 0 by funext a; simp only [tailAt,dite_eq_left hp,dite_eq_right hreg]]
        exact aestronglyMeasurable_const
    · rw [show F.tailAt F.amplitude z p = fun _ => 0 by funext a; simp only [tailAt,dite_eq_right hp]]
      exact aestronglyMeasurable_const
  apply differentiable_integral hU hm hdom
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  constructor
  · let w := fun p => shift (z p) (max 0 t)
    have hw : DifferentiableOn ℂ w U := hZ.add_const _
    have hw' : MapsTo w U (openRegion s) := fun p hp => shift_open (hz hp) (le_max_left _ _)
    apply ((F.path_kernel_hol hb hc hl hZ hz (le_max_left 0 t)).mul
      (F.amplitude_hol hUS hU hb hc hl hw hw')).congr
    intro p hp
    have hS := hUS hp
    have hr := openRegion_subset s (hz hp)
    have hwr := openRegion_subset s (hw' hp)
    rw [tailAt,dite_eq_left hS,dite_eq_left hr,Pi.mul_apply,evaluate_at hS hwr]
    rfl
  · intro p hp
    let hS := hUS hp
    let hr := openRegion_subset s (hz hp)
    rw [tailAt,dite_eq_left hS,dite_eq_left hr]
    have h := tailIntegrand_bound F.cutoff (F.damping p hS) (F.amplitude ⟨p,hS⟩) ⟨z p,hr⟩
      (c := F.c p) (lam := F.lam p) ht.le
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have hK : tailCost (F.b p) (F.c p) (F.lam p) (F.amplitude ⟨p,hS⟩) ≤ s := by
      have hC := F.cost p hS
      unfold integralCost at hC
      unfold tailCost
      have hP : 0 ≤ ratioBound (F.b p)*residualBound I (F.b p) (F.c p) (F.lam p) := by
        unfold ratioBound residualBound; positivity
      linarith [mul_le_mul_of_nonneg_left (F.amplitude_norm_le ⟨p,hS⟩) hP]
    exact div_le_div_of_nonneg_right hK (sq_nonneg _) |>.trans
      (div_le_div_of_nonneg_left (by linarith [F.cutoff]) (sq_pos_of_pos (by linarith [F.cutoff]))
        (pow_le_pow_left₀ (by linarith [F.cutoff]) hr.2 2))

end
end ExtremalKerr.Radial.Endpoint.VolterraFamily
