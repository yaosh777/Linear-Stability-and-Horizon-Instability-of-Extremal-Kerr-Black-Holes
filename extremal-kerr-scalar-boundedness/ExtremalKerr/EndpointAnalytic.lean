import ExtremalKerr.EndpointAsymptotics
import ExtremalKerr.HolomorphicIntegral

/-!
# The Volterra fixed point is holomorphic in the radial coordinate

Nonnegative real translations preserve the open part of the integration
domain. The integrable majorant is common to all starting points, so
each Volterra iterate is holomorphic and the fixed point is their
uniform limit.
-/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set Filter MeasureTheory Metric
open scoped BoundedContinuousFunction Topology Classical

variable {s : ℝ} {b c lam : ℂ}

def openRegion (s : ℝ) : Set ℂ := {z | 0 < z.re ∧ s < ‖z‖}

theorem openRegion_open (s : ℝ) : IsOpen (openRegion s) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_norm)

theorem openRegion_subset (s : ℝ) : openRegion s ⊆ region s :=
  fun _ h => ⟨h.1.le,h.2.le⟩

theorem shift_open {z : ℂ} {t : ℝ} (hz : z ∈ openRegion s) (ht : 0 ≤ t) :
    shift z t ∈ openRegion s :=
  ⟨by rw [show (shift z t).re = z.re+t from shift_re z t]; linarith [hz.1],
    hz.2.trans_le (shift_lower hz.1.le ht).1⟩

def extended (f : Amplitude s) (z : ℂ) :=
  if hz : z ∈ region s then f ⟨z,hz⟩ else 0

theorem extended_apply (f : Amplitude s) (z : region s) : extended f z.val = f z :=
  dite_eq_left z.property

def extendedIntegrand (b c lam : ℂ) (f : Amplitude s) (z : ℂ) (p : ℝ × ℝ) :=
  if hz : z ∈ region s then integrand b c lam f ⟨z,hz⟩ p else 0

theorem hol_integrand {f : Amplitude s} (hf : DifferentiableOn ℂ (extended (s := s) f) (openRegion s))
    (p : ℝ × ℝ) :
    DifferentiableOn ℂ (fun z => extendedIntegrand b c lam f z p) (openRegion s) := by
  let innerShift (z : ℂ) := shift z (max 0 (p.1-s))
  let outerShift (z : ℂ) := shift (innerShift z) (max 0 p.2)
  have hi : Differentiable ℂ innerShift := by unfold innerShift shift; fun_prop
  have ho : Differentiable ℂ outerShift := by unfold outerShift innerShift shift; fun_prop
  have hi' : MapsTo innerShift (openRegion s) (openRegion s) :=
    fun _ hz => shift_open hz (le_max_left _ _)
  have ho' : MapsTo outerShift (openRegion s) (openRegion s) :=
    fun _ hz => shift_open (hi' hz) (le_max_left _ _)
  have hslit (z : ℂ) (hz : z ∈ openRegion s) : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz.1)
  have hlogi : DifferentiableOn ℂ (fun z => Complex.log (innerShift z)) (openRegion s) :=
    fun _ hz => ((hi _).clog (hslit _ (hi' hz))).differentiableWithinAt
  have hlogo : DifferentiableOn ℂ (fun z => Complex.log (outerShift z)) (openRegion s) :=
    fun _ hz => ((ho _).clog (hslit _ (ho' hz))).differentiableWithinAt
  have hR : DifferentiableOn ℂ
      (fun z => ratio b (innerShift z) (max 0 p.2)) (openRegion s) := by
    unfold ratio
    exact ((differentiableOn_const _).add ((differentiableOn_const _).mul (hlogo.sub hlogi))).cexp
  have hV : DifferentiableOn ℂ (fun z => residual I b c lam (outerShift z)) (openRegion s) := by
    have hn (z : ℂ) (hz : z ∈ openRegion s) := slitPlane_ne_zero (hslit _ (ho' hz))
    unfold residual
    exact (((differentiableOn_const _).div (ho.differentiableOn.pow 2) (fun z hz => pow_ne_zero _ (hn z hz))).add
      ((differentiableOn_const _).div (ho.differentiableOn.pow 3) (fun z hz => pow_ne_zero _ (hn z hz)))).add
      ((differentiableOn_const _).div (ho.differentiableOn.pow 4) (fun z hz => pow_ne_zero _ (hn z hz)))
  apply ((hR.mul hV).mul (hf.comp ho.differentiableOn ho')).congr
  intro z hz
  have hm := openRegion_subset s hz
  rw [extendedIntegrand,dite_eq_left hm]
  change _ = ratio b (innerShift z) _ * residual I b c lam (outerShift z) * extended f (outerShift z)
  rw [extended,dite_eq_left (openRegion_subset s (ho' hz))]
  rfl

theorem hol_operator (hs : 1 ≤ s) (hb : -1 ≤ b.im) {f : Amplitude s}
    (hf : DifferentiableOn ℂ (extended f) (openRegion s)) :
    DifferentiableOn ℂ (extended (op hs hb c lam f)) (openRegion s) := by
  have hm (z : ℂ) : AEStronglyMeasurable (extendedIntegrand b c lam f z) (rayMeasure s) := by
    by_cases hz : z ∈ region s
    · have he : extendedIntegrand b c lam f z = integrand b c lam f ⟨z,hz⟩ := by
        funext p
        exact dite_eq_left hz
      rw [he]
      exact (integrand_integrable hs hb f ⟨z,hz⟩).aestronglyMeasurable
    · have hz' : extendedIntegrand b c lam f z = fun _ => 0 := by
        funext p
        simp [extendedIntegrand,hz]
      rw [hz']
      exact aestronglyMeasurable_const
  have hbnd : ∀ᵐ p ∂rayMeasure s, p ∈ Ioi s ×ˢ Ioi (0:ℝ) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).2
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ h₁ =>
      (ae_restrict_mem measurableSet_Ioi).mono fun _ h₂ => ⟨h₁,h₂⟩
  have hd : DifferentiableOn ℂ (fun z => ∫ p, extendedIntegrand b c lam f z p ∂rayMeasure s)
      (openRegion s) := by
    apply differentiable_integral (openRegion_open s) hm
      ((major_integrable (one_pos.trans_le hs)).const_mul (integralCost b c lam * ‖f‖))
    filter_upwards [hbnd] with p hp
    refine ⟨hol_integrand hf p,?_⟩
    intro z hz
    have hreg := openRegion_subset s hz
    change ‖extendedIntegrand b c lam f z p‖ ≤ (integralCost b c lam * ‖f‖) * majorKernel p
    rw [extendedIntegrand,dite_eq_left hreg]
    exact integrand_bound hs hb f ⟨z,hreg⟩ hp.1.le hp.2.le
  apply hd.congr
  intro z hz
  have hreg := openRegion_subset s hz
  rw [extended,dite_eq_left hreg,op_apply]
  unfold solutionIntegral
  congr 1
  funext p
  rw [extendedIntegrand,dite_eq_left hreg]

theorem hol_fixed (hs : 1 ≤ s) (hb : -1 ≤ b.im) (hc : integralCost b c lam ≤ s)
    {f : Amplitude s} (hf : ∀ z, f z = 1 - solutionIntegral b c lam f z) :
    DifferentiableOn ℂ (extended f) (openRegion s) := by
  let step := iterate hs hb c lam
  have ht := iterate_contraction hs hb hc
  have hfix : Function.IsFixedPt step f := by
    ext1 z
    exact (hf z).symm
  have hconv := ht.tendsto_iterate_fixedPoint (0 : Amplitude s)
  rw [← ht.fixedPoint_unique hfix] at hconv
  let g (n : ℕ) : ℂ → ℂ := extended (step^[n] (0 : Amplitude s))
  have hu : TendstoUniformlyOn g (extended f) atTop (openRegion s) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hconv) ε hε] with n hn z hz
    have hreg : z ∈ region s := openRegion_subset s hz
    rw [dist_comm]
    change dist (extended (step^[n] (0 : Amplitude s)) z) (extended f z) < ε
    rw [extended,dite_eq_left hreg,extended,dite_eq_left hreg]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨z,hreg⟩).trans_lt hn
  apply hu.tendstoLocallyUniformlyOn.differentiableOn _ (openRegion_open s)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero =>
    apply (differentiableOn_const (0:ℂ)).congr
    intro z hz
    have hreg := openRegion_subset s hz
    change extended (0 : Amplitude s) z = 0
    rw [extended,dite_eq_left hreg]
    rfl
  | succ n ih =>
    have hd := (differentiableOn_const (1:ℂ)).sub (hol_operator (c := c) (lam := lam) hs hb ih)
    apply hd.congr
    intro z hz
    have hreg := openRegion_subset s hz
    change extended (step^[n.succ] (0 : Amplitude s)) z =
      1 - extended (op hs hb c lam (step^[n] (0 : Amplitude s))) z
    rw [Function.iterate_succ_apply',extended,dite_eq_left hreg,extended,dite_eq_left hreg]
    rfl

end
end ExtremalKerr.Radial.Endpoint
