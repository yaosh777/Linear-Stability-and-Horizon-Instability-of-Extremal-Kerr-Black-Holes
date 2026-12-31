import ExtremalKerr.StationaryPointwiseEnergy
import ExtremalKerr.StationaryContractingRadialCutoff

/-! Local uniqueness for the stationary system in a contracting radial strip. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff Topology

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [DecidableEq ι] in
private theorem matrixPair_add_right (A : Matrix ι ι ℝ) (u v w : ι → ℝ) :
    matrixPair A u (v+w) = matrixPair A u v+matrixPair A u w := by
  simp only [matrixPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] [DecidableEq J] in
private theorem spatialPair_weight (c : StationarySymmetricSystem E ι J)
    {u : E → ι → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (fun x => u x i))
    {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (x : E) :
    c.spatialPair (fun y => q y • u y) (fun y => q y • u y) x =
      q x*q x*c.spatialPair u u x -
        q x*∑ a, directional (c.direction a) q x * matrixPair (c.flux a x) (u x) (u x) := by
  have hD (a : J) :
      (fun i => directional (c.direction a) (fun y => (q y • u y) i) x) =
        q x • (fun i => directional (c.direction a) (fun y => u y i) x) +
          directional (c.direction a) q x • u x := by
    funext i
    change directional (c.direction a) (fun y => q y*u y i) x =
      q x*directional (c.direction a) (fun y => u y i) x + directional (c.direction a) q x*u x i
    rw [directional_mul _ (hq.differentiable (by simp) x) ((hu i).differentiable (by simp) x)]
    exact add_comm _ _
  simp_rw [spatialPair,hD,matrixPair_add_right,matrixPair_smul,Finset.sum_add_distrib,
    mul_sub,Finset.mul_sum,mul_assoc]
  ring

private theorem continuous_contractingRadialCutoff_timeDerivative (R v : ℝ) :
    Continuous (fun z : ℝ × ℝ => deriv (fun s => contractingRadialCutoff R v s z.2) z.1) := by
  let g (z : ℝ × ℝ) := contractingRadialCutoff R v z.1 z.2
  have hg : ContDiff ℝ ∞ g := contractingRadialCutoff_smooth R v
  have h (z : ℝ × ℝ) :
      deriv (fun s => contractingRadialCutoff R v s z.2) z.1 = fderiv ℝ g z (1,0) := by
    have hpair : HasDerivAt (fun s : ℝ => (s,z.2)) (1,0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact ((hg.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hpair).deriv
  simp_rw [h]
  exact (ContinuousLinearMap.apply ℝ ℝ (1,0)).continuous.comp (hg.continuous_fderiv (by simp))

include μ in
/-- A zero initial state on a radial strip stays zero on its contraction at
speed `v`, provided the equation holds in the strip and the radial quadratic
flux there is bounded by `v` times the mass density. -/
theorem zero_on_contracting_radialStrip (c : StationarySymmetricSystem E ι J)
    (r : E →L[ℝ] ℝ) (a₀ : J) (hr : ∀ a, r (c.direction a) = if a = a₀ then 1 else 0)
    {R v T : ℝ} (hv : 0 ≤ v) (hT : 0 ≤ T) {Q : Set E} (hQ : IsCompact Q)
    {u du : ℝ × E → ι → ℝ}
    (hInit : ∀ x, |r x| < R → u (0,x) = 0)
    (hU : ∀ i, ContinuousOn (fun z => u z i) (Icc 0 T ×ˢ univ))
    (hDu : ∀ i, ContinuousOn (fun z => du z i) (Icc 0 T ×ˢ univ))
    (hD : ∀ t ∈ Ioo 0 T, ∀ x i, HasDerivAt (fun s => u (s,x) i) (du (t,x) i) t)
    (hSmooth : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ ∞ (fun x => u (t,x) i))
    (hSupp : ∀ t ∈ Icc 0 T, ∀ x ∉ Q, u (t,x) = 0)
    (hEq : ∀ t ∈ Icc 0 T, ∀ x, |r x| < R → c.mass x *ᵥ du (t,x) =
      c.unitMassSystem.normalizedSpatialAction (fun y => u (t,y)) x)
    (hFlux : ∀ x, |r x| < R → ∀ w : ι → ℝ,
      |matrixPair (c.flux a₀ x) w w| ≤ v*matrixPair (c.mass x) w w) :
    ∀ t ∈ Icc 0 T, ∀ x, |r x| < R-v*t → u (t,x) = 0 := by
  let q (z : ℝ × E) := contractingRadialCutoff R v z.1 (r z.2)
  let qt (z : ℝ × E) := deriv (fun s => contractingRadialCutoff R v s (r z.2)) z.1
  let qr (z : ℝ × E) := deriv (contractingRadialCutoff R v z.1) (r z.2)
  let w (z : ℝ × E) := q z • u z
  let dw (z : ℝ × E) := qt z • u z + q z • du z
  have hq : ContDiff ℝ ∞ q := (contractingRadialCutoff_smooth R v).comp
    (contDiff_fst.prodMk (r.contDiff.comp contDiff_snd))
  have hqt : Continuous qt := (continuous_contractingRadialCutoff_timeDerivative R v).comp
    (continuous_fst.prodMk (r.continuous.comp continuous_snd))
  have hqc (t : ℝ) : ContDiff ℝ ∞ (fun x => q (t,x)) :=
    hq.comp (contDiff_const.prodMk contDiff_id)
  have hqd (t : ℝ) (x : E) (a : J) :
      directional (c.direction a) (fun y => q (t,y)) x = qr (t,x)*(if a = a₀ then 1 else 0) := by
    have hsl : ContDiff ℝ ∞ (contractingRadialCutoff R v t) :=
      (contractingRadialCutoff_smooth R v).comp (contDiff_const.prodMk contDiff_id)
    have hh := ((hsl.differentiable (by simp) (r x)).hasFDerivAt.comp x r.hasFDerivAt).fderiv
    have hd : fderiv ℝ (fun y => q (t,y)) x = (fderiv ℝ (contractingRadialCutoff R v t) (r x)).comp r := hh
    unfold directional
    rw [hd]
    change fderiv ℝ (contractingRadialCutoff R v t) (r x) (r (c.direction a)) = _
    rw [fderiv_eq_deriv_mul,hr]
  have hw₀ (x : E) : w (0,x) = 0 := by
    by_cases h : |r x| < R
    · simp [w,hInit x h]
    · have hq₀ : q (0,x) = 0 := contractingRadialCutoff_zero_of_le_abs (by
        simpa only [mul_zero,sub_zero] using le_of_not_gt h)
      simp [w,hq₀]
  have hwC (i : ι) : ContinuousOn (fun z => w z i) (Icc 0 T ×ˢ univ) :=
    hq.continuous.continuousOn.mul (hU i)
  have hdwC (i : ι) : ContinuousOn (fun z => dw z i) (Icc 0 T ×ˢ univ) :=
    (hqt.continuousOn.mul (hU i)).add (hq.continuous.continuousOn.mul (hDu i))
  have hwS (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) : ContDiff ℝ ∞ (fun x => w (t,x) i) :=
    (hqc t).mul (hSmooth t ht i)
  have hwD (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) (i : ι) :
      HasDerivAt (fun s => w (s,x) i) (dw (t,x) i) t := by
    have hq' : ContDiff ℝ ∞ (fun s => q (s,x)) :=
      hq.comp (contDiff_id.prodMk contDiff_const)
    exact ((hq'.differentiable (by simp) t).hasDerivAt).mul (hD t ht x i)
  have hwSupp (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) (hx : x ∉ Q) : w (t,x) = 0 := by
    simp [w,hSupp t ht x hx]
  have hWork (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
      matrixPair (c.mass x) (w (t,x)) (dw (t,x)) ≤
        c.spatialPair (fun y => w (t,y)) (fun y => w (t,y)) x := by
    have hW : matrixPair (c.mass x) (w (t,x)) (dw (t,x)) =
        q (t,x)*qt (t,x)*matrixPair (c.mass x) (u (t,x)) (u (t,x)) +
          q (t,x)*q (t,x)*matrixPair (c.mass x) (u (t,x)) (du (t,x)) := by
      simp only [w,dw,matrixPair_add_right,matrixPair_smul]
    have hS := spatialPair_weight c (hSmooth t ht) (hqc t) x
    change c.spatialPair (fun y => w (t,y)) (fun y => w (t,y)) x =
      q (t,x)*q (t,x)*c.spatialPair (fun y => u (t,y)) (fun y => u (t,y)) x -
        q (t,x)*∑ a, directional (c.direction a) (fun y => q (t,y)) x *
          matrixPair (c.flux a x) (u (t,x)) (u (t,x)) at hS
    rw [hW,hS]
    by_cases h₀ : q (t,x) = 0
    · simp [h₀]
    have hpos : 0 < q (t,x) :=
      (contractingRadialCutoff_nonnegative R v t (r x)).lt_of_ne (Ne.symm h₀)
    have hf : |r x| < R := ((contractingRadialCutoff_positive_iff R v t (r x)).mp hpos).trans_le
      (sub_le_self _ (mul_nonneg hv ht.1))
    have hE : 0 ≤ matrixPair (c.mass x) (u (t,x)) (u (t,x)) := by
      by_cases hu : u (t,x) = 0
      · simp [hu,matrixPair]
      · exact (c.mass_pos x _ hu).le
    have hSource := contractingRadialCutoff_work_nonpos R hv hE (hFlux x hf (u (t,x))) t (r x)
    change q (t,x)*(qt (t,x)*matrixPair (c.mass x) (u (t,x)) (u (t,x)) +
      qr (t,x)*matrixPair (c.flux a₀ x) (u (t,x)) (u (t,x))) ≤ 0 at hSource
    have hSum : (∑ a, directional (c.direction a) (fun y => q (t,y)) x *
        matrixPair (c.flux a x) (u (t,x)) (u (t,x))) =
        qr (t,x)*matrixPair (c.flux a₀ x) (u (t,x)) (u (t,x)) := by
      rw [Finset.sum_eq_single a₀]
      · simp [hqd]
      · intro a _ ha
        simp [hqd,ha]
      · simp
    rw [hSum,matrixPair_time_eq_spatialPair c (hEq t ht x hf)]
    linarith only [show q (t,x)*qt (t,x)*matrixPair (c.mass x) (u (t,x)) (u (t,x)) +
      q (t,x)*qr (t,x)*matrixPair (c.flux a₀ x) (u (t,x)) (u (t,x)) ≤ 0 by
        convert hSource using 1
        ring]
  have hInt (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) :
      HasCompactSupport (fun x => w (t,x) i) :=
    hQ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by_contra fun h => hx (congrFun (hwSupp t ht x h) i)) hQ.isClosed)
  have hPower (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ x, matrixPair (c.mass x) (w (t,x)) (dw (t,x)) ∂μ) ≤
        ∫ x, c.spatialPair (fun y => w (t,y)) (fun y => w (t,y)) x ∂μ := by
    have hCD (i : ι) : Continuous (fun x => dw (t,x) i) :=
      continuousOn_univ.mp ((hdwC i).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht,mem_univ x⟩))
    have hL : Integrable (fun x => matrixPair (c.mass x) (w (t,x)) (dw (t,x))) μ := by
      unfold matrixPair
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (((hwS t ht i).continuous.mul (c.mass_smooth i j).continuous).mul (hCD j)).integrable_of_hasCompactSupport
          (hInt t ht i).mul_right.mul_right
    exact integral_mono hL (c.spatialPair_integrable μ (hwS t ht) (hwS t ht) (hInt t ht)) (hWork t ht)
  have hz := c.zero_of_pointwise_power_le μ hQ hT hw₀ hwC hdwC hwD hwS hwSupp hPower
  intro t ht x hx
  have h := hz t ht x
  have hqpos := (contractingRadialCutoff_positive_iff R v t (r x)).mpr hx
  exact (smul_eq_zero.mp h).resolve_left hqpos.ne'

end
end ExtremalKerr.StationarySymmetricSystem
