import ExtremalKerr.EntireParameter

/-! Continuous dependence of the entire radial initial-value solution on the coefficients. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Metric MeasureTheory
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

theorem term_parameter_continuous {U : Set X}
    {q : X → ℂ → ℂ} {u : X → State} {o : ℂ} {R C B : ℝ}
    (hC : 1 ≤ C) (hq : ∀ p, Differentiable ℂ (q p))
    (hBound : ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hu : ContinuousOn u U) (huB : ∀ p ∈ U, ‖u p‖ ≤ B)
    (hPath : ∀ Z : X → ℂ, ContinuousOn Z U → MapsTo Z U (closedBall o R) →
      ContinuousOn (fun p => q p (Z p)) U) :
    ∀ n (Z : X → ℂ), ContinuousOn Z U → MapsTo Z U (closedBall o R) →
      ContinuousOn (fun p => term (q p) o (u p) n (Z p)) U := by
  intro n
  induction n with
  | zero => exact fun Z _ _ => hu
  | succ n ih =>
    intro Z hZ hZR
    let V := fun (p : X) (t : ℝ) => segment o (Z p) t
    let g := fun (p : X) (t : ℝ) => (Z p-o) • rhs (q p) (V p t) (term (q p) o (u p) n (V p t))
    have hmeas (p : X) : AEStronglyMeasurable (g p) (volume.restrict (Ioc (0:ℝ) 1)) := by
      have hf := (rhs_hol (hq p) (term_hol (hq p) o (u p) n)).continuous
      have hc : Continuous (V p) := continuous_iff_continuousAt.mpr fun t =>
        (segment_deriv o (Z p) t).continuousAt
      exact ((hf.comp hc).const_smul (Z p-o)).aestronglyMeasurable
    have hg (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
        ContinuousOn (fun p => g p t) U ∧ ∀ p ∈ U, ‖g p t‖ ≤ R*C*(B*C^n*R^n/(n.factorial:ℝ)) := by
      have hV : ContinuousOn (fun p => V p t) U :=
        (continuousOn_const.mul (hZ.sub continuousOn_const)).const_add o
      have hVR : MapsTo (fun p => V p t) U (closedBall o R) := by
        intro p hp
        have hz := mem_closedBall_iff_norm.mp (hZR hp)
        exact mem_closedBall_iff_norm.mpr (by
          change ‖segment o (Z p) t-o‖ ≤ R
          rw [segment_norm _ _ ht.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz)
      constructor
      · have hterm := ih (fun p => V p t) hV hVR
        have hrhs : ContinuousOn (fun p => rhs (q p) (V p t) (term (q p) o (u p) n (V p t))) U :=
          hterm.snd.prodMk ((hPath _ hV hVR).neg.mul hterm.fst)
        exact (hZ.sub continuousOn_const).smul hrhs
      · intro p hp
        have hz := mem_closedBall_iff_norm.mp (hZR hp)
        have hR : 0 ≤ R := (norm_nonneg _).trans hz
        have hC₀ : 0 ≤ C := zero_le_one.trans hC
        have hB : 0 ≤ B := (norm_nonneg _).trans (huB p hp)
        have hterm := term_estimate o (u p) hC (hBound p hp) n _ (hVR hp)
        have hnorm := mem_closedBall_iff_norm.mp (hVR hp)
        have hterm' : ‖term (q p) o (u p) n (V p t)‖ ≤ B*C^n*R^n/(n.factorial:ℝ) := by
          apply hterm.trans
          gcongr
          · exact huB p hp
        dsimp only [g]
        rw [norm_smul,mul_assoc]
        exact mul_le_mul hz ((rhs_bound hC (hBound p hp _ (hVR hp)) _).trans
          (mul_le_mul_of_nonneg_left hterm' hC₀)) (norm_nonneg _) hR
    have hI : ContinuousOn (fun p => ∫ t in Ioc (0:ℝ) 1, g p t) U := by
      have hmem : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), t ∈ Ioc (0:ℝ) 1 :=
        ae_restrict_mem measurableSet_Ioc
      exact continuousOn_of_dominated (fun p _ => hmeas p)
        (fun p hp => hmem.mono fun t ht => (hg t ht).2 p hp)
        (integrable_const _) (hmem.mono fun t ht => (hg t ht).1)
    simpa only [term,primitive,intervalIntegral.integral_of_le zero_le_one,g,V] using hI

theorem sumTerms_along_continuous {U : Set X}
    {q : X → ℂ → ℂ} {u : X → State} {o : ℂ} {R C B : ℝ}
    (hC : 1 ≤ C) (hq : ∀ p, Differentiable ℂ (q p))
    (hBound : ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hu : ContinuousOn u U) (huB : ∀ p ∈ U, ‖u p‖ ≤ B)
    (hPath : ∀ Z : X → ℂ, ContinuousOn Z U → MapsTo Z U (closedBall o R) →
      ContinuousOn (fun p => q p (Z p)) U)
    {Y : X → ℂ} (hY : ContinuousOn Y U) (hYR : MapsTo Y U (closedBall o R)) :
    ContinuousOn (fun p => sumTerms (q p) o (u p) (Y p)) U := by
  have hsum := (Real.summable_pow_div_factorial (C*R)).mul_left B
  have hdom (n : ℕ) (p : X) (hp : p ∈ U) :
      ‖term (q p) o (u p) n (Y p)‖ ≤ B*((C*R)^n/(n.factorial:ℝ)) := by
    have hYp := mem_closedBall_iff_norm.mp (hYR hp)
    have hC₀ := zero_le_one.trans hC
    have hB₀ := (norm_nonneg _).trans (huB p hp)
    apply (term_estimate o (u p) hC (hBound p hp) n _ (hYR hp)).trans
    rw [← mul_div_assoc, mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := mul_le_mul_of_nonneg_right (huB p hp) (pow_nonneg hC₀ n)
    simpa only [mul_assoc] using
      (mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) hYp n) (by positivity) (by positivity))
  have hFin := (HasSumUniformlyOn.of_norm_le_summable hsum hdom).tendstoUniformlyOn
  have hconv : TendstoUniformlyOn
      (fun n p => partialSum (q p) o (u p) n (Y p)) (fun p => sumTerms (q p) o (u p) (Y p)) atTop U := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [tendsto_finset_range.eventually (Metric.tendstoUniformlyOn_iff.mp hFin ε hε)] with n hn p hp
    exact hn p hp
  have hh (n : ℕ) : ContinuousOn (fun p => partialSum (q p) o (u p) n (Y p)) U := by
    unfold partialSum
    exact continuousOn_finsetSum (Finset.range n) (fun k _ => term_parameter_continuous hC hq hBound hu huB hPath
      k Y hY hYR)
  exact hconv.continuousOn (Eventually.of_forall hh).frequently

theorem sumTerms_parameter_continuous {U : Set X}
    {q : X → ℂ → ℂ} {u : X → State} {o : ℂ} {R C B : ℝ}
    (hC : 1 ≤ C) (hq : ∀ p, Differentiable ℂ (q p))
    (hBound : ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hu : ContinuousOn u U) (huB : ∀ p ∈ U, ‖u p‖ ≤ B)
    (hPath : ∀ Z : X → ℂ, ContinuousOn Z U → MapsTo Z U (closedBall o R) →
      ContinuousOn (fun p => q p (Z p)) U)
    {Y : ℂ} (hY : Y ∈ closedBall o R) :
    ContinuousOn (fun p => sumTerms (q p) o (u p) Y) U :=
  sumTerms_along_continuous hC hq hBound hu huB hPath continuousOn_const (fun _ _ => hY)

end
end ExtremalKerr.Radial.Entire
