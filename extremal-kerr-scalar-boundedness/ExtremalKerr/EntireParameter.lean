import ExtremalKerr.EntireEquation
import ExtremalKerr.HolomorphicIntegral

/-! Holomorphic dependence of the entire radial initial-value solution on the coefficients. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Metric MeasureTheory
open scoped Topology

theorem term_parameter_hol {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ → ℂ → ℂ} {u : ℂ → State} {o : ℂ} {R C B : ℝ}
    (hC : 1 ≤ C) (hq : ∀ p, Differentiable ℂ (q p))
    (hBound : ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hu : DifferentiableOn ℂ u U) (huB : ∀ p ∈ U, ‖u p‖ ≤ B)
    (hPath : ∀ Z : ℂ → ℂ, DifferentiableOn ℂ Z U → MapsTo Z U (closedBall o R) →
      DifferentiableOn ℂ (fun p => q p (Z p)) U) :
    ∀ n (Z : ℂ → ℂ), DifferentiableOn ℂ Z U → MapsTo Z U (closedBall o R) →
      DifferentiableOn ℂ (fun p => term (q p) o (u p) n (Z p)) U := by
  intro n
  induction n with
  | zero => exact fun Z _ _ => hu
  | succ n ih =>
    intro Z hZ hZR
    let V := fun (p : ℂ) (t : ℝ) => segment o (Z p) t
    let g := fun (p : ℂ) (t : ℝ) => (Z p-o) • rhs (q p) (V p t) (term (q p) o (u p) n (V p t))
    have hmeas (p : ℂ) : AEStronglyMeasurable (g p) (volume.restrict (Ioc (0:ℝ) 1)) := by
      have hf := (rhs_hol (hq p) (term_hol (hq p) o (u p) n)).continuous
      have hc : Continuous (V p) := continuous_iff_continuousAt.mpr fun t =>
        (segment_deriv o (Z p) t).continuousAt
      exact ((hf.comp hc).const_smul (Z p-o)).aestronglyMeasurable
    have hg (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
        DifferentiableOn ℂ (fun p => g p t) U ∧ ∀ p ∈ U, ‖g p t‖ ≤ R*C*(B*C^n*R^n/(n.factorial:ℝ)) := by
      have hV : DifferentiableOn ℂ (fun p => V p t) U :=
        (((hZ.sub_const o).const_mul (t:ℂ)).const_add o)
      have hVR : MapsTo (fun p => V p t) U (closedBall o R) := by
        intro p hp
        have hz := mem_closedBall_iff_norm.mp (hZR hp)
        exact mem_closedBall_iff_norm.mpr (by
          change ‖segment o (Z p) t-o‖ ≤ R
          rw [segment_norm _ _ ht.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz)
      constructor
      · have hterm := ih (fun p => V p t) hV hVR
        have hrhs : DifferentiableOn ℂ (fun p => rhs (q p) (V p t) (term (q p) o (u p) n (V p t))) U :=
          hterm.snd.prodMk ((hPath _ hV hVR).neg.mul hterm.fst)
        exact (hZ.sub_const o).smul hrhs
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
    have hI : DifferentiableOn ℂ (fun p => ∫ t in Ioc (0:ℝ) 1, g p t) U := by
      apply Endpoint.differentiable_integral hU hmeas (integrable_const _)
      exact (ae_restrict_mem measurableSet_Ioc).mono hg
    simpa only [term,primitive,intervalIntegral.integral_of_le zero_le_one,g,V] using hI

theorem sumTerms_parameter_hol_along {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ → ℂ → ℂ} {u : ℂ → State} {o : ℂ} {R C B : ℝ}
    (hC : 1 ≤ C) (hq : ∀ p, Differentiable ℂ (q p))
    (hBound : ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hu : DifferentiableOn ℂ u U) (huB : ∀ p ∈ U, ‖u p‖ ≤ B)
    (hPath : ∀ Z : ℂ → ℂ, DifferentiableOn ℂ Z U → MapsTo Z U (closedBall o R) →
      DifferentiableOn ℂ (fun p => q p (Z p)) U)
    {Z : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z U) (hZR : MapsTo Z U (closedBall o R)) :
    DifferentiableOn ℂ (fun p => sumTerms (q p) o (u p) (Z p)) U := by
  have hsum := (Real.summable_pow_div_factorial (C*R)).mul_left B
  have hdom (n : ℕ) (p : ℂ) (hp : p ∈ U) :
      ‖term (q p) o (u p) n (Z p)‖ ≤ B*((C*R)^n/(n.factorial:ℝ)) := by
    apply (term_estimate o (u p) hC (hBound p hp) n (Z p) (hZR hp)).trans
    rw [mul_pow,← mul_div_assoc,← mul_assoc]
    have hn := mem_closedBall_iff_norm.mp (hZR hp)
    have hC₀ : 0 ≤ C := zero_le_one.trans hC
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (huB p hp)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (huB p hp) (pow_nonneg hC₀ _))
      (pow_le_pow_left₀ (norm_nonneg _) hn _) (pow_nonneg (norm_nonneg _) _) (by positivity)
  have hFin := (HasSumUniformlyOn.of_norm_le_summable hsum hdom).tendstoUniformlyOn
  have hconv : TendstoUniformlyOn
      (fun n p => partialSum (q p) o (u p) n (Z p)) (fun p => sumTerms (q p) o (u p) (Z p)) atTop U := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [tendsto_finset_range.eventually (Metric.tendstoUniformlyOn_iff.mp hFin ε hε)] with n hn p hp
    exact hn p hp
  have hh (n : ℕ) : DifferentiableOn ℂ (fun p => partialSum (q p) o (u p) n (Z p)) U := by
    unfold partialSum
    exact DifferentiableOn.fun_sum (fun k _ => term_parameter_hol hU hC hq hBound hu huB hPath
      k Z hZ hZR)
  exact hconv.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hh) hU

theorem sumTerms_parameter_hol {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ → ℂ → ℂ} {u : ℂ → State} {o : ℂ} {R C B : ℝ}
    (hC : 1 ≤ C) (hq : ∀ p, Differentiable ℂ (q p))
    (hBound : ∀ p ∈ U, ∀ Y ∈ closedBall o R, ‖q p Y‖ ≤ C)
    (hu : DifferentiableOn ℂ u U) (huB : ∀ p ∈ U, ‖u p‖ ≤ B)
    (hPath : ∀ Z : ℂ → ℂ, DifferentiableOn ℂ Z U → MapsTo Z U (closedBall o R) →
      DifferentiableOn ℂ (fun p => q p (Z p)) U)
    {Y : ℂ} (hY : Y ∈ closedBall o R) :
    DifferentiableOn ℂ (fun p => sumTerms (q p) o (u p) Y) U :=
  sumTerms_parameter_hol_along hU hC hq hBound hu huB hPath
    (differentiableOn_const _) (fun _ _ => hY)

end
end ExtremalKerr.Radial.Entire
