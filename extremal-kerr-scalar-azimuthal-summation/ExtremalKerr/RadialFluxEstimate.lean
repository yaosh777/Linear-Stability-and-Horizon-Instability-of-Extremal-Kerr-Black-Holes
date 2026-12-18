import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! An integrated radial current estimate with two vanishing endpoint currents. -/

namespace ExtremalKerr.Radial
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

/-- A differential current inequality implies a global squared-norm bound by
exhaustion. Square integrability of the estimated field is a conclusion. -/
theorem radialFlux_sq_estimate {c : ℝ} (hc : 0 < c) {f g j j' : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hj' : Continuous j')
    (hj : ∀ x, HasDerivAt j (j' x) x) (hleft : Tendsto j atBot (𝓝 0))
    (hright : Tendsto j atTop (𝓝 0)) (hG : Integrable (fun x => g x^2))
    (hFlux : ∀ x, c*f x^2 ≤ f x*g x-j' x) :
    Integrable (fun x => f x^2) ∧
      c^2*(∫ x, f x^2) ≤ ∫ x, g x^2 := by
  let F := fun x => f x^2
  let G := fun x => g x^2
  have hF : Continuous F := hf.pow _
  have hGc : Continuous G := hg.pow _
  have hineq (x : ℝ) : c^2*F x ≤ G x-2*c*j' x := by
    dsimp [F,G]
    nlinarith only [mul_le_mul_of_nonneg_left (hFlux x) (show 0 ≤ 2*c by positivity),
      sq_nonneg (c*f x-g x)]
  have hI (a b : ℝ) (hab : a ≤ b) :
      c^2*(∫ x in a..b, F x) ≤ (∫ x in a..b, G x)-2*c*(j b-j a) := by
    have h := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hab
      ((hF.const_mul (c^2)).intervalIntegrable a b)
      ((hGc.sub (hj'.const_mul (2*c))).intervalIntegrable a b)
      (fun x _ => hineq x)
    change (∫ x in a..b, c^2*F x) ≤ ∫ x in a..b, G x-2*c*j' x at h
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (hGc.intervalIntegrable a b) ((hj'.const_mul (2*c)).intervalIntegrable a b),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hj x) (hj'.intervalIntegrable a b)] at h
    exact h
  have hneg : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
  have hJ : Tendsto (fun t : ℝ => j t-j (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_zero] using hright.sub (hleft.comp hneg)
  have hFI : Integrable F := by
    refine integrable_of_intervalIntegral_norm_bounded
      (((∫ x, G x)+2*c)/c^2) (fun t => hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      hneg tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0:ℝ),hJ.eventually
      (Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with t ht hJt
    have horder : -t ≤ t := by linarith
    have hGbound : (∫ x in -t..t, G x) ≤ ∫ x, G x := by
      rw [intervalIntegral.integral_of_le horder]
      exact setIntegral_le_integral hG (ae_of_all _ fun x => sq_nonneg (g x))
    have hFNorm : (fun x => ‖F x‖) = F :=
      funext fun x => Real.norm_of_nonneg (sq_nonneg (f x))
    rw [hFNorm]
    apply (le_div_iff₀ (show 0 < c^2 by positivity)).2
    rw [mul_comm _ (c^2)]
    exact (hI (-t) t horder).trans (by
      have hJt' : -1 ≤ j t-j (-t) := le_of_lt hJt
      nlinarith only [hGbound,mul_le_mul_of_nonneg_left hJt' (show 0 ≤ 2*c by positivity)])
  refine ⟨hFI,?_⟩
  have hFL := intervalIntegral_tendsto_integral hFI hneg tendsto_id
  have hGL := intervalIntegral_tendsto_integral hG hneg tendsto_id
  apply le_of_tendsto_of_tendsto (hFL.const_mul (c^2)) ?_
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => hI (-t) t (by linarith))
  simpa only [id_eq,G,mul_zero,sub_zero] using hGL.sub (hJ.const_mul (2*c))

/-- The signed imaginary part of a complex Hilbert space valued radial
equation controls the weighted norm whenever its zeroth-order form is coercive. -/
theorem radialWeighted_sq_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : ℝ → ℝ} (hL : Continuous L) (hLpos : ∀ x, 0 < L x) {c σ : ℝ}
    (hc : 0 < c) (hσ : |σ| ≤ 1) {w v S Q : ℝ → E} (hS : Continuous S)
    (hQ : Continuous (fun x => (⟪w x,Q x⟫_ℂ).im))
    (hw : ∀ x, HasDerivAt w (v x) x) (hv : ∀ x, HasDerivAt v (S x-Q x) x)
    (hl : Tendsto (fun x => (⟪w x,v x⟫_ℂ).im) atBot (𝓝 0))
    (hr : Tendsto (fun x => (⟪w x,v x⟫_ℂ).im) atTop (𝓝 0))
    (hInt : Integrable (fun x => (‖S x‖/L x)^2))
    (hcoercive : ∀ x, c*(L x*‖w x‖)^2 ≤ σ*(⟪w x,Q x⟫_ℂ).im) :
    Integrable (fun x => (L x*‖w x‖)^2) ∧
      c^2*(∫ x, (L x*‖w x‖)^2) ≤ ∫ x, (‖S x‖/L x)^2 := by
  let f := fun x => L x*‖w x‖
  let g := fun x => ‖S x‖/L x
  let j := fun x => σ*(⟪w x,v x⟫_ℂ).im
  let j' := fun x => σ*(⟪w x,S x-Q x⟫_ℂ).im
  have hW : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hj (x : ℝ) : HasDerivAt j (j' x) x := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((hw x).inner ℂ (hv x))
    have hvim : (⟪v x,v x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) (v x)
    simpa only [j,j',Function.comp_def,Complex.imCLM_apply,Complex.add_im,hvim,add_zero] using
      h.const_mul σ
  have hleft : Tendsto j atBot (𝓝 0) := by simpa only [j,mul_zero] using hl.const_mul σ
  have hright : Tendsto j atTop (𝓝 0) := by simpa only [j,mul_zero] using hr.const_mul σ
  have hjC : Continuous j' := by
    unfold j'
    simp only [inner_sub_right,Complex.sub_im]
    exact ((Complex.continuous_im.comp (hW.inner hS)).sub hQ).const_mul σ
  refine radialFlux_sq_estimate hc (hL.mul hW.norm) (hS.norm.div hL fun x => (hLpos x).ne')
    hjC hj hleft hright hInt fun x => ?_
  have hs : σ*(⟪w x,S x⟫_ℂ).im ≤ ‖w x‖*‖S x‖ := calc
    _ ≤ |σ*(⟪w x,S x⟫_ℂ).im| := le_abs_self _
    _ = |σ| * |(⟪w x,S x⟫_ℂ).im| := abs_mul _ _
    _ ≤ |(⟪w x,S x⟫_ℂ).im| := mul_le_of_le_one_left (abs_nonneg _) hσ
    _ ≤ ‖⟪w x,S x⟫_ℂ‖ := Complex.abs_im_le_norm _
    _ ≤ _ := norm_inner_le_norm _ _
  have hp : f x*g x = ‖w x‖*‖S x‖ := by
    dsimp [f,g]
    field_simp [(hLpos x).ne']
  change c*f x^2 ≤ f x*g x-j' x
  rw [hp]
  dsimp only [j',f]
  rw [inner_sub_right,Complex.sub_im,mul_sub]
  linarith only [hs,hcoercive x]

end
end ExtremalKerr.Radial
