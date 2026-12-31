import ExtremalKerr.BandSourceNorm
import ExtremalKerr.KerrRealSourceGraph
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The radial band estimate for the actual real Kerr switched source. -/

namespace ExtremalKerr
noncomputable section
open Complex Set MeasureTheory AngularSpectral Radial.Entire Chart
open scoped InnerProductSpace Real

/-- At real frequency, the Jacobian of the logarithmic radial coordinate
and the norm of the radial conjugating factor combine to give the source
weight \(x^{-1/2}\), \(x=r-M\). -/
theorem logarithmicFrequencySource_real_radial_integral
    {M b R : ℝ} (hM : 0 < M) (hR : 0 ≤ R)
    {J : Fin 7 → Field} (hJ : Joint (J 0)) (m : ℤ) (ω : ℝ) (e : AngularCoefficients)
    (hSupport : ∀ x > R, angularMoment hJ b (ω:ℂ) m (M+x) = 0) :
    (∫ y, ‖⟪e,logarithmicFrequencySource M b hJ m (ω:ℂ) y⟫_ℂ‖) =
      ∫ x in (0:ℝ)..R, (Real.sqrt x)⁻¹*‖⟪e,angularMoment hJ b (ω:ℂ) m (M+x)⟫_ℂ‖ := by
  let U := fun x : ℝ => angularMoment hJ b (ω:ℂ) m (M+x)
  let g := fun x : ℝ => (Real.sqrt x)⁻¹*‖⟪e,U x⟫_ℂ‖
  have hNorm (y : ℝ) : ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) y‖ = Real.exp (y/2) := by
    have h := kerrRadialFactor_weighted_norm hM (m:ℝ) (ω:ℂ) y
    simp only [Complex.ofReal_im,kerrAxisWeight,mul_zero,zero_mul,neg_zero,zero_add,
      Real.exp_zero,mul_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (add_pos hM (Real.exp_pos y)).le] at h
    exact mul_left_cancel₀ (add_pos hM (Real.exp_pos y)).ne' h
  have hEq (y : ℝ) : ‖⟪e,logarithmicFrequencySource M b hJ m (ω:ℂ) y⟫_ℂ‖ =
      Real.exp y • g (Real.exp y) := by
    rw [logarithmicFrequencySource_eq_angularMoment,inner_smul_right,norm_mul,hNorm]
    have hs : Real.sqrt (Real.exp y) = Real.exp (y/2) := by
      rw [show Real.exp y = (Real.exp (y/2))^2 by
        rw [pow_two,← Real.exp_add,show y/2+y/2 = y by ring],
        Real.sqrt_sq (Real.exp_pos _).le]
    have hp : Real.exp y*(Real.sqrt (Real.exp y))⁻¹ = Real.sqrt (Real.exp y) :=
      (mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (Real.exp_pos y)).ne').mpr
        (by rw [← pow_two,Real.sq_sqrt (Real.exp_pos y).le])
    change _ = Real.exp y*((Real.sqrt (Real.exp y))⁻¹*‖⟪e,U (Real.exp y)⟫_ℂ‖)
    rw [← mul_assoc,hp,hs]
  calc
    _ = ∫ y, Real.exp y • g (Real.exp y) := integral_congr_ae (Filter.Eventually.of_forall hEq)
    _ = ∫ x in Ioi (0:ℝ), g x := MeasureTheory.integral_comp_exp g
    _ = ∫ x in (0:ℝ)..R, g x := by
      rw [intervalIntegral.integral_of_le hR]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun x hx => hx.1)
      intro x hx
      have hxr : R < x := lt_of_not_ge fun h => hx.2 ⟨hx.1,h⟩
      simp [g,U,hSupport x hxr]

/-- A lower bound \(1+\ell(\ell+1)\) for the eigenvalue of
\(P_\omega\) gives the coercivity of \(P_\omega+\omega^2\) on a
dyadic band with lower edge \(L\). -/
theorem shifted_eigenvalue_lower_of_degree {L ell ω μ : ℝ}
    (hL : 1 ≤ L) (hell : 0 ≤ ell)
    (hband : L ≤ 1+ell+|ω|) (hμ : 1+ell*(ell+1) ≤ μ) :
    (1/4)*L^2 ≤ μ+ω^2 := by
  have hs := pow_le_pow_left₀ (zero_le_one.trans hL) hband 2
  have hω := sq_abs ω
  nlinarith [sq_nonneg (ell-|ω|),sq_nonneg (1-|ω|),sq_nonneg (1-ell),mul_nonneg hell (abs_nonneg ω)]

private theorem realAngularAction_eigen {M : ℝ} {m : ℤ} {ω ν : ℝ}
    {e : AngularCoefficients} (hd : SphericalDomain m e)
    (h : sphericalOperator m e hd+kerrModePotential M m (ω:ℂ) e = (ν:ℂ) • e) :
    realAngularAction M m ω e (((realAngularShift M m ω+ν:ℝ):ℂ) • e) := by
  refine ⟨hd,?_⟩
  rw [add_assoc,h,← add_smul,Complex.ofReal_add]

/-- The real Kerr switched source satisfies the radial square-sum bound
for any finite spheroidal band on which \(P_\omega+\omega^2\) has a
lower spectral bound. The moment \(V\) is its single angular graph
action, represented continuously through \(x=0\). -/
theorem CauchyEstimates.realFrequency_band_source_bound
    {M R₀ v γ b R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
    (hM : 0 < M) (hF : FrameSmooth M F) (hR : 1 ≤ R) (hSupport : R₀+v*b ≤ M+R)
    (m : ℤ) (ω : ℝ) {ι : Type*} [Fintype ι]
    {e : ι → AngularCoefficients} (he : Orthonormal ℂ e)
    {ν : ι → ℝ} (hD : ∀ i, SphericalDomain m (e i))
    (hEig : ∀ i, sphericalOperator m (e i) (hD i)+kerrModePotential M m (ω:ℂ) (e i) =
      (ν i:ℂ) • (e i)) :
    let U := fun x : ℝ => angularMoment (h.components.continuous 0) b (ω:ℂ) m (M+x)
    let P := fun i => 1+M^2*ω^2+ω^2+ν i
    ∃ V : ℝ → AngularCoefficients, Continuous V ∧
      (∀ x > 0, ∃ d : SphericalDomain m (U x),
        ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
          kerrModePotential M m (ω:ℂ) (U x) = V x) ∧
      ∀ {L c A : ℝ}, 1 ≤ L → 0 < c → (∀ i, c*L^2 ≤ P i) →
        (∀ x ∈ Icc 0 R, ‖U x‖ ≤ A) →
        Real.sqrt (∑ i, (∫ y,
          ‖⟪e i,logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ) y⟫_ℂ‖)^2) ≤
          (L^2)⁻¹*(2*A+Real.sqrt (Real.log R+4*Real.log L)*
            (c⁻¹*Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2))) := by
  intro U P
  let β := 1+M^2*ω^2+ω^2-realAngularShift M m ω
  obtain ⟨K,hK,_,hGraph⟩ := hF.angularMoment_shifted_source h.components m ω (b := b)
  let Q := fun x : ℝ => angularMoment hK b (ω:ℂ) m (M+x)
  let V := fun x : ℝ => Q x+(β:ℂ) • U x
  have hcU : Continuous U :=
    (angularMoment_continuous (h.components.continuous 0) b (ω:ℂ) m).comp (continuous_const.add continuous_id)
  have hcQ : Continuous Q :=
    (angularMoment_continuous hK b (ω:ℂ) m).comp (continuous_const.add continuous_id)
  have hQV (x : ℝ) (hx : 0 < x) : realAngularAction M m ω (U x) (Q x) :=
    hGraph _ (lt_add_of_pos_right M hx)
  refine ⟨V,hcQ.add (hcU.const_smul (β:ℂ)),?_,?_⟩
  · intro x hx
    obtain ⟨dx,hdx⟩ := hQV x hx
    refine ⟨dx,?_⟩
    have hShift : (β:ℂ)+(realAngularShift M m ω:ℂ) = ((1+M^2*ω^2+ω^2:ℝ):ℂ) := by
      dsimp [β]
      push_cast
      ring
    rw [← hShift,add_smul]
    simp only [V,← hdx]
    abel
  · intro L c A hL hc hρ hA
    have hZero (x : ℝ) (hx : R < x) : U x = 0 := by
      have hr : M < M+x := lt_add_of_pos_right _ (lt_trans (lt_of_lt_of_le zero_lt_one hR) hx)
      have hOut : R₀+v*b < M+x := hSupport.trans_lt (by linarith)
      exact angularMoment_zero_of_source_support (h.components.continuous 0) b (ω:ℂ) m (M+x)
        (fun t ht htb θ hθ a => h.source_exterior_zero ht htb hr hθ hOut a)
    have hInt (i : ι) : (∫ y,
        ‖⟪e i,logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ) y⟫_ℂ‖) =
        ∫ x in (0:ℝ)..R, (Real.sqrt x)⁻¹*‖⟪e i,U x⟫_ℂ‖ :=
      logarithmicFrequencySource_real_radial_integral hM (zero_le_one.trans hR)
        (h.components.continuous 0) m ω (e i) hZero
    simp_rw [hInt]
    apply finite_band_radial_source_bound he hR hL hc hcU.continuousOn
      (hcQ.add (hcU.const_smul (β:ℂ))).continuousOn hA hρ
    intro x hx i
    have hi := realAngularAction_pair (realAngularAction_eigen (hD i) (hEig i)) (hQV x hx.1)
    change ⟪e i,Q x+(β:ℂ) • U x⟫_ℂ = (P i:ℂ)*⟪e i,U x⟫_ℂ
    rw [inner_add_right,inner_smul_right,hi]
    dsimp [β,P]
    push_cast
    ring

end
end ExtremalKerr

