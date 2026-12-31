import ExtremalKerr.OscillatoryTail

/-! Weighted propagation in a monotone oscillatory region. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter

theorem monotone_oscillatory_energy {q w v : ℝ → ℂ} (hf : Solves q w v)
    {Q Q₁ Q₂ : ℝ → ℝ} {a K E : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ t ≥ a, 0 < Q t) (hq : ∀ t ≥ a, q t = (Q t:ℂ))
    (hD : ∀ t ≥ a, HasDerivAt Q (Q₁ t) t) (hDD : ∀ t ≥ a, HasDerivAt Q₁ (Q₂ t) t)
    (hmono : ∀ t ≥ a, 0 ≤ Q₁ t) (hbound : ∀ t ≥ a, Q₁ t ≤ K*Q t)
    (hsecond : ∀ t ≥ a, |Q₂ t| ≤ K*Q₁ t)
    (hfar : ∀ᶠ t in atTop, tailEnergy (fun t => Real.sqrt (Q t)) (fun t => Q₁ t/(4*Q t)) w v t ≤ E) :
    tailEnergy (fun t => Real.sqrt (Q t)) (fun t => Q₁ t/(4*Q t)) w v a ≤
      E*Real.exp (2*K/Real.sqrt (Q a)) := by
  let p := fun t => Real.sqrt (Q t)
  let s := fun t => Q₁ t/(4*Q t)
  let d := fun t => Q₂ t/(4*Q t)-(Q₁ t/Q t)^2/4
  let g := fun t => 2*K/p t
  let dg := fun t => -(4*K*s t)/p t
  have hp t (ht : a ≤ t) : 0 < p t := Real.sqrt_pos.mpr (hQ t ht)
  have hps t (ht : a ≤ t) : p t^2 = Q t := Real.sq_sqrt (hQ t ht).le
  have hq' t (ht : a ≤ t) : q t = ((p t^2:ℝ):ℂ) := by rw [hps t ht,hq t ht]
  have hP t (ht : a ≤ t) : HasDerivAt p (2*p t*s t) t := by
    apply ((hD t ht).sqrt (hQ t ht).ne').congr_deriv
    change Q₁ t/(2*p t) = 2*p t*(Q₁ t/(4*Q t))
    rw [← hps t ht]
    have hp' := (hp t ht).ne'
    field_simp
    ring
  have hS t (ht : a ≤ t) : HasDerivAt s (d t) t := by
    have h := (hDD t ht).div ((hD t ht).const_mul 4) (show 4*Q t ≠ 0 by positivity [hQ t ht])
    apply h.congr_deriv
    change (Q₂ t*(4*Q t)-Q₁ t*(4*Q₁ t))/(4*Q t)^2 = d t
    dsimp only [d]
    field_simp [(hQ t ht).ne']
  have hG t (ht : a ≤ t) : HasDerivAt g (dg t) t := by
    apply ((hasDerivAt_const t (2*K)).div (hP t ht) (hp t ht).ne').congr_deriv
    change (0*p t-(2*K)*(2*p t*s t))/p t^2 = -(4*K*s t)/p t
    field_simp [(hp t ht).ne']
    ring
  have hr (t : ℝ) (ht : a ≤ t) : |d t-s t^2|/p t ≤ -dg t := by
    let R := Q₁ t/Q t
    have hR : 0 ≤ R := div_nonneg (hmono t ht) (hQ t ht).le
    have hR' : R ≤ K := (div_le_iff₀ (hQ t ht)).mpr (hbound t ht)
    have hRs : R^2 ≤ K*R := by nlinarith [mul_le_mul_of_nonneg_right hR' hR]
    have hres : d t-s t^2 = Q₂ t/(4*Q t)-5*R^2/16 := by dsimp [d,s,R]; ring
    have hA : |Q₂ t/(4*Q t)| ≤ (K*R)/4 := by
      have hQ₀ := mul_pos (by norm_num : 0 < (4:ℝ)) (hQ t ht)
      rw [abs_div,abs_of_pos hQ₀]
      apply (div_le_iff₀ hQ₀).mpr
      have he : (K*R)/4*(4*Q t) = K*Q₁ t := by
        dsimp [R]
        field_simp [(hQ t ht).ne']
      rw [he]
      exact hsecond t ht
    have hm := abs_sub (Q₂ t/(4*Q t)) (5*R^2/16)
    rw [abs_of_nonneg (by positivity : 0 ≤ 5*R^2/16)] at hm
    have hc : |d t-s t^2| ≤ K*R := by
      rw [hres]
      linarith [mul_nonneg hK hR]
    have hEq : K*R/p t = -dg t := by dsimp [R,dg,s]; ring
    rw [← hEq]
    exact div_le_div_of_nonneg_right hc (hp t ht).le
  exact tail_energy_from_eventually hf hp hq' hP hS hG
    (fun t ht => div_nonneg (mul_nonneg (by norm_num) hK) (hp t ht).le) hr hfar

end
end ExtremalKerr.Radial.Entire
