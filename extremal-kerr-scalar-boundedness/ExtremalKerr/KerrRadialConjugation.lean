import ExtremalKerr.KerrAxisWeightMeasure
import ExtremalKerr.Wave

/-! The radial conjugation from the future regular chart to the Green equation. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex

/-- The radial phase from the time shift and the azimuth shift, including
the square root of \(x=r-M\) in the logarithmic Green variable. -/
def kerrRadialFactor (M m : ℝ) (ζ : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (((1:ℂ)/2-I*(2*M*ζ))*(y:ℂ)+I*kappa M m ζ*(Real.exp (-y):ℂ))

/-- The frequency multiplier of the ingoing radial conjugation factor. -/
def kerrRadialFrequencySlope (M y : ℝ) : ℂ :=
  I*((2*M^2*Real.exp (-y)-2*M*y : ℝ):ℂ)

/-- Differentiation in real frequency with the observation radius fixed. -/
theorem kerrRadialFactor_frequency_hasDerivAt (M m ω y : ℝ) :
    HasDerivAt (fun t : ℝ => kerrRadialFactor M m (t:ℂ) y)
      (kerrRadialFactor M m (ω:ℂ) y*kerrRadialFrequencySlope M y) ω := by
  let P := kerrRadialFrequencySlope M y
  let Q : ℂ := (y:ℂ)/2-I*(M:ℂ)*m*(Real.exp (-y):ℂ)
  have hR (t : ℝ) : kerrRadialFactor M m (t:ℂ) y = Complex.exp (P*(t:ℂ)+Q) := by
    unfold kerrRadialFactor Radial.kappa P Q kerrRadialFrequencySlope
    push_cast
    congr 1
    ring
  have hI : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
  have hExpr : HasDerivAt (fun t : ℝ => Complex.exp (P*(t:ℂ)+Q))
      (Complex.exp (P*(ω:ℂ)+Q)*P) ω := by
    simpa only [mul_one] using ((hI.const_mul P).add_const Q).cexp
  change HasDerivAt _ (kerrRadialFactor M m (ω:ℂ) y*P) ω
  rw [hR ω]
  exact hExpr.congr_of_eventuallyEq (Filter.Eventually.of_forall hR)

/-- The radial phase derivative is bounded on every compact exterior shell. -/
theorem kerrRadialFrequencySlope_norm_le {M : ℝ} (hM : 0 < M) (y : ℝ) :
    ‖kerrRadialFrequencySlope M y‖ ≤ 2*M^2*Real.exp (-y)+2*M*|y| := by
  unfold kerrRadialFrequencySlope
  rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*M^2*Real.exp (-y)),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*M)])

def kerrRadialDrift (M m : ℝ) (ζ : ℂ) (y : ℝ) : ℂ :=
  (1:ℂ)/2 - I*(2*M*ζ) - I*kappa M m ζ*(Real.exp (-y):ℂ)

theorem kerrRadialFactor_chart (M m : ℝ) (ζ : ℂ) (y : ℝ) :
    kerrRadialFactor M m ζ y =
      (Real.exp (y/2):ℂ) * Complex.exp
        (-I*ζ*(kerrFutureTimeShift M (Real.exp y):ℂ) + I*(m:ℂ)*((-M / Real.exp y : ℝ):ℂ)) := by
  simp only [kerrRadialFactor,kerrFutureTimeShift,Real.log_exp,div_eq_mul_inv,← Real.exp_neg,
    ofReal_exp,ofReal_mul,ofReal_sub,ofReal_neg,ofReal_ofNat,ofReal_pow,ofReal_inv,kappa]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem kerrRadialFactor_deriv (M m : ℝ) (ζ : ℂ) (y : ℝ) :
    HasDerivAt (kerrRadialFactor M m ζ)
      (kerrRadialDrift M m ζ y*kerrRadialFactor M m ζ y) y := by
  have hz : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
  have he : HasDerivAt (fun t : ℝ => (Real.exp (-t):ℂ)) (-(Real.exp (-y):ℂ)) y := by
    simpa using (((hasDerivAt_id y).neg).exp).ofReal_comp
  have h := ((hz.const_mul ((1:ℂ)/2-I*(2*M*ζ))).add
    (he.const_mul (I*kappa M m ζ))).cexp
  apply h.congr_deriv
  change kerrRadialFactor M m ζ y * (((1:ℂ)/2-I*(2*M*ζ))*1 +
    I*kappa M m ζ*(-(Real.exp (-y):ℂ))) = _
  simp only [kerrRadialDrift]
  ring

theorem kerrRadialDrift_deriv (M m : ℝ) (ζ : ℂ) (y : ℝ) :
    HasDerivAt (kerrRadialDrift M m ζ) (I*kappa M m ζ*(Real.exp (-y):ℂ)) y := by
  have he : HasDerivAt (fun t : ℝ => (Real.exp (-t):ℂ)) (-(Real.exp (-y):ℂ)) y := by
    simpa using (((hasDerivAt_id y).neg).exp).ofReal_comp
  apply ((hasDerivAt_const y ((1:ℂ)/2-I*(2*M*ζ))).sub
    (he.const_mul (I*kappa M m ζ))).congr_deriv
  ring

/-- At fixed frequency the phase exactly cancels the slice weight. -/
theorem kerrRadialFactor_weighted_norm {M : ℝ} (hM : 0 < M) (m : ℝ) (ζ : ℂ) (y : ℝ) :
    ‖(kerrAxisWeight M ζ.im y:ℂ)*kerrRadialFactor M m ζ y‖ =
      (M+Real.exp y)*Real.exp (y/2) := by
  have hk : (kappa M m ζ).im = 2*M^2*ζ.im := kappa_im _ _ _
  have hArg : ((((1:ℂ)/2-I*(2*M*ζ))*(y:ℂ)+I*kappa M m ζ*(Real.exp (-y):ℂ))).re =
      y/2 + (2*M*ζ.im)*y - (2*M^2*ζ.im)*Real.exp (-y) := by
    simp only [add_re,sub_re,mul_re,mul_im,div_ofNat_re,one_re,ofReal_re,ofReal_im,
      re_ofNat,im_ofNat,I_re,I_im,hk]
    ring
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (kerrAxisWeight_pos hM _ _).le,
    kerrRadialFactor,Complex.norm_exp,hArg,kerrAxisWeight,mul_assoc,← Real.exp_add]
  congr 2
  ring

private theorem kerrRadialDrift_coeff (M m : ℝ) (ζ : ℂ) (y : ℝ) :
    2*kerrRadialDrift M m ζ y =
      1 + (4*(M:ℂ)*(M+Real.exp y)*(-I*ζ) + 2*M*I*m)/(Real.exp y:ℂ) := by
  have hx : (Real.exp y:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [kerrRadialDrift,Real.exp_neg,ofReal_inv,kappa]
  field_simp
  ring

private theorem kerrRadialConjugation_coeff (M m : ℝ) (ζ : ℂ) (y θ : ℝ) :
    kerrRadialDrift M m ζ y ^ 2 + I*kappa M m ζ*(Real.exp (-y):ℂ) +
      (kerrModeAxisQ M m (ζ,0) y + (M:ℂ)^2*ζ^2*(Real.cos θ:ℂ)^2) =
        (Chart.timeCoeff M (M+Real.exp y) θ:ℂ)*ζ^2 - 2*I*M*ζ := by
  have hx : (Real.exp y:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  simp only [kerrRadialDrift, kerrModeAxisQ,kerrSeparatedQ,separatedQ,
    radialSeparation,endpointPosition,ofReal_one,one_mul,← ofReal_exp,Real.exp_neg,
    ofReal_inv, kappa,Chart.timeCoeff,rho2,ofReal_add,ofReal_mul,ofReal_ofNat,ofReal_pow]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- At fixed azimuthal mode, the transformed ingoing radial equation in
\(y=\log(r-M)\) is carried to the outgoing logarithmic Green equation. The
term \(a\) is the spherical angular differential term before the conjugation. -/
theorem kerrRadialConjugation {M m : ℝ} {ζ : ℂ} {y θ : ℝ}
    {f g : ℝ → ℂ} {h a J : ℂ} (hf : HasDerivAt f (g y) y) (hg : HasDerivAt g h y)
    (heq : h +
      (1 + (4*(M:ℂ)*(M+Real.exp y)*(-I*ζ) + 2*M*I*m)/(Real.exp y:ℂ)) * g y +
      ((Chart.timeCoeff M (M+Real.exp y) θ:ℂ)*ζ^2 - 2*I*M*ζ) * f y + a = J) :
    let T := kerrRadialFactor M m ζ
    let B := kerrRadialDrift M m ζ
    let u := fun t => T t*f t
    let v := fun t => T t*(g t+B t*f t)
    HasDerivAt u (v y) y ∧
      HasDerivAt v (T y * J -
        (kerrModeAxisQ M m (ζ,0) y + (M:ℂ)^2*ζ^2*(Real.cos θ:ℂ)^2) * u y - T y*a) y := by
  let T := kerrRadialFactor M m ζ
  let B := kerrRadialDrift M m ζ
  have hT := kerrRadialFactor_deriv M m ζ y
  have hB := kerrRadialDrift_deriv M m ζ y
  rw [← kerrRadialDrift_coeff, ← kerrRadialConjugation_coeff] at heq
  constructor
  · apply (hT.mul hf).congr_deriv
    change B y*T y*f y+T y*g y = T y*(g y+B y*f y)
    ring
  · apply (hT.mul (hg.add (hB.mul hf))).congr_deriv
    change B y*T y*(g y+B y*f y) +
      T y*(h + (I*kappa M m ζ*(Real.exp (-y):ℂ)*f y+B y*g y)) = _
    linear_combination T y * heq

/-- The same conjugation starting with the radial derivatives in the
future regular chart. The angular term carries through as a multiplication
by the radial factor. -/
theorem kerrRadialConjugation_of_regular {M m : ℝ} {ζ : ℂ} {y θ : ℝ}
    {f g : ℝ → ℂ} {h a J : ℂ}
    (hf : HasDerivAt f (g (M+Real.exp y)) (M+Real.exp y))
    (hg : HasDerivAt g h (M+Real.exp y))
    (heq : (delta M (M+Real.exp y):ℂ)*h +
      (2*(Real.exp y:ℂ) + 4*(M:ℂ)*(M+Real.exp y)*(-I*ζ) + 2*M*I*m) * g (M+Real.exp y) +
      ((Chart.timeCoeff M (M+Real.exp y) θ:ℂ)*ζ^2 - 2*I*M*ζ) * f (M+Real.exp y) + a = J) :
    let T := kerrRadialFactor M m ζ
    let B := kerrRadialDrift M m ζ
    let u := fun t => T t*f (M+Real.exp t)
    let v := fun t => T t*((Real.exp t:ℂ)*g (M+Real.exp t)+B t*f (M+Real.exp t))
    HasDerivAt u (v y) y ∧
      HasDerivAt v (T y*J -
        (kerrModeAxisQ M m (ζ,0) y + (M:ℂ)^2*ζ^2*(Real.cos θ:ℂ)^2)*u y - T y*a) y := by
  let r := fun t => M+Real.exp t
  let X := fun t => (Real.exp t:ℂ)
  let fY := fun t => f (r t)
  let gY := fun t => X t*g (r t)
  let dY := X y^2*h+X y*g (r y)
  have hR : HasDerivAt r (Real.exp y) y := (Real.hasDerivAt_exp y).const_add M
  have hX : HasDerivAt X (X y) y := (Real.hasDerivAt_exp y).ofReal_comp
  have hfY : HasDerivAt fY (gY y) y := by
    exact (hf.scomp y hR).congr_deriv (by rw [Complex.real_smul])
  have hgY : HasDerivAt gY dY y := by
    apply (hX.mul (hg.scomp y hR)).congr_deriv
    rw [Complex.real_smul]
    change X y*g (r y) + X y*(X y*h) = X y^2*h + X y*g (r y)
    ring
  have hEqY : dY +
      (1 + (4*(M:ℂ)*(M+Real.exp y)*(-I*ζ) + 2*M*I*m)/(Real.exp y:ℂ))*gY y +
      ((Chart.timeCoeff M (M+Real.exp y) θ:ℂ)*ζ^2 - 2*I*M*ζ)*fY y + a = J := by
    have hne : X y ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have he : (delta M (M+Real.exp y):ℂ) = X y^2 := by
      simp [delta,X,Complex.ofReal_pow]
    rw [he] at heq
    convert heq using 1
    change (X y^2*h+X y*g (r y)) +
        (1+(4*(M:ℂ)*(M+Real.exp y)*(-I*ζ)+2*M*I*m)/X y)*(X y*g (r y)) + _ + a = _
    rw [add_mul,one_mul,← mul_assoc,div_mul_cancel₀ _ hne]
    dsimp only [r,X,fY]
    ring
  exact kerrRadialConjugation hfY hgY hEqY

end
end ExtremalKerr.Radial.Entire
