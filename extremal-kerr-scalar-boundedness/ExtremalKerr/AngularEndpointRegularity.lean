import ExtremalKerr.AngularJacobiGrowth
import ExtremalKerr.AngularSpectralDecay
import ExtremalKerr.AngularPolarIsometry
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Analytic cosine profiles and regular polar representatives on complex-frequency contours. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Metric Polynomial
open scoped Classical ENNReal Topology

def jacobiSeriesTerm (m : ℤ) (u : AngularCoefficients) (n : ℕ) (z : ℂ) : ℂ :=
  u n * (normalizedJacobiPolynomial m n).eval z

def jacobiSeries (m : ℤ) (u : AngularCoefficients) (z : ℂ) : ℂ :=
  ∑' n, jacobiSeriesTerm m u n z

theorem jacobiSeries_majorant (m : ℤ) (u : AngularCoefficients)
    (hu : ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n z, ‖z‖ ≤ 2 → ‖jacobiSeriesTerm m u n z‖ ≤ b n := by
  obtain ⟨A,B,hA,hB,hEval⟩ := normalizedJacobiPolynomial_growth m
  obtain ⟨C,hC,hC'⟩ := hu (2*B) (by linarith)
  let b := fun n : ℕ => (A*C)*(1/2:ℝ)^n
  have hb : Summable b := (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖ < 1 by norm_num)).mul_left _
  refine ⟨b,hb,?_⟩
  intro n z hz
  have hCn := hC' n
  rw [mul_pow] at hCn
  change ‖u n*(normalizedJacobiPolynomial m n).eval z‖ ≤ A*C*(1/2:ℝ)^n
  rw [norm_mul,div_pow,one_pow,one_div,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
  calc
    _ ≤ (‖u n‖*(A*B^n))*2^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hEval n z hz) (norm_nonneg _)) (by positivity)
    _ = A*(2^n*B^n*‖u n‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCn hA.le

/-- Spherical sequences with every exponential weight admit an analytic profile through both endpoints. -/
theorem jacobiFourier_analytic (m : ℤ) (u : AngularCoefficients)
    (hu : ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C) :
    AnalyticOnNhd ℂ (jacobiSeries m u) (ball 0 2) ∧
      (jacobiFourier m).symm u =ᵐ[jacobiMeasure m] fun x : ClosedCosineInterval => jacobiSeries m u (x:ℝ) := by
  obtain ⟨b,hb,hFB⟩ := jacobiSeries_majorant m u hu
  let F := jacobiSeriesTerm m u
  let g := jacobiSeries m u
  have hg : AnalyticOnNhd ℂ g (ball 0 2) := by
    apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr
    have hDiff (n : ℕ) : DifferentiableOn ℂ (F n) (ball 0 2) :=
      ((differentiable_const (u n)).mul (normalizedJacobiPolynomial m n).differentiable).differentiableOn
    exact Complex.differentiableOn_tsum_of_summable_norm hb hDiff isOpen_ball (fun n z hz =>
      hFB n z (le_of_lt (by simpa only [mem_ball,dist_zero_right] using hz)))
  refine ⟨hg,?_⟩
  let P := fun n : ℕ => u n • intervalPolynomial (normalizedJacobiPolynomial m n)
  have hx (x : ClosedCosineInterval) : ‖((x:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact x.property
  have hP (n : ℕ) : ‖P n‖ ≤ b n := by
    apply (ContinuousMap.norm_le (P n) ((norm_nonneg _).trans (hFB n 0 (by simp)))).mpr
    intro x
    change ‖u n * intervalPolynomial (normalizedJacobiPolynomial m n) x‖ ≤ b n
    rw [intervalPolynomial_apply]
    exact hFB n x ((hx x).trans (by norm_num))
  have hSum : Summable P := (hb.of_nonneg_of_le (fun _ => norm_nonneg _) hP).of_norm
  let G : C(ClosedCosineInterval, ℂ) := ∑' n, P n
  let L := ContinuousMap.toLp (E := ℂ) 2 (jacobiMeasure m) ℂ
  let U := (jacobiFourier m).toContinuousLinearEquiv.toContinuousLinearMap.comp L
  have hCoord (n : ℕ) : U (P n) = lp.single 2 n (u n) := by
    rw [show P n = u n • intervalPolynomial (normalizedJacobiPolynomial m n) by rfl,map_smul]
    change u n • sphericalPolynomialCoefficients m (normalizedJacobiPolynomial m n) = _
    rw [sphericalPolynomialCoefficients_normalized,← lp.single_smul]
    simp [smul_eq_mul]
  have hU : (jacobiFourier m) (L G) = u := by
    have h := U.hasSum hSum.hasSum
    simp only [hCoord] at h
    exact h.unique (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) u)
  have hG (x : ClosedCosineInterval) : G x = g (x:ℝ) := by
    have he := (ContinuousMap.evalCLM ℂ x).hasSum hSum.hasSum
    have heq (n : ℕ) : (ContinuousMap.evalCLM ℂ x) (P n) = F n (x:ℝ) := by
      change u n * intervalPolynomial (normalizedJacobiPolynomial m n) x = _
      rw [intervalPolynomial_apply]
      rfl
    simp only [heq] at he
    exact he.tsum_eq.symm
  have hU' : (jacobiFourier m).symm u = L G := by rw [← hU,LinearIsometryEquiv.symm_apply_apply]
  rw [hU']
  exact (G.coeFn_toLp (p := 2) (𝕜 := ℂ) (jacobiMeasure m)).mono (fun x h => h.trans (hG x))

/-- The polar representative retains the smooth factor \(\sin^{|m|}\theta\) at both poles. -/
theorem angularContour_regularPolar (m : ℤ) (σ : ℂ) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (σ • coefficientCosineSquared m) z))
    (hP : let P := normalizedCircle (angularResolvent m (σ • coefficientCosineSquared m)) c r
          P*P = P)
    (u : AngularCoefficients)
    (hu : u ∈ LinearMap.range
      (normalizedCircle (angularResolvent m (σ • coefficientCosineSquared m)) c r).toLinearMap) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 2) ∧
      (polarFourier m).symm u =ᵐ[polarArea] polarLift m.natAbs (fun x : ℝ => g x) := by
  have hDecay (a : ℝ) (ha : 1 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C := by
    obtain ⟨C,hC,h⟩ := angularContour_exponential m σ hr hSep hUnit hP ha
    exact ⟨C*‖u‖,by positivity,h u hu⟩
  obtain ⟨hg,he⟩ := jacobiFourier_analytic m u hDecay
  refine ⟨jacobiSeries m u,hg,?_⟩
  change polarProfileVector ((jacobiFourier m).symm u) =ᵐ[polarArea] _
  filter_upwards [polarProfileVector_ae ((jacobiFourier m).symm u),cosinePoint_ae he]
    with θ hθ hx
  rw [hθ,hx]
  rfl

/-- Cartesian extension of the azimuthal mode across both poles of the unit sphere. -/
def cartesianAngularMode (m : ℤ) (g : ℂ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ)+(if 0 ≤ m then I else -I)*(p.2.1 : ℂ))^m.natAbs*g (p.2.2 : ℂ)

theorem cartesianAngularMode_smooth (m : ℤ) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 2)) :
    ContDiffOn ℝ ⊤ (cartesianAngularMode m g) {p | ‖p.2.2‖ < 2} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hp' : (p.2.2 : ℂ) ∈ ball 0 2 := by
    rw [mem_ball,dist_zero_right,Complex.norm_real]
    exact hp
  have h : ContDiffAt ℝ ⊤ g (p.2.2 : ℂ) :=
    ((hg _ hp').restrictScalars (𝕜 := ℝ)).contDiffAt
  change ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ =>
    (ofRealCLM q.1+(if 0 ≤ m then I else -I)*ofRealCLM q.2.1)^m.natAbs*g (ofRealCLM q.2.2)) p
  apply ContDiffAt.mul
  · fun_prop
  · exact h.comp p (by fun_prop : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => ofRealCLM q.2.2) p)

theorem cartesianAngularMode_polar (m : ℤ) (g : ℂ → ℂ) (θ φ : ℝ) :
    cartesianAngularMode m g (Real.sin θ*Real.cos φ, Real.sin θ*Real.sin φ,Real.cos θ) =
      exp ((m:ℂ)*(φ:ℂ)*I) * polarLift m.natAbs (fun x : ℝ => g x) θ := by
  let s := (Real.sin θ : ℂ)
  have hPos : exp ((φ:ℂ)*I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ)*I := by
    rw [exp_mul_I,← ofReal_cos,← ofReal_sin]
  have hNeg : exp (-(φ:ℂ)*I) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ)*I := by
    rw [exp_mul_I,cos_neg,sin_neg,← ofReal_cos,← ofReal_sin]
    ring
  change (((Real.sin θ*Real.cos φ : ℝ):ℂ)+(if 0 ≤ m then I else -I)*
      ((Real.sin θ*Real.sin φ : ℝ):ℂ))^m.natAbs*g (Real.cos θ : ℂ) =
    exp ((m:ℂ)*(φ:ℂ)*I) * (s^m.natAbs*g (Real.cos θ : ℂ))
  simp only [ofReal_mul]
  by_cases hm : 0 ≤ m
  · have hm' : (m.natAbs:ℂ) = (m:ℂ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun j : ℤ => (j:ℂ)) (Int.natAbs_of_nonneg hm)
    rw [ite_eq_left hm,show s*(Real.cos φ:ℂ)+I*(s*(Real.sin φ:ℂ)) = s*exp ((φ:ℂ)*I) by rw [hPos]; ring,
      mul_pow,← exp_nat_mul,hm',← mul_assoc]
    ring
  · have hm' : ((m.natAbs : ℕ):ℂ) = -(m:ℂ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using
        congrArg (fun j : ℤ => (j:ℂ)) (Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm))
    rw [ite_eq_right hm,show s*(Real.cos φ:ℂ)+(-I)*(s*(Real.sin φ:ℂ)) = s*exp (-(φ:ℂ)*I) by rw [hNeg]; ring,
      mul_pow,← exp_nat_mul,hm']
    rw [show (-(m:ℂ))*(-(φ:ℂ)*I) = (m:ℂ)*(φ:ℂ)*I by ring]
    ring

end
end ExtremalKerr.AngularSpectral
