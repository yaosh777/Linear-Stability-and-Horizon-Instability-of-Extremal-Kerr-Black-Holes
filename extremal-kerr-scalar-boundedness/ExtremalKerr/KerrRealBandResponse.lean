import ExtremalKerr.AngularSpectralBand
import ExtremalKerr.KerrBandSource
import ExtremalKerr.KerrClosedAngularBound
import ExtremalKerr.KerrPolarPairing
import Mathlib.Analysis.SpecificLimits.Normed

/-! The real Kerr Green response on a finite spheroidal band in the physical polar norm. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Metric Set Chart AngularSpectral Radial.Entire
open scoped BigOperators InnerProductSpace Real
attribute [local instance] positivePeriod kerrPolarAreaFinite

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

/-- The scalar weight left after summing a real-frequency band estimate. -/
def dyadicResponseWeight (n : ℕ) : ℝ :=
  (1/2:ℝ)^n*(1+((n:ℝ)+1)*Real.log 2)^(5/2:ℝ)

theorem dyadicResponseWeight_eq (n : ℕ) :
    dyadicResponseWeight n = ((2:ℝ)^n)⁻¹*(1+Real.log (2*(2:ℝ)^n))^(5/2:ℝ) := by
  have hLog : Real.log (2*(2:ℝ)^n) = ((n:ℝ)+1)*Real.log 2 := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero n (by norm_num)),Real.log_pow]
    ring
  rw [dyadicResponseWeight,hLog,one_div,inv_pow]

theorem dyadicResponseWeight_pos (n : ℕ) : 0 < dyadicResponseWeight n := by
  unfold dyadicResponseWeight
  have h : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  positivity

private theorem dyadicResponseWeight_summable : Summable dyadicResponseWeight := by
  have hPow (k : ℕ) : Summable (fun n : ℕ => (n:ℝ)^k*(1/2:ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have hPoly : Summable (fun n : ℕ => ((n:ℝ)+2)^3*(1/2:ℝ)^n) := by
    refine ((((hPow 3).add ((hPow 2).mul_left 6)).add
      ((hPow 1).mul_left 12)).add ((hPow 0).mul_left 8)).congr ?_
    intro n
    ring
  refine Summable.of_nonneg_of_le (fun n => (dyadicResponseWeight_pos n).le) ?_ hPoly
  intro n
  let P := 1+((n:ℝ)+1)*Real.log 2
  have hlog₀ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hlog₁ : Real.log (2:ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hP₀ : 1 ≤ P := le_add_of_nonneg_right (mul_nonneg (by positivity) hlog₀)
  have hP₁ : P ≤ (n:ℝ)+2 := by
    dsimp [P]
    linarith [mul_le_mul_of_nonneg_left hlog₁ (show 0 ≤ (n:ℝ)+1 by positivity)]
  have h : P^(5/2:ℝ) ≤ ((n:ℝ)+2)^3 := by
    calc
      _ ≤ P^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le hP₀ (by norm_num)
      _ = P^3 := by exact_mod_cast Real.rpow_natCast P 3
      _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans hP₀) hP₁ 3
  change (1/2:ℝ)^n*P^(5/2:ℝ) ≤ _
  rw [mul_comm (((n:ℝ)+2)^3)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem dyadicResponseWeight_add_le (j n : ℕ) :
    dyadicResponseWeight (j+n) ≤ dyadicResponseWeight j*dyadicResponseWeight n := by
  let A := 1+((j:ℝ)+1)*Real.log 2
  let B := 1+((n:ℝ)+1)*Real.log 2
  let C := 1+(((j+n:ℕ):ℝ)+1)*Real.log 2
  have hl : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLe : C ≤ A*B := by
    dsimp [A,B,C]
    push_cast
    have h := mul_nonneg (mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity)
      (show 0 ≤ (n:ℝ)+1 by positivity)) (sq_nonneg (Real.log 2))
    nlinarith only [hl,h]
  change (1/2:ℝ)^(j+n)*C^(5/2:ℝ) ≤ ((1/2:ℝ)^j*A^(5/2:ℝ))*((1/2:ℝ)^n*B^(5/2:ℝ))
  rw [show ((1/2:ℝ)^j*A^(5/2:ℝ))*((1/2:ℝ)^n*B^(5/2:ℝ)) =
    (1/2:ℝ)^(j+n)*(A*B)^(5/2:ℝ) by rw [pow_add,Real.mul_rpow hA hB]; ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hC hLe (by norm_num)) (by positivity)

/-- The sum of all dyadic response weights above a fixed band is
controlled by the first weight in that tail. -/
theorem dyadicResponseWeight_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Summable (fun n => dyadicResponseWeight (j+n)) ∧
      (∑' n, dyadicResponseWeight (j+n)) ≤ C*dyadicResponseWeight j := by
  let C := ∑' n, dyadicResponseWeight n
  have hC : 0 < C := (dyadicResponseWeight_pos 0).trans_le
    (dyadicResponseWeight_summable.le_tsum 0 (fun n _ => (dyadicResponseWeight_pos n).le))
  refine ⟨C,hC,fun j => ?_⟩
  have hSum := dyadicResponseWeight_summable.mul_left (dyadicResponseWeight j)
  have hTail := Summable.of_nonneg_of_le
    (fun n => (dyadicResponseWeight_pos (j+n)).le) (dyadicResponseWeight_add_le j) hSum
  refine ⟨hTail,(hTail.tsum_le_tsum (dyadicResponseWeight_add_le j) hSum).trans_eq ?_⟩
  rw [tsum_mul_left,mul_comm]

private theorem sphericalPolarSeries_spheroidal_sum {ι : Type*} [Fintype ι]
    {M ω : ℝ} (m : ℤ) {e : ι → AngularCoefficients} (ν : ι → ℝ)
    (hDom : ∀ i, SphericalDomain m (e i))
    (hEig : ∀ i, sphericalOperator m (e i) (hDom i)+kerrModePotential M m (ω:ℂ) (e i) =
      (ν i:ℂ) • e i)
    (hDecay : ∀ (i : ι) (r : ℝ), 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, r^n*‖e i n‖ ≤ C)
    (hCont : ∀ i, ContinuousOn (polarLift m.natAbs (fun x : ℝ => jacobiSeries m (e i) x)) (Icc 0 π))
    (a : ι → ℂ) (θ : PolarInterval) :
    sphericalPolarSeries m (∑ i, a i • e i) θ =
      ∑ i, a i*polarLift m.natAbs (fun x : ℝ => jacobiSeries m (e i) x) θ := by
  let Y (i : ι) : C(PolarInterval,ℂ) :=
    ⟨fun t => polarLift m.natAbs (fun x : ℝ => jacobiSeries m (e i) x) t,
      (hCont i).domRestrict⟩
  have hY (i : ι) : polarCoefficients m (Y i) = e i := by
    obtain ⟨_,hRep⟩ := jacobiFourier_analytic m (e i) (hDecay i)
    have hPolar : (polarFourier m).symm (e i) =ᵐ[polarArea]
        polarLift m.natAbs (fun x : ℝ => jacobiSeries m (e i) x) := by
      change polarProfileVector ((jacobiFourier m).symm (e i)) =ᵐ[polarArea] _
      filter_upwards [polarProfileVector_ae ((jacobiFourier m).symm (e i)),cosinePoint_ae hRep]
        with t h₁ h₂
      rw [h₁,h₂]
      rfl
    change polarFourier m (continuousPolarToLp (Y i)) = e i
    apply (polarFourier m).symm.injective
    simp only [LinearIsometryEquiv.symm_apply_apply]
    apply Lp.ext
    filter_upwards [continuousPolarToLp_ae (Y i),hPolar,polarArea_ae_polarInterval] with t ht hu hI
    rw [ht,hu]
    change polarLift m.natAbs (fun x : ℝ => jacobiSeries m (e i) x)
      ↑(projIcc 0 π Real.pi_pos.le t) = _
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hI)]
  have hAct (i : ι) : realAngularAction M m ω (e i)
      (((realAngularShift M m ω+ν i:ℝ):ℂ) • e i) := by
    refine ⟨hDom i,?_⟩
    rw [add_assoc,hEig i,Complex.ofReal_add,add_smul]
  obtain ⟨hSum,_⟩ := realAngularAction_sum hAct a
  have hEq : sphericalPolarSeries m (∑ i, a i • e i) = ∑ i, a i • Y i := by
    apply continuousPolarToLp_injective
    apply (polarFourier m).injective
    change polarCoefficients m (sphericalPolarSeries m (∑ i, a i • e i)) =
      polarCoefficients m (∑ i, a i • Y i)
    rw [polarCoefficients_sphericalPolarSeries m hSum,map_sum]
    simp only [map_smul,hY]
  rw [hEq]
  change (ContinuousMap.evalCLM ℂ θ) (∑ i, a i • Y i) = _
  rw [map_sum]
  rfl

/-- The positive shifted angular eigenvalue controls both Fourier indices. -/
theorem real_mode_shifted_eigenvalue_lower {M m ω ν : ℝ} {f df : ℝ → ℂ}
    (h : Radial.Eigenfunction M m (ω:ℂ) (radialSeparation M m (ω:ℂ) (ν:ℂ)) f df) :
    1+m^2+ω^2 ≤ 1+M^2*ω^2+ω^2+ν := by
  have hEq := congrArg Complex.re h.eigenvalue
  have hν : ν+M^2*ω^2 = Radial.energy m f df+M^2*ω^2*Radial.sineMoment f := by
    simp [radialSeparation,Radial.angularValue,pow_two,Complex.mul_re,Complex.mul_im] at hEq
    nlinarith only [hEq]
  have hE : m^2 ≤ Radial.energy m f df :=
    (by nlinarith only [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr h.moment_bounds.2)] :
      m^2 ≤ m^2*(2-Radial.sineMoment f)).trans (Radial.energy_rel h)
  have hS := mul_nonneg (mul_nonneg (sq_nonneg M) (sq_nonneg ω)) h.moment_bounds.1
  linarith only [hν,hE,hS]

/-- Bands ordered by the positive shifted angular eigenvalue supply the
upper and lower bounds used in the physical response estimate. -/
theorem real_mode_band_bounds_of_shifted {M ω ν L : ℝ} {m : ℤ} (hM : 0 < M) (hL : 1 ≤ L)
    {f df : ℝ → ℂ} (h : Radial.Eigenfunction M (m:ℝ) (ω:ℂ)
      (radialSeparation M (m:ℝ) (ω:ℂ) (ν:ℂ)) f df)
    (hLower : L^2 ≤ 1+M^2*ω^2+ω^2+ν) (hUpper : 1+M^2*ω^2+ω^2+ν ≤ (2*L)^2) :
    let K := 2*(1+M)
    let T := K*L
    let c := (K^2)⁻¹
    1 ≤ T ∧ 0 < c ∧ M^2*ω^2 ≤ T^2 ∧ |(m:ℝ)| ≤ T ∧ |ν| ≤ T^2 ∧
      c*T^2 ≤ 1+M^2*ω^2+ω^2+ν := by
  intro K T c
  let P := 1+M^2*ω^2+ω^2+ν
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hK : 0 < K := by dsimp [K]; positivity
  have hT : 2*L ≤ T := by dsimp [T,K]; nlinarith [mul_nonneg hM.le hL₀]
  have hT₁ : 1 ≤ T := (by linarith : (1:ℝ) ≤ 2*L).trans hT
  have hT₂ : (2*L)^2 ≤ T^2 := pow_le_pow_left₀ (by positivity) hT 2
  have hIndex : 1+(m:ℝ)^2+ω^2 ≤ P := real_mode_shifted_eigenvalue_lower h
  have hMω : M^2*ω^2 ≤ T^2 := by
    calc
      _ ≤ M^2*(2*L)^2 := mul_le_mul_of_nonneg_left
        ((by linarith only [hIndex,sq_nonneg (m:ℝ)] : ω^2 ≤ P).trans hUpper) (sq_nonneg _)
      _ = (2*M*L)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by dsimp [T,K]; linarith) 2
  have hm : |(m:ℝ)| ≤ T := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (zero_le_one.trans hT₁)
    rw [sq_abs]
    exact ((by linarith only [hIndex,sq_nonneg ω] : (m:ℝ)^2 ≤ P).trans hUpper).trans hT₂
  have hν : |ν| ≤ T^2 := by
    refine abs_le.mpr ⟨?_,?_⟩
    · dsimp [P] at hIndex
      linarith only [hIndex,hMω,sq_nonneg (m:ℝ)]
    · linarith only [hUpper.trans hT₂,mul_nonneg (sq_nonneg M) (sq_nonneg ω),sq_nonneg ω]
  have hcT : c*T^2 = L^2 := by
    dsimp [c,T]
    rw [mul_pow K L 2,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hK.ne'),one_mul]
  exact ⟨hT₁,inv_pos.mpr (pow_pos hK 2),hMω,hm,hν,hcT.le.trans hLower⟩

private theorem real_mode_band_log_sq {M ω L : ℝ} {m : ℤ} {ν : ℝ}
    (hL : 1 ≤ L) (hωL : M^2*ω^2 ≤ L^2) (hmL : |(m:ℝ)| ≤ L) (hνL : |ν| ≤ L^2) :
    barrierLogFactor |ω| (realKappa M (m:ℝ) ω)
      (Real.sqrt ((radialSeparation M (m:ℝ) (ω:ℂ) (ν:ℂ)).re+1/4))^2 ≤
      4*(1+Real.log (2*L))^2*(realFrequencyLog M m ω)^2 := by
  let Λ := (radialSeparation M (m:ℝ) (ω:ℂ) (ν:ℂ)).re
  let μ := Real.sqrt (Λ+1/4)
  let P := 1+Real.log (2*L)
  let Q := realFrequencyLog M m ω
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hAbs : |M*ω| ≤ L := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hL₀
    rwa [sq_abs,mul_pow]
  have hCross : -(M*((m:ℝ)*ω)) ≤ L*L := by
    calc
      _ ≤ |M*((m:ℝ)*ω)| := neg_le_abs _
      _ = |(m:ℝ)| * |M*ω| := by rw [show M*((m:ℝ)*ω) = (m:ℝ)*(M*ω) by ring,abs_mul]
      _ ≤ _ := mul_le_mul hmL hAbs (abs_nonneg _) hL₀
  have hΛ : Λ = ν+M^2*ω^2-2*M*((m:ℝ)*ω) := by
    simp [Λ,radialSeparation,pow_two,Complex.mul_re,Complex.mul_im]
    ring
  have hSq : Λ+1/4 ≤ (3*L)^2 := by
    rw [hΛ]
    nlinarith only [(le_abs_self ν).trans hνL,hωL,hCross,hL,sq_nonneg (L-1)]
  have hμ : μ ≤ 3*L :=
    (Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq (by positivity))
  have hLog : 1+Real.log (1+μ) ≤ 2*P := by
    have hLog₁ : Real.log (1+μ) ≤ Real.log (4*L) :=
      Real.log_le_log (by dsimp [μ]; positivity) (by linarith)
    have hLog₂ : Real.log (4*L) = Real.log 2+Real.log (2*L) := by
      rw [show 4*L = 2*(2*L) by ring,Real.log_mul (by norm_num) (by positivity)]
    have hLog₀ : 0 ≤ Real.log (2*L) := Real.log_nonneg (by linarith)
    have hLog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    rw [hLog₂] at hLog₁
    dsimp [P]
    linarith
  have hQ : 0 ≤ Q := by
    unfold Q realFrequencyLog
    exact add_nonneg zero_le_one (Real.log_nonneg
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))))
  have hNonneg : 0 ≤ barrierLogFactor |ω| (realKappa M (m:ℝ) ω) μ := by
    unfold barrierLogFactor
    exact add_nonneg zero_le_one
      (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
  have hBound := (realMode_log_factor_le M m ω (μ := μ) (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hLog hQ)
  change barrierLogFactor |ω| (realKappa M (m:ℝ) ω) μ ^ 2 ≤ 4*P^2*Q^2
  calc
    _ ≤ (2*P*Q)^2 := pow_le_pow_left₀ hNonneg hBound 2
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
/-- The finite spheroidal Green response in the future regular chart.
Its physical angular supremum is bounded by the square sum of the
separate radial source integrals, uniformly in the observation radius. -/
theorem real_spheroidal_band_response_bound {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0) {ι : Type*} [Fintype ι]
      {e : ι → AngularCoefficients} (he : Orthonormal ℂ e) (ν : ι → ℝ)
      (hDom : ∀ i, SphericalDomain m (e i))
      (hEig : ∀ i, sphericalOperator m (e i) (hDom i)+kerrModePotential M m (ω:ℂ) (e i) =
        (ν i:ℂ) • e i)
      {L : ℝ} (hL : 1 ≤ L) (hωL : M^2*ω^2 ≤ L^2) (hmL : |(m:ℝ)| ≤ L)
      (hνL : ∀ i, |ν i| ≤ L^2) {J : ℝ → AngularCoefficients} (hJ : Integrable J)
      (y : ℝ),
      let a := fun i => ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(ν i:ℂ)) J y⟫_ℂ
      let u := ∑ i, a i • e i
      (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y u‖ ≤
        ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹) *
          (Real.sqrt ((π^2+8)*L^2/scale m) *
            ((C*(1+Real.log (2*L))^2*(realFrequencyLog M m ω)^2) *
              Real.sqrt (∑ i, (∫ x, ‖⟪e i,J x⟫_ℂ‖)^2))) := by
  obtain ⟨C,hC,hGreen⟩ := kerrModeResponse_real_projected_source_bound hM
  refine ⟨4*C,by positivity,?_⟩
  intro m ω hω hκ ι _ e he ν hDom hEig L hL hωL hmL hνL J hJ y a u
  let R := 1+Real.sqrt (Radial.Entire.radialWeight |ω| (realKappa M (m:ℝ) ω) y)
  let D := 4*C*(1+Real.log (2*L))^2*(realFrequencyLog M m ω)^2
  let K := Real.sqrt ((π^2+8)*L^2/scale m)
  let I := fun i => ∫ x, ‖⟪e i,J x⟫_ℂ‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hDecay (i : ι) (r : ℝ) (hr : 1 < r) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n, r^n*‖e i n‖ ≤ A :=
    angularEigenline_exponential m (-(M:ℂ)^2*(ω:ℂ)^2) (ν i:ℂ) (hDom i) (hEig i) hr
  let f := fun i => polarLift m.natAbs (fun x : ℝ => jacobiSeries m (e i) x)
  let df := fun i => polarSlope m.natAbs (fun x : ℝ => jacobiSeries m (e i) x)
    (fun x : ℝ => deriv (jacobiSeries m (e i)) x)
  have hRad (i : ι) : Radial.Eigenfunction M (m:ℝ) (ω:ℂ)
      (radialSeparation M (m:ℝ) (ω:ℂ) (ν i:ℂ)) (f i) (df i) :=
    jacobiSeries_kerrEigenfunction M m (ω:ℂ) (ν i:ℂ) (e i) (hDom i) (hDecay i) (he.1 i) (hEig i)
  have hBound (i : ι) : R*‖a i‖ ≤ D*I i := by
    have hLog := real_mode_band_log_sq hL hωL hmL (hνL i)
    have hLog' : C*barrierLogFactor |ω| (realKappa M (m:ℝ) ω)
        (Real.sqrt ((radialSeparation M (m:ℝ) (ω:ℂ) (ν i:ℂ)).re+1/4))^2 ≤ D :=
      (mul_le_mul_of_nonneg_left hLog hC.le).trans_eq (by dsimp [D]; ring)
    have hI : 0 ≤ I i := integral_nonneg fun _ => norm_nonneg _
    exact (hGreen (hRad i) hω hκ hJ (e i) y).trans (mul_le_mul_of_nonneg_right hLog' hI)
  have hSqA : 0 ≤ ∑ i, ‖a i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSqI : 0 ≤ ∑ i, (I i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hCoeff : R*Real.sqrt (∑ i, ‖a i‖^2) ≤ D*Real.sqrt (∑ i, (I i)^2) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hD (Real.sqrt_nonneg _))
    rw [mul_pow,mul_pow,Real.sq_sqrt hSqA,Real.sq_sqrt hSqI,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hR (norm_nonneg _)) (hBound i) 2
  have hPolar : ‖sphericalPolarSeries m u‖ ≤ K*Real.sqrt (∑ i, ‖a i‖^2) := by
    apply (ContinuousMap.norm_le_of_nonempty _).mpr
    intro θ
    rw [show sphericalPolarSeries m u θ = _ from
      sphericalPolarSeries_spheroidal_sum m ν hDom hEig hDecay (fun i => (hRad i).cont) a θ]
    refine (Real.le_sqrt_of_sq_le
      (real_spheroidal_band_pointwise_sq m hL hωL he ν hνL hDom hEig a θ.property)).trans_eq ?_
    rw [Real.sqrt_mul (div_nonneg (by positivity : 0 ≤ (π^2+8)*L^2) (scale_pos m).le)]
  apply exteriorPolarProfile_real_of_radialWeight hM m hω hκ y
  change R*‖sphericalPolarSeries m u‖ ≤ K*(D*Real.sqrt (∑ i, (I i)^2))
  calc
    _ ≤ R*(K*Real.sqrt (∑ i, ‖a i‖^2)) := mul_le_mul_of_nonneg_left hPolar hR
    _ = K*(R*Real.sqrt (∑ i, ‖a i‖^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCoeff hK

set_option maxHeartbeats 1400000 in
/-- The band bound with the actual switched source substituted. One
angular graph action and the uncommuted radial supremum suffice on the
right-hand side. -/
theorem realFrequency_band_physical_response_bound_uniform {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R₀ v γ b R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
        (hF : FrameSmooth M F) (hR : 1 ≤ R) (hSupport : R₀+v*b ≤ M+R)
        (m : ℤ) {ω : ℝ} (_hω : ω ≠ 0)
      (_hκ : realKappa M (m:ℝ) ω ≠ 0) {ι : Type*} [Fintype ι]
      {e : ι → AngularCoefficients} (_he : Orthonormal ℂ e) (ν : ι → ℝ)
      (hDom : ∀ i, SphericalDomain m (e i))
      (_hEig : ∀ i, sphericalOperator m (e i) (hDom i)+kerrModePotential M m (ω:ℂ) (e i) =
        (ν i:ℂ) • e i),
      let U := fun x : ℝ => angularMoment (h.components.continuous 0) b (ω:ℂ) m (M+x)
      let Jω := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      let W := fun y => ∑ i, ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(ν i:ℂ)) Jω y⟫_ℂ • e i
      ∃ V : ℝ → AngularCoefficients, Continuous V ∧
        (∀ x > 0, ∃ d : SphericalDomain m (U x),
          ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
            kerrModePotential M m (ω:ℂ) (U x) = V x) ∧
        ∀ {L c A : ℝ}, 1 ≤ L → 0 < c →
          M^2*ω^2 ≤ L^2 → |(m:ℝ)| ≤ L → (∀ i, |ν i| ≤ L^2) →
          (∀ i, c*L^2 ≤ 1+M^2*ω^2+ω^2+ν i) →
          (∀ x ∈ Icc 0 R, ‖U x‖ ≤ A) → ∀ y,
          (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (W y)‖ ≤
            ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹) *
              (Real.sqrt ((π^2+8)/scale m) *
                ((C*(1+Real.log (2*L))^2*(realFrequencyLog M m ω)^2) *
                  (L⁻¹*(2*A+Real.sqrt (Real.log R+4*Real.log L)*
                    (c⁻¹*Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2)))))) := by
  obtain ⟨C,hC,hResp⟩ := real_spheroidal_band_response_bound hM
  refine ⟨C,hC,?_⟩
  intro R₀ v γ b R F G H J E h hF hR hSupport m ω hω hκ ι _ e he ν hDom hEig U Jω W
  obtain ⟨V,hCont,hGraph,hSrc⟩ := h.realFrequency_band_source_bound hM hF hR hSupport
    m ω he hDom hEig
  refine ⟨V,hCont,hGraph,?_⟩
  intro L c A hL hc hωL hmL hνL hLower hU y
  let P := (Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹
  let K := Real.sqrt ((π^2+8)*L^2/scale m)
  let K₀ := Real.sqrt ((π^2+8)/scale m)
  let D := C*(1+Real.log (2*L))^2*(realFrequencyLog M m ω)^2
  let B := 2*A+Real.sqrt (Real.log R+4*Real.log L)*
    (c⁻¹*Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2))
  let N := Real.sqrt (∑ i, (∫ x, ‖⟪e i,Jω x⟫_ℂ‖)^2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hK' : K = K₀*L := by
    change Real.sqrt ((π^2+8)*L^2/scale m) = _
    rw [show (π^2+8)*L^2/scale m = ((π^2+8)/scale m)*L^2 by ring,
      Real.sqrt_mul (div_nonneg (by positivity : 0 ≤ π^2+8) (scale_pos m).le),Real.sqrt_sq hL₀.le]
  change _ ≤ P*(K₀*(D*(L⁻¹*B)))
  calc
    _ ≤ P*(K*(D*N)) := hResp m hω hκ he ν hDom hEig hL hωL hmL hνL
      (h.logarithmicFrequencySource_real_integrable hM m ω) y
    _ ≤ P*(K*(D*((L^2)⁻¹*B))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hSrc hL hc hLower hU) hD) hK) hP
    _ = _ := by rw [hK']; field_simp [hL₀.ne']

/-- Specialize the uniform band estimate to a given smooth Cauchy field. -/
theorem CauchyEstimates.realFrequency_band_physical_response_bound
    {M R₀ v γ b R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
    (hM : 0 < M) (hF : FrameSmooth M F) (hR : 1 ≤ R) (hSupport : R₀+v*b ≤ M+R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) {ω : ℝ} (_hω : ω ≠ 0)
      (_hκ : realKappa M (m:ℝ) ω ≠ 0) {ι : Type*} [Fintype ι]
      {e : ι → AngularCoefficients} (_he : Orthonormal ℂ e) (ν : ι → ℝ)
      (hDom : ∀ i, SphericalDomain m (e i))
      (_hEig : ∀ i, sphericalOperator m (e i) (hDom i)+kerrModePotential M m (ω:ℂ) (e i) =
        (ν i:ℂ) • e i),
      let U := fun x : ℝ => angularMoment (h.components.continuous 0) b (ω:ℂ) m (M+x)
      let Jω := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      let W := fun y => ∑ i, ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(ν i:ℂ)) Jω y⟫_ℂ • e i
      ∃ V : ℝ → AngularCoefficients, Continuous V ∧
        (∀ x > 0, ∃ d : SphericalDomain m (U x),
          ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
            kerrModePotential M m (ω:ℂ) (U x) = V x) ∧
        ∀ {L c A : ℝ}, 1 ≤ L → 0 < c →
          M^2*ω^2 ≤ L^2 → |(m:ℝ)| ≤ L → (∀ i, |ν i| ≤ L^2) →
          (∀ i, c*L^2 ≤ 1+M^2*ω^2+ω^2+ν i) →
          (∀ x ∈ Icc 0 R, ‖U x‖ ≤ A) → ∀ y,
          (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (W y)‖ ≤
            ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹) *
              (Real.sqrt ((π^2+8)/scale m) *
                ((C*(1+Real.log (2*L))^2*(realFrequencyLog M m ω)^2) *
                  (L⁻¹*(2*A+Real.sqrt (Real.log R+4*Real.log L)*
                    (c⁻¹*Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2)))))) := by
  obtain ⟨C,hC,hBand⟩ := realFrequency_band_physical_response_bound_uniform hM
  exact ⟨C,hC,hBand h hF hR hSupport⟩

end
end ExtremalKerr

