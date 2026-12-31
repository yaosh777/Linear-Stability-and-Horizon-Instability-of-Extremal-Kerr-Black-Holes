import ExtremalKerr.AngularRegularEigenfunction
import ExtremalKerr.AngularOrthonormalSum
import ExtremalKerr.AxisymmetricBandEstimate
import ExtremalKerr.ModeWeights
import Mathlib.Analysis.Real.Pi.Bounds

/-! Pointwise bounds for finite real spheroidal spectral bands. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Set Metric Radial
open scoped Topology BigOperators InnerProductSpace ComplexConjugate Real

private theorem polarL2_eq_norm {v : PolarHilbert} {f : ℝ → ℂ}
    (h : v =ᵐ[polarArea] f) : polarL2 f = ‖v‖ := by
  have he : (∫ θ, normSq (v θ) ∂polarArea) = ∫ θ, mass f θ ∂polarMeasure := by
    rw [integral_congr_ae (h.mono (fun _ ht => congrArg normSq ht)),polarArea,
      integral_withDensity_eq_integral_toReal_smul₀ Real.continuous_sin.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))]
      with θ hθ
    rw [ENNReal.toReal_ofReal (sin_range hθ).1.le,smul_eq_mul,mass]
  unfold polarL2
  rw [← he,← norm_sq_Lp_normSq,Real.sqrt_sq (norm_nonneg _)]

private theorem polarFourier_symm_sum_ae {ι : Type*} [Fintype ι] (m : ℤ)
    (a : ι → ℂ) (e : ι → AngularCoefficients) (f : ι → ℝ → ℂ)
    (h : ∀ i, (polarFourier m).symm (e i) =ᵐ[polarArea] f i) :
    (polarFourier m).symm (∑ i, a i • e i) =ᵐ[polarArea] fun t => ∑ i, a i*f i t := by
  classical
  have hTerm (i : ι) : (polarFourier m).symm (a i • e i) =ᵐ[polarArea] fun t => a i*f i t := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (a i) ((polarFourier m).symm (e i)),h i] with t h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,smul_eq_mul]
  rw [map_sum]
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  filter_upwards [ae_all_iff.mpr hTerm] with t ht
  exact Finset.sum_congr rfl (fun i _ => ht i)

private theorem polarFourier_cosineSquared_ae (m : ℤ) (u : AngularCoefficients) :
    (polarFourier m).symm (coefficientCosineSquared m u) =ᵐ[polarArea]
      fun t => (Real.cos t:ℂ)^2*((polarFourier m).symm u) t := by
  change jacobiPolarIsometry m ((jacobiFourier m).symm (coefficientCosineSquared m u)) =ᵐ[polarArea]
    fun t => (Real.cos t:ℂ)^2*jacobiPolarIsometry m ((jacobiFourier m).symm u) t
  rw [show (jacobiFourier m).symm (coefficientCosineSquared m u) =
      jacobiCosineSquared m ((jacobiFourier m).symm u) by
    change (jacobiFourier m).symm (jacobiFourier m
      (jacobiCosineSquared m ((jacobiFourier m).symm u))) = _
    exact (jacobiFourier m).symm_apply_apply _]
  exact jacobiPolarIsometry_cosineSquared m _

/-- Every angular eigenvector decays in the spherical index at all exponential rates. -/
theorem angularEigenline_exponential (m : ℤ) (σ ν : ℂ)
    {u : AngularCoefficients} (hu : SphericalDomain m u)
    (he : sphericalOperator m u hu+σ • coefficientCosineSquared m u = ν • u)
    {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, r^n*‖u n‖ ≤ C := by
  let S : Submodule ℂ AngularCoefficients := ℂ ∙ u
  let A : S →L[ℂ] S := ν • ContinuousLinearMap.id ℂ S
  have hA (v : S) (n : ℕ) :
      (A v : AngularCoefficients) n = (sphericalValue m n:ℂ)*(v : AngularCoefficients) n+
        σ*coefficientCosineSquared m (v : AngularCoefficients) n := by
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp v.property
    have hCoeff := congrArg (fun w : AngularCoefficients => w n) he
    simp only [lp.coeFn_add,Pi.add_apply,sphericalOperator_apply,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul] at hCoeff
    change (ν • (v : AngularCoefficients)) n = _
    rw [← hb,map_smul]
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    linear_combination -b*hCoeff
  obtain ⟨C,hC,h⟩ := angularInvariant_exponential m σ A hA hr
  refine ⟨C*‖u‖,mul_nonneg hC (norm_nonneg _),?_⟩
  exact h ⟨u,Submodule.mem_span_singleton_self u⟩

set_option maxHeartbeats 1800000 in
/-- A finite real spheroidal band has the pointwise bound with squared
scale (L^2/(1+|m|)). The band may be replaced by any subset of its
orthonormal eigenvectors, with the same constant. -/
theorem real_spheroidal_band_pointwise_sq {ι : Type*} [Fintype ι] (m : ℤ)
    {M ω L : ℝ} (hL : 1 ≤ L) (hω : M^2*ω^2 ≤ L^2)
    {e : ι → AngularCoefficients} (he : Orthonormal ℂ e)
    (ν : ι → ℝ) (hν : ∀ i, |ν i| ≤ L^2)
    (hDom : ∀ i, SphericalDomain m (e i))
    (hEig : ∀ i, sphericalOperator m (e i) (hDom i)+
      kerrAngularPerturbation M (coefficientCosineSquared m) (ω:ℂ) (e i) = (ν i:ℂ) • e i)
    (a : ι → ℂ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    ‖∑ i, a i*polarLift m.natAbs (fun x : ℝ => jacobiSeries m (e i) x) θ‖^2 ≤
      (π^2+8)*L^2/scale m*(∑ i, ‖a i‖^2) := by
  classical
  have hDecay (i : ι) (r : ℝ) (hr : 1 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, r^n*‖e i n‖ ≤ C :=
    angularEigenline_exponential m (-(M:ℂ)^2*(ω:ℂ)^2) (ν i:ℂ) (hDom i) (hEig i) hr
  let p := fun i (x : ℝ) => jacobiSeries m (e i) x
  let q := fun i (x : ℝ) => deriv (jacobiSeries m (e i)) x
  let fᵢ := fun i => polarLift m.natAbs (p i)
  let dfᵢ := fun i => polarSlope m.natAbs (p i) (q i)
  let P := fun x : ℝ => ∑ i, a i*p i x
  let Q := fun x : ℝ => ∑ i, a i*q i x
  let f := polarLift m.natAbs P
  let df := polarSlope m.natAbs P Q
  let G := fun t : ℝ => (∑ i, (a i*(ν i:ℂ))*fᵢ i t)+((M^2*ω^2:ℝ):ℂ)*(Real.cos t:ℂ)^2*f t
  let u := ∑ i, a i • e i
  let uν := ∑ i, (a i*(ν i:ℂ)) • e i
  let w := uν+((M^2*ω^2:ℝ):ℂ) • coefficientCosineSquared m u
  have hP (i : ι) : Continuous (fun t : ℝ => p i (Real.cos t)) ∧
      Continuous (fun t : ℝ => q i (Real.cos t)) ∧
      (polarFourier m).symm (e i) =ᵐ[polarArea] fᵢ i := by
    obtain ⟨ha,hRep⟩ := jacobiFourier_analytic m (e i) (hDecay i)
    have hBall (t : ℝ) : (Real.cos t:ℂ) ∈ ball 0 2 := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      exact (abs_le.mpr (Real.cos_mem_Icc t)).trans_lt (by norm_num)
    have hArg : Continuous (fun t : ℝ => (Real.cos t:ℂ)) :=
      continuous_ofReal.comp Real.continuous_cos
    have hp' : Continuous (jacobiSeries m (e i) ∘ fun t : ℝ => (Real.cos t:ℂ)) :=
      continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (f := fun y : ℝ => (Real.cos y:ℂ))
          (ha _ (hBall t)).continuousAt (hArg.continuousAt (x := t))
    have hq' : Continuous (deriv (jacobiSeries m (e i)) ∘ fun t : ℝ => (Real.cos t:ℂ)) :=
      continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (f := fun y : ℝ => (Real.cos y:ℂ))
          (ha.deriv _ (hBall t)).continuousAt (hArg.continuousAt (x := t))
    refine ⟨hp',hq',?_⟩
    change polarProfileVector ((jacobiFourier m).symm (e i)) =ᵐ[polarArea] _
    filter_upwards [polarProfileVector_ae ((jacobiFourier m).symm (e i)),cosinePoint_ae hRep]
      with t ht hx
    rw [ht,hx]
    rfl
  have hRP : Continuous (fun t => P (Real.cos t)) := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (hP i).1)
  have hRQ : Continuous (fun t => Q (Real.cos t)) := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (hP i).2.1)
  have hCf : Continuous f := (continuous_ofReal.comp Real.continuous_sin).pow _ |>.mul hRP
  have hCdf := polarSlope_continuous_of_cosine m.natAbs hRP hRQ
  have hCfᵢ (i : ι) : Continuous (fᵢ i) :=
    ((continuous_ofReal.comp Real.continuous_sin).pow _).mul (hP i).1
  have hCG : Continuous G :=
    (continuous_finsetSum _ (fun i _ => continuous_const.mul (hCfᵢ i))).add
      ((continuous_const.mul ((continuous_ofReal.comp Real.continuous_cos).pow 2)).mul hCf)
  have hI := polarLift_finite_energy_of_cosine m hRP hRQ
  have hFsum (t : ℝ) : f t = ∑ i, a i*fᵢ i t := by
    simp only [f,P,fᵢ,polarLift,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hDsum (t : ℝ) : df t = ∑ i, a i*dfᵢ i t := by
    simp only [df,P,Q,dfᵢ,polarSlope,Finset.mul_sum,← Finset.sum_sub_distrib,mul_sub]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hE (i : ι) : Eigenfunction M (m:ℝ) (ω:ℂ)
      ((ν i:ℂ)+(M:ℂ)^2*(ω:ℂ)^2-2*M*(m:ℝ)*ω) (fᵢ i) (dfᵢ i) :=
    jacobiSeries_kerrEigenfunction M m (ω:ℂ) (ν i:ℂ) (e i) (hDom i) (hDecay i) (he.1 i) (hEig i)
  have hD (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt f (df t) t := by
    simp only [show f = (fun s => ∑ i, a i*fᵢ i s) from funext hFsum,hDsum]
    exact HasDerivAt.fun_sum (fun i _ => ((hE i).first t ht).const_mul (a i))
  have hEq (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt (angularMomentum df)
      ((((m:ℝ)^2/Real.sin t:ℝ):ℂ)*f t-(Real.sin t:ℂ)*G t) t := by
    have hOne (i : ι) : HasDerivAt (angularMomentum (dfᵢ i))
        ((((m:ℝ)^2/Real.sin t:ℝ):ℂ)*fᵢ i t-
          (Real.sin t:ℂ)*((ν i:ℂ)+((M^2*ω^2:ℝ):ℂ)*(Real.cos t:ℂ)^2)*fᵢ i t) t := by
      convert (hE i).equation t ht using 1
      unfold angularRhs
      push_cast
      have hTrig : (Real.sin t:ℂ)^2+(Real.cos t:ℂ)^2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq t
      simp only [Complex.ofReal_sin,Complex.ofReal_cos] at hTrig
      linear_combination -(M:ℂ)^2*(ω:ℂ)^2*Complex.sin (t:ℂ)*fᵢ i t*hTrig
    convert HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => (hOne i).const_mul (a i)) using 1
    · funext s
      simp only [angularMomentum,hDsum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    · simp only [G,hFsum,mul_add,mul_sub,Finset.mul_sum,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hFrep : (polarFourier m).symm u =ᵐ[polarArea] f := by
    simpa only [u,← hFsum] using polarFourier_symm_sum_ae m a e fᵢ (fun i => (hP i).2.2)
  have hνrep : (polarFourier m).symm uν =ᵐ[polarArea] fun t => ∑ i, (a i*(ν i:ℂ))*fᵢ i t :=
    polarFourier_symm_sum_ae m (fun i => a i*(ν i:ℂ)) e fᵢ (fun i => (hP i).2.2)
  have hCW : (polarFourier m).symm (coefficientCosineSquared m u) =ᵐ[polarArea]
      fun t => (Real.cos t:ℂ)^2*f t := by
    filter_upwards [polarFourier_cosineSquared_ae m u,hFrep] with t ht hF
    rw [ht,hF]
  have hWrep : (polarFourier m).symm w =ᵐ[polarArea] G := by
    simp only [w,map_add,map_smul]
    filter_upwards [Lp.coeFn_add ((polarFourier m).symm uν)
        (((M^2*ω^2:ℝ):ℂ) • (polarFourier m).symm (coefficientCosineSquared m u)),
      Lp.coeFn_smul ((M^2*ω^2:ℝ):ℂ) ((polarFourier m).symm (coefficientCosineSquared m u)),
      hνrep,hCW] with t h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul]
    unfold G
    ring
  have hMassF : polarL2 f = ‖u‖ := (polarL2_eq_norm hFrep).trans ((polarFourier m).symm.norm_map _)
  have hMassG : polarL2 G = ‖w‖ := (polarL2_eq_norm hWrep).trans ((polarFourier m).symm.norm_map _)
  have hW : ‖w‖ ≤ (2*L^2)*‖u‖ := by
    have hNu : ‖uν‖ ≤ L^2*‖u‖ := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [show uν = ∑ i, (a i*(ν i:ℂ)) • e i by rfl,orthonormal_sum_norm_sq he,
        mul_pow,show u = ∑ i, a i • e i by rfl,orthonormal_sum_norm_sq he,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (‖a i‖)]
      exact (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hν i) (norm_nonneg _)) _).trans_eq (mul_pow _ _ _)
    have hPot : ‖((M^2*ω^2:ℝ):ℂ) • coefficientCosineSquared m u‖ ≤ L^2*‖u‖ := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      have hCos : ‖coefficientCosineSquared m u‖ ≤ ‖u‖ := by
        simpa only [one_mul] using
          (coefficientCosineSquared m).le_of_opNorm_le (coefficientCosineSquared_norm_le m) u
      exact mul_le_mul hω hCos (norm_nonneg _) (sq_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add hNu hPot).trans_eq (by ring))
  have hL₀ := zero_lt_one.trans_le hL
  have hCoeff : ‖u‖^2 = ∑ i, ‖a i‖^2 := orthonormal_sum_norm_sq he _
  rw [← hFsum,← hCoeff]
  by_cases hm : m = 0
  · have hEq₀ (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt (angularMomentum df)
        (-((Real.sin t:ℂ)*G t)) t := by
      simpa [hm] using hEq t ht
    have hhπ : L⁻¹ ≤ π := (inv_le_one₀ hL₀).mpr hL |>.trans (by linarith [Real.pi_gt_three])
    have hBound := axisymmetric_polar_pointwise_sq hCf.continuousOn hCdf.continuousOn
      hCG.continuousOn hD hEq₀ (inv_pos.mpr hL₀) hhπ hθ
    rw [hMassF,hMassG] at hBound
    have hSep : L⁻¹*‖w‖ ≤ L⁻¹*((2*L^2)*‖u‖) :=
      mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr hL₀.le)
    have hSq : 2*(L⁻¹*‖w‖)^2 ≤ 2*(L⁻¹*((2*L^2)*‖u‖))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSep 2) (by norm_num)
    calc
      _ ≤ (π/L⁻¹)^2*‖u‖^2+2*(L⁻¹*((2*L^2)*‖u‖))^2 :=
        hBound.trans (add_le_add (le_refl _) hSq)
      _ = _ := by rw [hm,scale,Int.cast_zero,abs_zero,add_zero,div_one]; field_simp; ring
  · have hmR : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hmAbs : 1 ≤ |(m:ℝ)| := by
      rw [← Int.cast_abs,← Nat.cast_natAbs]
      exact_mod_cast (show 1 ≤ m.natAbs from Int.natAbs_pos.mpr hm)
    have hPole : f 0 = 0 := by
      simp only [f,polarLift,Real.sin_zero,Complex.ofReal_zero,zero_pow (Int.natAbs_pos.mpr hm).ne',
        zero_mul]
    have hEnergy := polar_energy_le_polarL2_mul hCf.continuousOn hCG.continuousOn
      (polar_energy_pairing hCf.continuousOn hCdf.continuousOn hCG.continuousOn hD hEq hI)
    rw [hMassF,hMassG] at hEnergy
    have hEnergy' : energy (m:ℝ) f df ≤ 2*L^2*‖u‖^2 := by
      exact (hEnergy.trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _))).trans_eq (by ring)
    have hRatio : 2 / |(m:ℝ)| ≤ (π^2+8)/scale m := by
      rw [div_le_div_iff₀ (abs_pos.mpr hmR) (scale_pos m),scale]
      nlinarith only [hmAbs,mul_nonneg (sq_nonneg π) (abs_nonneg (m:ℝ))]
    calc
      _ ≤ (energy (m:ℝ) f df) / |(m:ℝ)| :=
        polar_pointwise_sq_le_energy_div_abs hmR hCf.continuousOn hCdf.continuousOn hD hI hPole hθ
      _ ≤ (2*L^2*‖u‖^2) / |(m:ℝ)| := div_le_div_of_nonneg_right hEnergy' (abs_nonneg _)
      _ = (2 / |(m:ℝ)|)*(L^2*‖u‖^2) := by ring
      _ ≤ ((π^2+8)/scale m)*(L^2*‖u‖^2) :=
        mul_le_mul_of_nonneg_right hRatio (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring

end
end ExtremalKerr.AngularSpectral

