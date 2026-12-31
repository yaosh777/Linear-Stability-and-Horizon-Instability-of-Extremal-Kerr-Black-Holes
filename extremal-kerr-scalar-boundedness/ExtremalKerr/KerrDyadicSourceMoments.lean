import ExtremalKerr.KerrRealDyadicIntegral
import ExtremalKerr.KerrFrequencyStripSource
import Mathlib.MeasureTheory.Integral.Prod

/-! Low-order spacetime estimates for the actual switched Kerr source. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set AngularSpectral Radial.Entire Chart
open scoped Real Topology
attribute [local instance] positivePeriod kerrPolarAreaFinite

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

private theorem integral_sq_le_length_mul_integral_sq {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) :
    (∫ x in a..b, f x)^2 ≤ (b-a)*(∫ x in a..b, (f x)^2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hf.continuousOn
  have hF : MemLp f (ENNReal.ofReal 2) μ := by
    apply MemLp.of_bound hf.aestronglyMeasurable A
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with x hx
    exact hA x (Ioc_subset_Icc_self hx)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall hf₀) (Eventually.of_forall fun _ => zero_le_one) hF
    (memLp_const (1:ℝ))
  have hCS' : (∫ x in a..b, f x) ≤ Real.sqrt (∫ x in a..b, (f x)^2)*Real.sqrt (b-a) := by
    simpa only [μ,mul_one,Real.rpow_two,Real.one_rpow,one_pow,← Real.sqrt_eq_rpow,
      ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const,smul_eq_mul] using hCS
  calc
    _ ≤ (Real.sqrt (∫ x in a..b, (f x)^2)*Real.sqrt (b-a))^2 :=
      pow_le_pow_left₀ (intervalIntegral.integral_nonneg hab (fun x _ => hf₀ x)) hCS' 2
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)),
        Real.sq_sqrt (sub_nonneg.mpr hab),mul_comm]

private def sourceAngularProfile {A : Field} (hA : Joint A) (M : ℝ) (m : ℤ)
    (x t : ℝ) : AngularCoefficients :=
  polarCoefficients m (azimuthPolar hA m (t,M+x))

private theorem continuous_sourceAngularProfile {A : Field} (hA : Joint A) (M : ℝ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ => sourceAngularProfile hA M m p.1 p.2) :=
  (polarCoefficients m).continuous.comp ((azimuthPolar hA m).continuous.comp
    (continuous_snd.prodMk (continuous_const.add continuous_fst)))

/-- The \(L^2\) norm of the azimuthally projected source on the fixed
switch cylinder, using the complete polar Hilbert space. -/
def angularSourceL2 {A : Field} (hA : Joint A) (M R : ℝ) (m : ℤ) : ℝ :=
  Real.sqrt (∫ x in (0:ℝ)..R, ∫ t in (0:ℝ)..2, ‖sourceAngularProfile hA M m x t‖^2)

theorem angularSourceL2_nonneg {A : Field} (hA : Joint A) (M R : ℝ) (m : ℤ) :
    0 ≤ angularSourceL2 hA M R m := Real.sqrt_nonneg _

private theorem angularSourceL2_sq {A : Field} (hA : Joint A) (M R : ℝ) (m : ℤ) (hR : 0 ≤ R) :
    angularSourceL2 hA M R m ^ 2 =
      ∫ x in (0:ℝ)..R, ∫ t in (0:ℝ)..2, ‖sourceAngularProfile hA M m x t‖^2 := by
  apply Real.sq_sqrt
  exact intervalIntegral.integral_nonneg hR fun _ _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _

private theorem rectangular_integral_swap {f : ℝ → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : Continuous (Function.uncurry f)) :
    (∫ t in (0:ℝ)..2, ∫ x in (0:ℝ)..R, f x t) = ∫ x in (0:ℝ)..R, ∫ t in (0:ℝ)..2, f x t := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 R)
  let ν := (volume : Measure ℝ).restrict (Icc 0 2)
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simpa only [μ,ν,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)] using
    (integral_integral_swap (f := f) hi).symm

private theorem angularMoment_norm_sq_le {A : Field} (hA : Joint A)
    (m : ℤ) (ω r : ℝ) :
    ‖angularMoment hA 2 (ω:ℂ) m r‖^2 ≤
      2*(∫ t in (0:ℝ)..2, ‖polarCoefficients m (azimuthPolar hA m (t,r))‖^2) := by
  have hc : Continuous (fun t : ℝ => ‖polarCoefficients m (azimuthPolar hA m (t,r))‖) :=
    ((polarCoefficients m).continuous.comp
    ((azimuthPolar hA m).continuous.comp (continuous_id.prodMk continuous_const))).norm
  have hBound : ‖angularMoment hA 2 (ω:ℂ) m r‖ ≤
      ∫ t in (0:ℝ)..2, ‖polarCoefficients m (azimuthPolar hA m (t,r))‖ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),← integral_Icc_eq_integral_Ioc]
    unfold angularMoment
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae (Eventually.of_forall fun t => ?_)
    rw [norm_smul,mul_assoc,← Complex.ofReal_mul,norm_exp_I_mul_ofReal,one_mul]
  have hCS := integral_sq_le_length_mul_integral_sq (a := 0) (b := 2)
    (by norm_num) hc (fun _ => norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans (by simpa only [sub_zero] using hCS)

private theorem continuous_source_slice_left {E : Type*} [TopologicalSpace E]
    {f : ℝ → ℝ → E} (hf : Continuous (Function.uncurry f)) (t : ℝ) :
    Continuous (fun s => f s t) :=
  hf.comp (f := fun s : ℝ => (s,t)) (continuous_id.prodMk continuous_const)

private theorem continuous_source_slice_right {E : Type*} [TopologicalSpace E]
    {f : ℝ → ℝ → E} (hf : Continuous (Function.uncurry f)) (s : ℝ) :
    Continuous (fun t => f s t) :=
  hf.comp (f := fun t : ℝ => (s,t)) (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 1550000 in
private theorem CauchyEstimates.angularSource_radial_sup_bound
    {M R₀ v γ R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E)
    (hF : FrameSmooth M F) (hR : 0 ≤ R) (hSupport : R₀+v*2 < M+R)
    (hShell : M < M+R) (m : ℤ) (ω : ℝ) {x : ℝ} (hx : x ∈ Icc 0 R) :
    ‖angularMoment (h.components.continuous 0) 2 (ω:ℂ) m (M+x)‖ ≤
      Real.sqrt (2*R)*angularSourceL2 (h.components.continuous 2) M R m := by
  let A := sourceAngularProfile (h.components.continuous 0) M m
  let B := sourceAngularProfile (h.components.continuous 2) M m
  have hA : Continuous (Function.uncurry A) :=
    continuous_sourceAngularProfile (h.components.continuous 0) M m
  have hB : Continuous (Function.uncurry B) :=
    continuous_sourceAngularProfile (h.components.continuous 2) M m
  have hZero (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 2) : A R t = 0 := by
    have hPolar : azimuthPolar (h.components.continuous 0) m (t,M+R) = 0 := by
      apply polar_ext_of_interior
      intro θ hθ
      have hZ : J 0 t (M+R) θ = 0 := by
        ext1 a
        induction a using QuotientAddGroup.induction_on with
        | _ a => exact h.source_exterior_zero ht.1 ht.2.le hShell hθ hSupport a
      rw [azimuthPolar_apply,hZ]
      exact (coeffCLM m).map_zero
    simp only [A,sourceAngularProfile,hPolar,map_zero]
  have hPt (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 2) :
      ‖A x t‖^2 ≤ R*(∫ s in (0:ℝ)..R, ‖B s t‖^2) := by
    have hAc := continuous_source_slice_left hA t
    have hBc := continuous_source_slice_left hB t
    have hDeriv (s : ℝ) (hs : s ∈ Ioo x R) : HasDerivAt (fun u => A u t) (B s t) s := by
      have hf := hF.angularSource_radial_deriv h.components m ht.1
        (lt_add_of_pos_right M (hx.1.trans_lt hs.1))
      have hg := hf.hasFDerivAt.comp s ((hasDerivAt_id' s).const_add M).hasFDerivAt
      have hd := hg.hasDerivAt
      change HasDerivAt (fun u => A u t) (((1:ℝ) • (1:ℝ)) • B s t) s at hd
      simpa only [one_smul] using hd
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hAc.continuousOn
      hDeriv (hBc.intervalIntegrable x R)
    rw [hZero t ht,zero_sub] at hEq
    have hBound := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s => B s t) hx.2
    rw [hEq,norm_neg] at hBound
    have hLarge := hBound.trans (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
      (Eventually.of_forall fun _ => norm_nonneg _) (hBc.norm.intervalIntegrable 0 R))
    have hCS := integral_sq_le_length_mul_integral_sq hR hBc.norm (fun _ => norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hLarge 2).trans (by simpa only [sub_zero] using hCS)
  have hContB : Continuous (fun t => ∫ s in (0:ℝ)..R, ‖B s t‖^2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((hB.comp (continuous_snd.prodMk continuous_fst)).norm.pow 2)
  have hb : (∫ t in (0:ℝ)..2, ‖A x t‖^2) ≤ ∫ t in (0:ℝ)..2, R*(∫ s in (0:ℝ)..R, ‖B s t‖^2) :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 2)
      (((continuous_source_slice_right hA x).norm.pow 2).intervalIntegrable 0 2)
      ((hContB.const_mul R).intervalIntegrable 0 2) hPt
  have hB₂ : Continuous (Function.uncurry (fun s t => ‖B s t‖^2)) :=
    (continuous_pow 2).comp hB.norm
  rw [intervalIntegral.integral_const_mul,rectangular_integral_swap hR hB₂,
    ← angularSourceL2_sq (h.components.continuous 2) M R m hR] at hb
  have hMω := angularMoment_norm_sq_le (h.components.continuous 0) m ω (M+x)
  change ‖angularMoment (h.components.continuous 0) 2 (ω:ℂ) m (M+x)‖^2 ≤
    2*(∫ t in (0:ℝ)..2, ‖A x t‖^2) at hMω
  apply le_of_sq_le_sq (hb := mul_nonneg (Real.sqrt_nonneg _) (angularSourceL2_nonneg _ _ _ _))
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*R)]
  exact hMω.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))


set_option maxHeartbeats 1500000 in
/-- Three low-order source norms control the radial supremum and the shifted
angular action in the dyadic estimate. The radius leaves room for the support. -/
theorem CauchyEstimates.realDyadicSourceBudget_of_angularSourceL2
    {M R : ℝ} (hM : 0 < M) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (_hF : FrameSmooth M F)
        (_hSupport : R₀+v*2 < M+R) {energy : ℤ → ℝ},
      (∀ m,
        angularSourceL2 (h.components.continuous 2) M R m ≤ energy m ∧
        angularSourceL2 (h.components.continuous 3) M R m ≤ energy m ∧
        angularSourceL2 (A := fun t r θ => J 0 t r θ-J 6 t r θ)
          ((h.components.continuous 0).sub (h.components.continuous 6)) M R m ≤ energy m) →
      h.RealDyadicSourceBudget R (fun m => C*energy m) := by
  let K := 2*(1+M)
  let q := 1+2*M^2
  let C := 2*Real.sqrt (2*R)+K^2*Real.sqrt (Real.log R+4*Real.log K+4)*
    (2*Real.sqrt (1+q^2))
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hq : 0 ≤ q := by dsimp [q]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro R₀ v γ F G H J E h hF hSupport energy hE m ω _ _
  let A := Real.sqrt (2*R)*energy m
  let hB : Joint (fun t s θ => J 0 t s θ-J 6 t s θ) :=
    (h.components.continuous 0).sub (h.components.continuous 6)
  let B := fun x : ℝ => angularMoment hB 2 (ω:ℂ) m (M+x)
  let T₂ := fun x : ℝ => angularMoment (h.components.continuous 3) 2 (ω:ℂ) m (M+x)
  let V := fun x : ℝ => B x-((1+M^2:ℝ):ℂ) • T₂ x+
    (M:ℂ)^2 • coefficientCosineSquared m (T₂ x)
  have hBC : Continuous B := (angularMoment_continuous hB 2 (ω:ℂ) m).comp
    (continuous_const.add continuous_id)
  have hTC : Continuous T₂ := (angularMoment_continuous (h.components.continuous 3) 2 (ω:ℂ) m).comp
    (continuous_const.add continuous_id)
  have hVC : Continuous V := (hBC.sub (hTC.const_smul ((1+M^2:ℝ):ℂ))).add
    (((coefficientCosineSquared m).continuous.comp hTC).const_smul ((M:ℂ)^2))
  have hA (x : ℝ) (hx : x ∈ Icc 0 R) :
      ‖angularMoment (h.components.continuous 0) 2 (ω:ℂ) m (M+x)‖ ≤ A :=
    (h.angularSource_radial_sup_bound hF hR₀ hSupport
      (lt_add_of_pos_right M (zero_lt_one.trans_le hR)) m ω hx).trans
      (mul_le_mul_of_nonneg_left (hE m).1 (Real.sqrt_nonneg _))
  have hSup : SourceCylinderSupport M (max (M+1) (R₀+v*2))
      (Chart.source M timeCutoff (lift F)) := by
    intro x hx
    exact (h.components.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1.1 hx.1.2.1 hx.1.2.2.1).symm.trans
      (h.sourceCylinderSupport hx)
  refine ⟨A,V,hA,hVC,fun x hx => ?_,?_⟩
  · exact hF.angularMoment_shifted_low_order h.components hSup m ω (lt_add_of_pos_right M hx)
  let eB := fun x => ∫ t in (0:ℝ)..2, ‖sourceAngularProfile hB M m x t‖^2
  let eT := fun x => ∫ t in (0:ℝ)..2, ‖sourceAngularProfile (h.components.continuous 3) M m x t‖^2
  have hEBC : Continuous eB := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (continuous_sourceAngularProfile hB M m).norm.pow 2
  have hETC : Continuous eT := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (continuous_sourceAngularProfile (h.components.continuous 3) M m).norm.pow 2
  have hNorm (x : ℝ) : ‖V x‖ ≤ ‖B x‖+q*‖T₂ x‖ := by
    have hCos := ((coefficientCosineSquared m).le_opNorm (T₂ x)).trans
      (by simpa using mul_le_mul_of_nonneg_right (coefficientCosineSquared_norm_le m) (norm_nonneg (T₂ x)))
    calc
      _ ≤ (‖B x‖+‖((1+M^2:ℝ):ℂ) • T₂ x‖)+‖(M:ℂ)^2 • coefficientCosineSquared m (T₂ x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖B x‖+(1+M^2)*‖T₂ x‖)+M^2*‖T₂ x‖ := by
        simp only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 1+M^2),
          norm_pow,Real.norm_eq_abs,sq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hCos (sq_nonneg M))
      _ = _ := by dsimp only [q]; ring
  have hPoint (x : ℝ) : ‖V x‖^2 ≤ 4*eB x+(4*q^2)*eT x := by
    have h1 := angularMoment_norm_sq_le hB m ω (M+x)
    have h2 := angularMoment_norm_sq_le (h.components.continuous 3) m ω (M+x)
    calc
      _ ≤ (‖B x‖+q*‖T₂ x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (hNorm x) 2
      _ ≤ 2*‖B x‖^2+(2*q^2)*‖T₂ x‖^2 := by nlinarith only [sq_nonneg (‖B x‖-q*‖T₂ x‖)]
      _ ≤ _ := by
        change ‖B x‖^2 ≤ 2*eB x at h1
        change ‖T₂ x‖^2 ≤ 2*eT x at h2
        exact (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  have hInt : (∫ x in (0:ℝ)..R, ‖V x‖^2) ≤ ∫ x in (0:ℝ)..R, 4*eB x+(4*q^2)*eT x :=
    intervalIntegral.integral_mono_on hR₀ ((hVC.norm.pow 2).intervalIntegrable 0 R)
      (((hEBC.const_mul 4).add (hETC.const_mul (4*q^2))).intervalIntegrable 0 R)
      (fun x _ => hPoint x)
  rw [intervalIntegral.integral_add ((hEBC.const_mul 4).intervalIntegrable 0 R)
      ((hETC.const_mul (4*q^2)).intervalIntegrable 0 R),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,← angularSourceL2_sq hB M R m hR₀,
    ← angularSourceL2_sq (h.components.continuous 3) M R m hR₀] at hInt
  have hE₀ : 0 ≤ energy m := (angularSourceL2_nonneg _ _ _ _).trans (hE m).1
  have hResult : Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2) ≤ 2*Real.sqrt (1+q^2)*energy m := by
    apply (Real.sqrt_le_left (by positivity)).2
    have hBound := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (angularSourceL2_nonneg _ _ _ _) (hE m).2.2 2)
        (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (angularSourceL2_nonneg _ _ _ _) (hE m).2.1 2)
        (by positivity : 0 ≤ 4*q^2))
    refine hInt.trans (hBound.trans_eq ?_)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+q^2)]
    ring
  have hUB := mul_le_mul_of_nonneg_left hResult
    (by positivity : 0 ≤ K^2*Real.sqrt (Real.log R+4*Real.log K+4))
  exact (add_le_add le_rfl hUB).trans_eq (by dsimp only [C,A]; ring)


private def sourceCylinderL2Measure (R : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  (((volume : Measure ℝ).restrict (Icc 0 R)).prod ((volume : Measure ℝ).restrict (Icc 0 2))).prod polarArea

private def sourceCylinderRing (M : ℝ) (A : Field) (p : (ℝ × ℝ) × ℝ) : RingField :=
  A p.1.2 (M+p.1.1) (clampPolar p.2)

/-- The nonprojected \(L^2\) norm on the switch cylinder with normalized
azimuthal measure. -/
def sourceCylinderL2 (M R : ℝ) (A : Field) : ℝ :=
  fullSize (sourceCylinderL2Measure R) (sourceCylinderRing M A)

private theorem sourceAngularProfile_norm_sq {A : Field} (hA : Joint A) (M : ℝ)
    (m : ℤ) (x t : ℝ) :
    ‖sourceAngularProfile hA M m x t‖^2 =
      ∫ θ, ‖coeff (sourceCylinderRing M A ((x,t),θ)) m‖^2 ∂polarArea := by
  let p := azimuthPolar hA m (t,M+x)
  change ‖polarFourier m (continuousPolarToLp p)‖^2 = _
  rw [LinearIsometryEquiv.norm_map,norm_sq_Lp_normSq]
  apply integral_congr_ae
  filter_upwards [continuousPolarToLp_ae p] with θ hθ
  rw [hθ,normSq_eq_norm_sq]
  rfl

set_option maxHeartbeats 1000000 in
/-- Axial Parseval on the switch cylinder gives the square-summable budget
of the full projected spacetime norms. -/
theorem angularSourceL2_budget {A : Field} (hA : Joint A) (M R : ℝ) (hR : 0 ≤ R) :
    SquareBudget (fun m => angularSourceL2 hA M R m) (sourceCylinderL2 M R A) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 R)
  let ν := (volume : Measure ℝ).restrict (Icc 0 2)
  let D := sourceCylinderRing M A
  have hD : Continuous D := hA.comp (continuous_fst.snd.prodMk
    ((continuous_const.add continuous_fst.fst).prodMk
      (continuous_subtype_val.comp (clampPolar.continuous.comp continuous_snd))))
  have hE := meanSquare_continuous.comp hD
  let S := (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) 2) ×ˢ Icc (0:ℝ) Real.pi
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hE.continuousOn
  have hxt : ∀ᵐ p ∂μ.prod ν, p ∈ Icc (0:ℝ) R ×ˢ Icc (0:ℝ) 2 := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hAE : ∀ᵐ p ∂(μ.prod ν).prod polarArea, p ∈ S := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hS.measurableSet).2
    filter_upwards [hxt] with p hp
    exact polarArea_ae_polarInterval.mono (fun θ hθ => ⟨hp,Ioo_subset_Icc_self hθ⟩)
  have hFinite : FiniteEnergy ((μ.prod ν).prod polarArea) D := ⟨hD.aestronglyMeasurable,
    (integrable_const B).mono' hE.aestronglyMeasurable (hAE.mono hB)⟩
  have hEq (m : ℤ) : angularSourceL2 hA M R m = axialSize ((μ.prod ν).prod polarArea) D m := by
    have hAxis₀ : 0 ≤ axialSize ((μ.prod ν).prod polarArea) D m := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ (angularSourceL2_nonneg _ _ _ _) hAxis₀).mp
    rw [angularSourceL2_sq _ _ _ _ hR,axialSize_sq,
      integral_prod _ (hFinite.mode_int m),integral_prod _ (hFinite.mode_int m).integral_prod_left]
    simp only [μ,ν,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),axialDensity,D,
      sourceAngularProfile_norm_sq]
  simpa only [hEq,sourceCylinderL2,sourceCylinderL2Measure,μ,ν,D] using hFinite.budget

/-- A cylinder norm containing the radial derivative, the second time derivative
and the shifted spherical Laplacian of the switched source. -/
def dyadicSourceL2 (M R : ℝ) (J : Fin 7 → Field) : ℝ :=
  Real.sqrt (sourceCylinderL2 M R (J 2)^2+sourceCylinderL2 M R (J 3)^2+
    sourceCylinderL2 M R (fun t r θ => J 0 t r θ-J 6 t r θ)^2)

set_option maxHeartbeats 950000 in
/-- The actual switching source has a dyadic budget controlled by low-order
spacetime norms on the switch cylinder. -/
theorem CauchyEstimates.realDyadicSourceBudget_of_L2 {M R : ℝ} (hM : 0 < M) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (_hF : FrameSmooth M F)
        (_hSupport : R₀+v*2 < M+R),
      ∃ budget, SquareBudget budget (C*dyadicSourceL2 M R J) ∧ h.RealDyadicSourceBudget R budget := by
  obtain ⟨C,hC,hL2⟩ := CauchyEstimates.realDyadicSourceBudget_of_angularSourceL2 hM hR
  refine ⟨C,hC,?_⟩
  intro R₀ v γ F G H J E h hF hSupport
  let B : Field := fun t r θ => J 0 t r θ-J 6 t r θ
  let hB : Joint B := (h.components.continuous 0).sub (h.components.continuous 6)
  let a := fun m => angularSourceL2 (h.components.continuous 2) M R m
  let b := fun m => angularSourceL2 (h.components.continuous 3) M R m
  let c := fun m => angularSourceL2 hB M R m
  let energy := fun m => Real.sqrt (a m^2+b m^2+c m^2)
  have ha := angularSourceL2_budget (h.components.continuous 2) M R (zero_le_one.trans hR)
  have hb := angularSourceL2_budget (h.components.continuous 3) M R (zero_le_one.trans hR)
  have hc := angularSourceL2_budget hB M R (zero_le_one.trans hR)
  have hEnergy : SquareBudget energy (dyadicSourceL2 M R J) := by
    refine ⟨Real.sqrt_nonneg _,fun _ => Real.sqrt_nonneg _,?_⟩
    intro s
    have he (m : ℤ) : energy m ^ 2 = a m^2+b m^2+c m^2 := Real.sq_sqrt (by positivity)
    simp only [he,dyadicSourceL2,Finset.sum_add_distrib]
    rw [Real.sq_sqrt (by positivity)]
    exact add_le_add (add_le_add (ha.2.2 s) (hb.2.2 s)) (hc.2.2 s)
  refine ⟨fun m => C*energy m,hEnergy.const_mul hC,hL2 h hF hSupport ?_⟩
  intro m
  change a m ≤ energy m ∧ b m ≤ energy m ∧ c m ≤ energy m
  dsimp only [energy]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (b m),sq_nonneg (c m)]),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a m),sq_nonneg (c m)]),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a m),sq_nonneg (b m)])⟩

end
end ExtremalKerr