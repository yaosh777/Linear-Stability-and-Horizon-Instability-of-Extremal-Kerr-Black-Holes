import ExtremalKerr.KerrSourceAngularDomain
import ExtremalKerr.KerrSourceFourierDecay
import ExtremalKerr.KerrAngularModeProfiles
import ExtremalKerr.GeometricReduction
import ExtremalKerr.KerrRealAngularLimit

/-! Graph regularity of the real switched source from a smooth frame field. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory AngularSpectral Radial.Entire Chart Chart.Energy.Frame
open scoped Topology
attribute [local instance] positivePeriod

local instance realSourceNormedSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance realSourceScalarTower : IsScalarTower ℝ ℂ AngularCoefficients :=
  IsScalarTower.restrictScalars ℝ ℂ _

theorem polar_ext_of_interior {f g : C(PolarInterval,ℂ)}
    (h : ∀ θ : PolarInterval, (θ:ℝ) ∈ Ioo 0 Real.pi → f θ = g θ) : f = g := by
  let p := projIcc 0 Real.pi Real.pi_pos.le
  have hp : Continuous p := continuous_projIcc
  have hEq : EqOn (f ∘ p) (g ∘ p) (Ioo 0 Real.pi) := by
    intro θ hθ
    have hI := Ioo_subset_Icc_self hθ
    change f (p θ) = g (p θ)
    rw [show p θ = ⟨θ,hI⟩ from projIcc_of_mem _ hI]
    exact h _ hθ
  ext θ
  have he := hEq.closure (f.continuous.comp hp) (g.continuous.comp hp)
  have hθ : (θ:ℝ) ∈ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact θ.property
  have h' := he hθ
  change f (p θ) = g (p θ) at h'
  simpa only [p,projIcc_of_mem _ θ.property,Subtype.coe_eta] using h'

/-- The shifted angular operator in the physical chart at a real frequency. -/
def shiftPolarExpression (M : ℝ) (m : ℤ) (ω : ℝ) (F : Function4) : Function4 :=
  fun t r θ a =>
    (realAngularShift M m ω:ℂ)*F t r θ a + (-1:ℂ)*spherical F t r θ a +
      (-(M:ℂ)^2*(ω:ℂ)^2)*((Real.cos θ:ℂ)*(Real.cos θ:ℂ)*F t r θ a)

private theorem pair_shiftPolarExpression {M : ℝ} {U V : Fields} {F : Function4}
    (hf : Pair M U V F) (hs : SmoothPair M U V) (m : ℤ) (ω : ℝ) :
    Pair M U V (shiftPolarExpression M m ω F) := by
  have hc : Pair M U V (fun _ _ θ _ => (Real.cos θ:ℂ)) :=
    Pair.real (Regular.sphere .z)
  exact (((pair_const M U V (realAngularShift M m ω:ℂ)).mul hf).add
    ((pair_const M U V (-1)).mul (hf.sphere hs))).add
      ((pair_const M U V (-(M:ℂ)^2*(ω:ℂ)^2)).mul ((hc.mul hc).mul hf))

set_option maxHeartbeats 650000 in
private theorem pair_realAngularAction {M : ℝ} {U V : Fields} {F : Function4}
    (hf : Pair M U V F) (hs : SmoothPair M U V) (m : ℤ) (ω : ℝ)
    {A B : ExtremalKerr.Field} (hA : Joint A) (hB : Joint B)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    (heB : EqOn (packed (lift B)) (packed (shiftPolarExpression M m ω F)) (exterior M))
    {t r : ℝ} (ht : 0 < t) (hr : M < r) :
    realAngularAction M m ω (polarCoefficients m (azimuthPolar hA m (t,r)))
      (polarCoefficients m (azimuthPolar hB m (t,r))) := by
  obtain ⟨Q,hQ,hQE⟩ := (hf.sphere hs).extension hs
  have heQ : EqOn (packed (lift Q)) (packed (spherical F)) (exterior M) := fun x hx =>
    hQE x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  obtain ⟨d,hd⟩ := hf.polarCoefficients_spherical hs hA hQ heA heQ ht hr m
  let β : ℂ := realAngularShift M m ω
  let c : ℂ := -(M:ℂ)^2*(ω:ℂ)^2
  let pA := azimuthPolar hA m (t,r)
  let pB := azimuthPolar hB m (t,r)
  let pQ := azimuthPolar hQ m (t,r)
  have hP : pB = β • pA + (-1:ℂ) • pQ + c • (cosineSquaredPolar*pA) := by
    apply polar_ext_of_interior
    intro θ hθ
    have he : B t r θ = β • A t r θ + (-1:ℂ) • Q t r θ + (c*(Real.cos θ:ℂ)^2) • A t r θ := by
      ext1 a
      induction a using QuotientAddGroup.induction_on with
      | _ α =>
        have hx : (t,r,(θ:ℝ),α) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
        change lift B t r θ α = β * lift A t r θ α + (-1:ℂ) * lift Q t r θ α +
          (c*(Real.cos θ:ℂ)^2) * lift A t r θ α
        have hA' : lift A t r θ α = F t r θ α := heA hx
        have hQ' : lift Q t r θ α = spherical F t r θ α := heQ hx
        have hB' : lift B t r θ α = shiftPolarExpression M m ω F t r θ α := heB hx
        rw [hA',hQ',hB']
        dsimp [shiftPolarExpression,β,c]
        ring
    change coeffCLM m (B t r θ) =
      β*coeffCLM m (A t r θ)+(-1:ℂ)*coeffCLM m (Q t r θ)+c*((Real.cos θ:ℂ)^2*coeffCLM m (A t r θ))
    rw [he]
    simp only [map_add,map_smul,smul_eq_mul]
    ring
  refine ⟨d,?_⟩
  change sphericalOperator m (polarCoefficients m pA) d = _ at hd
  change β • polarCoefficients m pA+sphericalOperator m (polarCoefficients m pA) d+
    kerrModePotential M m (ω:ℂ) (polarCoefficients m pA) = polarCoefficients m pB
  simp only [hd,hP,map_add,map_smul,neg_one_smul,map_neg,polarCoefficients_cosineSquared,
    kerrModePotential,kerrAngularPerturbation,smul_apply,c,pQ]

def angularMoment {A : ExtremalKerr.Field} (hA : Joint A) (b : ℝ) (ζ : ℂ) (m : ℤ) (r : ℝ) :
    AngularCoefficients :=
  ∫ t in Icc 0 b, Complex.exp (I*ζ*(t:ℂ)) • polarCoefficients m (azimuthPolar hA m (t,r))

/-- Multiplication of the physical source by the Fourier time factor. -/
def timeWeightedField (A : Field) : Field :=
  fun t r θ => (I*(t:ℂ)) • A t r θ

theorem Joint.timeWeightedField {A : Field} (hA : Joint A) : Joint (timeWeightedField A) :=
  (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => I*(p.1:ℂ))).smul hA

def angularMoment_frequencyDerivative {A : Field} (hA : Joint A) (m : ℤ) (ω r : ℝ) :
    AngularCoefficients :=
  ∫ t in Icc (0:ℝ) 2, (Complex.exp (I*(ω:ℂ)*(t:ℂ))*(I*(t:ℂ))) •
    polarCoefficients m (azimuthPolar hA m (t,r))

theorem angularMoment_frequencyDerivative_eq_timeWeighted {A : Field} (hA : Joint A)
    (m : ℤ) (ω r : ℝ) :
    angularMoment_frequencyDerivative hA m ω r =
      angularMoment hA.timeWeightedField 2 (ω:ℂ) m r := by
  unfold angularMoment_frequencyDerivative angularMoment
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  have hPolar : azimuthPolar hA.timeWeightedField m (t,r) =
      (I*(t:ℂ)) • azimuthPolar hA m (t,r) := by
    ext θ
    simp only [azimuthPolar_apply,ContinuousMap.smul_apply,timeWeightedField]
    exact (coeffCLM m).map_smul _ _
  simp only [hPolar,map_smul,smul_smul]

private theorem angularMoment_integrand_continuous {A : ExtremalKerr.Field}
    (hA : Joint A) (ζ : ℂ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ => Complex.exp (I*ζ*(p.2:ℂ)) •
      polarCoefficients m (azimuthPolar hA m (p.2,p.1))) := by
  have hp := (polarCoefficients m).continuous.comp ((azimuthPolar hA m).continuous.comp
    (continuous_snd.prodMk continuous_fst))
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ => Complex.exp (I*ζ*(p.2:ℂ)))).smul hp

theorem angularMoment_continuous {A : ExtremalKerr.Field} (hA : Joint A) (b : ℝ)
    (ζ : ℂ) (m : ℤ) : Continuous (angularMoment hA b ζ m) :=
  continuous_parametric_integral_of_continuous (angularMoment_integrand_continuous hA ζ m) isCompact_Icc

theorem logarithmicFrequencySource_eq_angularMoment {M b : ℝ} {J : Fin 7 → ExtremalKerr.Field}
    (hJ : Joint (J 0)) (m : ℤ) (ζ : ℂ) (x : ℝ) :
    logarithmicFrequencySource M b hJ m ζ x =
      kerrRadialFactor M (m:ℝ) ζ x • angularMoment hJ b ζ m (M+Real.exp x) := by
  let r := M+Real.exp x
  let f := fun t : ℝ => Complex.exp (I*ζ*(t:ℂ)) • azimuthPolar hJ m (t,r)
  have hf : Continuous f :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (I*ζ*(t:ℂ)))).smul
      ((azimuthPolar hJ m).continuous.comp (continuous_id.prodMk continuous_const))
  change kerrRadialFactor M (m:ℝ) ζ x • polarCoefficients m (∫ t in Icc 0 b, f t) = _
  rw [← (polarCoefficients m).integral_comp_comm (hf.integrableOn_Icc)]
  simp only [angularMoment,map_smul,f,r]

theorem realAngularAction_iff_coefficients {M : ℝ} {m : ℤ} {ω : ℝ}
    {u v : AngularCoefficients} :
    realAngularAction M m ω u v ↔ ∀ j,
      (realAngularShift M m ω:ℂ)*u j+(sphericalValue m j:ℂ)*u j+kerrModePotential M m (ω:ℂ) u j = v j := by
  constructor
  · rintro ⟨d,hd⟩ j
    exact congrArg (fun x : AngularCoefficients => x j) hd
  · intro h
    let v' := v-(realAngularShift M m ω:ℂ) • u-kerrModePotential M m (ω:ℂ) u
    have he (j : ℕ) : (sphericalValue m j:ℂ)*u j = v' j := by
      change _ = v j-(realAngularShift M m ω:ℂ)*u j-kerrModePotential M m (ω:ℂ) u j
      linear_combination h j
    have hd : SphericalDomain m u := by
      unfold SphericalDomain
      rw [funext he]
      exact lp.memℓp v'
    exact ⟨hd,lp.ext (funext h)⟩

theorem realAngularAction_smul_of {M : ℝ} {m : ℤ} {ω : ℝ}
    {u v : AngularCoefficients} (h : realAngularAction M m ω u v) (c : ℂ) :
    realAngularAction M m ω (c • u) (c • v) := by
  rw [realAngularAction_iff_coefficients] at h ⊢
  intro j
  rw [map_smul]
  change (realAngularShift M m ω:ℂ)*(c*u j)+(sphericalValue m j:ℂ)*(c*u j)+
    c*kerrModePotential M m (ω:ℂ) u j = c*v j
  linear_combination c*(h j)

private theorem angularMoment_realAngularAction_at {M b : ℝ} {m : ℤ} {ω r : ℝ} (ζ : ℂ)
    {A B : ExtremalKerr.Field} (hA : Joint A) (hB : Joint B)
    (h : ∀ t > 0, realAngularAction M m ω
      (polarCoefficients m (azimuthPolar hA m (t,r))) (polarCoefficients m (azimuthPolar hB m (t,r)))) :
    realAngularAction M m ω (angularMoment hA b ζ m r) (angularMoment hB b ζ m r) := by
  let I₀ := Icc (0:ℝ) b
  let f := fun t : ℝ => Complex.exp (I*ζ*(t:ℂ)) • polarCoefficients m (azimuthPolar hA m (t,r))
  let g := fun t : ℝ => Complex.exp (I*ζ*(t:ℂ)) • polarCoefficients m (azimuthPolar hB m (t,r))
  have hf : IntegrableOn f I₀ :=
    ((angularMoment_integrand_continuous hA ζ m).comp
      (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have hg : IntegrableOn g I₀ :=
    ((angularMoment_integrand_continuous hB ζ m).comp
      (continuous_const.prodMk continuous_id)).integrableOn_Icc
  rw [realAngularAction_iff_coefficients]
  intro j
  let E := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
  let β : ℂ := realAngularShift M m ω
  let sval : ℂ := sphericalValue m j
  let V := kerrModePotential M m (ω:ℂ)
  let Q := (β+sval) • E+E.comp V
  have hPoint : ∀ᵐ t ∂volume.restrict I₀, Q (f t) = E (g t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := b)),
      ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with t ht hne
    have hC := realAngularAction_iff_coefficients.mp
      (realAngularAction_smul_of (h t (lt_of_le_of_ne ht.1 hne.symm))
        (Complex.exp (I*ζ*(t:ℂ)))) j
    change (β+sval)*f t j+V (f t) j = g t j
    rw [add_mul]
    exact hC
  have hInt : Q (∫ t in I₀, f t) = E (∫ t in I₀, g t) := by
    rw [← Q.integral_comp_comm hf,← E.integral_comp_comm hg]
    exact integral_congr_ae hPoint
  change (β+sval)*(angularMoment hA b ζ m r) j+V (angularMoment hA b ζ m r) j =
    (angularMoment hB b ζ m r) j at hInt
  rw [add_mul] at hInt
  exact hInt

private theorem angularMoment_realAngularAction {M b : ℝ} {m : ℤ} {ω r : ℝ}
    {A B : ExtremalKerr.Field} (hA : Joint A) (hB : Joint B)
    (h : ∀ t > 0, realAngularAction M m ω
      (polarCoefficients m (azimuthPolar hA m (t,r))) (polarCoefficients m (azimuthPolar hB m (t,r)))) :
    realAngularAction M m ω (angularMoment hA b (ω:ℂ) m r) (angularMoment hB b (ω:ℂ) m r) :=
  angularMoment_realAngularAction_at (ω:ℂ) hA hB h

/-- The spectral coordinate of the shifted spherical Laplacian commutes with the time moment. -/
theorem angularMoment_one_add_spherical
    {M b r : ℝ} {U V : Fields} {F : Function4} (hf : Pair M U V F) (hs : SmoothPair M U V)
    (m : ℤ) (ζ : ℂ) (hr : M < r) {A B : Field} (hA : Joint A) (hB : Joint B)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    (heB : EqOn (packed (lift B)) (packed (fun t r θ a => F t r θ a-spherical F t r θ a)) (exterior M))
    (j : ℕ) :
    (1+(sphericalValue m j:ℂ))*angularMoment hA b ζ m r j = angularMoment hB b ζ m r j := by
  have hB' : EqOn (packed (lift B)) (packed (shiftPolarExpression M m 0 F)) (exterior M) := by
    intro x hx
    simpa [packed,shiftPolarExpression,realAngularShift,sub_eq_add_neg] using heB hx
  have he := angularMoment_realAngularAction_at (b := b) ζ hA hB
    (fun t ht => pair_realAngularAction hf hs m 0 hA hB heA hB' ht hr)
  simpa [realAngularShift,kerrModePotential,kerrAngularPerturbation,add_mul] using
    realAngularAction_iff_coefficients.mp he j

/-- Multiplication by the bounded cosine-squared potential commutes with the time moment. -/
theorem angularMoment_cosineSquared
    {M b r : ℝ} {F : Function4} (m : ℤ) (ζ : ℂ) (hr : M < r)
    {A B : Field} (hA : Joint A) (hB : Joint B)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    (heB : EqOn (packed (lift B)) (packed (fun t r θ a => (Real.cos θ:ℂ)^2*F t r θ a)) (exterior M)) :
    coefficientCosineSquared m (angularMoment hA b ζ m r) = angularMoment hB b ζ m r := by
  have hf : IntegrableOn (fun t : ℝ => Complex.exp (I*ζ*(t:ℂ)) •
      polarCoefficients m (azimuthPolar hA m (t,r))) (Icc 0 b) :=
    ((angularMoment_integrand_continuous hA ζ m).comp
      (continuous_const.prodMk continuous_id)).integrableOn_Icc
  unfold angularMoment
  rw [← (coefficientCosineSquared m).integral_comp_comm hf]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := b)),
    ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with t ht hne
  have hp : azimuthPolar hB m (t,r) = cosineSquaredPolar*azimuthPolar hA m (t,r) := by
    apply polar_ext_of_interior
    intro θ hθ
    have h : B t r θ = ((Real.cos θ:ℂ)^2) • A t r θ := by
      ext1 α
      induction α using QuotientAddGroup.induction_on with
      | _ a =>
        have hx : (t,r,(θ:ℝ),a) ∈ exterior M := ⟨lt_of_le_of_ne ht.1 hne.symm,hr,hθ,mem_univ _⟩
        change lift B t r θ a = (Real.cos θ:ℂ)^2*lift A t r θ a
        have ha : lift A t r θ a = F t r θ a := heA hx
        rw [ha]
        exact heB hx
    change coeffCLM m (B t r θ) = (Real.cos θ:ℂ)^2 * coeffCLM m (A t r θ)
    rw [h,map_smul,smul_eq_mul]
  rw [map_smul,← polarCoefficients_cosineSquared,← hp]

private theorem angularMoment_radialFactor_integrable {M : ℝ} (hM : 0 < M) {A : ExtremalKerr.Field}
    (hA : Joint A) (b : ℝ) (m : ℤ) (ω Y : ℝ) :
    Integrable ((Iic Y).indicator (fun x => kerrRadialFactor M (m:ℝ) (ω:ℂ) x •
      angularMoment hA b (ω:ℂ) m (M+Real.exp x))) := by
  let Q := angularMoment hA b (ω:ℂ) m
  have hQ : Continuous Q := angularMoment_continuous hA b (ω:ℂ) m
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := M) (b := M+Real.exp Y)).exists_bound_of_continuousOn hQ.continuousOn
  have hExp : IntegrableOn (fun x => Real.exp (x/2)) (Iic Y) := by
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm ((2:ℝ)⁻¹)] using
      integrableOn_exp_mul_Iic (a := (1:ℝ)/2) (by norm_num) Y
  let G := fun x => kerrRadialFactor M (m:ℝ) (ω:ℂ) x • Q (M+Real.exp x)
  have hG : Continuous G := by
    have hc : Continuous (fun x => kerrRadialFactor M (m:ℝ) (ω:ℂ) x) := by
      unfold kerrRadialFactor Radial.kappa
      fun_prop
    exact hc.smul (hQ.comp (continuous_const.add Real.continuous_exp))
  have hMaj : Integrable (fun x => max 0 B*Real.exp (x/2)) (volume.restrict (Iic Y)) :=
    hExp.const_mul (max 0 B)
  apply (integrable_indicator_iff measurableSet_Iic).mpr
  apply hMaj.mono' hG.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Iic (a := Y))] with x hx
  have hR : 0 < M+Real.exp x := add_pos hM (Real.exp_pos _)
  have hw : kerrAxisWeight M (ω:ℂ).im x = M+Real.exp x := by simp [kerrAxisWeight]
  have hk := kerrRadialFactor_weighted_norm hM (m:ℝ) (ω:ℂ) x
  rw [hw,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le] at hk
  have hz : ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) x‖ = Real.exp (x/2) :=
    mul_left_cancel₀ hR.ne' hk
  change ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) x • Q (M+Real.exp x)‖ ≤ max 0 B*Real.exp (x/2)
  rw [norm_smul,hz,mul_comm (Real.exp (x/2))]
  exact mul_le_mul_of_nonneg_right
    ((hB (M+Real.exp x) ⟨le_add_of_nonneg_right (Real.exp_pos x).le,add_le_add le_rfl (Real.exp_le_exp.mpr hx)⟩).trans
      (le_max_right _ _)) (Real.exp_pos _).le

theorem angularMoment_zero_of_source_support {A : ExtremalKerr.Field} (hA : Joint A)
    (b : ℝ) (ζ : ℂ) (m : ℤ) (r : ℝ)
    (h : ∀ t > 0, t ≤ b → ∀ θ ∈ Ioo 0 Real.pi, ∀ a, lift A t r θ a = 0) :
    angularMoment hA b ζ m r = 0 := by
  unfold angularMoment
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := b)),
    ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with t ht hne
  have hp : azimuthPolar hA m (t,r) = 0 := by
    apply polar_ext_of_interior
    intro θ hθ
    have h0 : A t r θ = 0 := by
      ext1 z
      induction z using QuotientAddGroup.induction_on with
      | _ α => exact h t (lt_of_le_of_ne ht.1 hne.symm) ht.2 θ hθ α
    rw [azimuthPolar_apply,h0]
    exact (coeffCLM m).map_zero
  simp only [hp,map_zero,smul_zero,Pi.zero_apply]

theorem FrameSmooth.pair_source {M : ℝ} {F : ExtremalKerr.Field}
    (hF : FrameSmooth M F) :
    ∃ U V : Fields, SmoothPair M U V ∧ Pair M U V (Chart.source M timeCutoff (lift F)) := by
  obtain ⟨U,V,hclass,hu,hv⟩ := hF
  obtain ⟨hp,hq⟩ := hclass.periodic
  have hs : SmoothPair M U V :=
    ⟨hu,hv,fun x hx => hp _ hx.1 _ hx.2.1 _ hx.2.2.1 _,
      fun x hx => hq _ hx.1 _ hx.2.1 _ hx.2.2.1 _⟩
  have hP : Pair M U V (lift F) :=
    ⟨_,_,.left [],.right [],fun x hx =>
      hclass.values _ (show 0 < x.1 from hx.1).le _ (show M < x.2.1 from hx.2.1).le _
        (Ioo_subset_Icc_self hx.2.2.1) _⟩
  exact ⟨U,V,hs,hP.source hs⟩

/-- The unweighted switched-source moment has one shifted angular action
represented by the time transform of a jointly continuous field. -/
theorem FrameSmooth.angularMoment_shifted_source
    {M b : ℝ} {F : ExtremalKerr.Field} {J : Fin 7 → ExtremalKerr.Field}
    (hF : FrameSmooth M F) (hJ : SourceComponents M timeCutoff F J)
    (m : ℤ) (ω : ℝ) :
    ∃ (A : ExtremalKerr.Field) (hA : Joint A),
      EqOn (packed (lift A))
        (packed (shiftPolarExpression M m ω (Chart.source M timeCutoff (lift F)))) (exterior M) ∧
      ∀ r > M, realAngularAction M m ω (angularMoment (hJ.continuous 0) b (ω:ℂ) m r)
        (angularMoment hA b (ω:ℂ) m r) := by
  obtain ⟨U,V,hs,hp⟩ := hF.pair_source
  obtain ⟨A,hA,hAe⟩ := (pair_shiftPolarExpression hp hs m ω).extension hs
  have he : EqOn (packed (lift A))
      (packed (shiftPolarExpression M m ω (Chart.source M timeCutoff (lift F)))) (exterior M) :=
    fun x hx => hAe x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  refine ⟨A,hA,he,?_⟩
  intro r hr
  apply angularMoment_realAngularAction (hJ.continuous 0) hA
  intro t ht
  exact pair_realAngularAction hp hs m ω (hJ.continuous 0) hA
    (fun x hx => hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1)
    he ht hr

/-- The time transform in angular Hilbert coordinates is the projection of
the continuous polar transform. -/
theorem angularMoment_eq_sourcePolarMoment {A : Field} (hA : Joint A)
    (m : ℤ) (ζ : ℂ) (r : ℝ) :
    angularMoment hA 2 ζ m r = polarCoefficients m (sourcePolarMoment hA m ζ r) := by
  have hC : Continuous (fun t : ℝ => Complex.exp (I*ζ*(t:ℂ)) • azimuthPolar hA m (t,r)) :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (I*ζ*(t:ℂ)))).smul
      ((azimuthPolar hA m).continuous.comp (continuous_id.prodMk continuous_const))
  rw [sourcePolarMoment,← (polarCoefficients m).integral_comp_comm hC.integrableOn_Icc]
  simp only [angularMoment,map_smul]

/-- The real switched source carries the usual second-derivative Fourier
multiplier in every complete angular Hilbert space. -/
theorem FrameSmooth.angularMoment_time_squared_source
    {M L : ℝ} {F : Field} {J : Fin 7 → Field}
    (hF : FrameSmooth M F) (hJ : SourceComponents M timeCutoff F J)
    (hS : SourceCylinderSupport M L (Chart.source M timeCutoff (lift F)))
    {r : ℝ} (hr : M < r) (m : ℤ) (ζ : ℂ) :
    angularMoment (hJ.continuous 3) 2 ζ m r =
      (-(ζ^2)) • angularMoment (hJ.continuous 0) 2 ζ m r := by
  let f := Chart.source M timeCutoff (lift F)
  obtain ⟨U,V,hs,hp⟩ := hF.pair_source
  have he₀ : EqOn (packed (lift (J 0))) (packed f) (exterior M) :=
    fun x hx => hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have he₁ : EqOn (packed (lift (J 1))) (packed (Chart.T f)) (exterior M) :=
    fun x hx => hJ.values 1 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have he₃ : EqOn (packed (lift (J 3))) (packed (Chart.T (Chart.T f))) (exterior M) :=
    fun x hx => hJ.values 3 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have h01 := sourcePolarMoment_time (c := 0) hp hs (hJ.continuous 0) (hJ.continuous 1) he₀
    (by simpa only [zero_mul,zero_add] using he₁) hS hr m ζ
  have h13 := sourcePolarMoment_time (c := 0) (hp.time hs) hs
    (hJ.continuous 1) (hJ.continuous 3) he₁
    (by simpa only [zero_mul,zero_add] using he₃) hS.time hr m ζ
  have hPhase : (0-I*ζ)*(0-I*ζ) = -(ζ^2) := by
    calc
      _ = I^2*ζ^2 := by ring
      _ = _ := by rw [Complex.I_sq,neg_one_mul]
  simp only [angularMoment_eq_sourcePolarMoment,h13,h01,map_smul,smul_smul,hPhase]

/-- The source radial derivative is compatible with the full angular projection. -/
theorem FrameSmooth.angularSource_radial_deriv {M : ℝ} {F : Field} {J : Fin 7 → Field}
    (hF : FrameSmooth M F) (hJ : SourceComponents M timeCutoff F J)
    (m : ℤ) {t r : ℝ} (ht : 0 < t) (hr : M < r) :
    HasDerivAt (fun s => polarCoefficients m (azimuthPolar (hJ.continuous 0) m (t,s)))
      (polarCoefficients m (azimuthPolar (hJ.continuous 2) m (t,r))) r := by
  let f := Chart.source M timeCutoff (lift F)
  obtain ⟨U,V,hs,hp⟩ := hF.pair_source
  have he₀ : EqOn (packed (lift (J 0))) (packed f) (exterior M) :=
    fun x hx => hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have he₂ : EqOn (packed (lift (J 2))) (packed (Chart.R f)) (exterior M) :=
    fun x hx => hJ.values 2 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  let G := fun (i : Fin 7) (s θ : ℝ) => coeff (J i t s θ) m
  have hG (i : Fin 7) : Continuous (fun p : ℝ × ℝ => G i p.1 p.2) :=
    (coeff_lipschitz m).continuous.comp ((hJ.continuous i).comp (continuous_const.prodMk continuous_id))
  have hDeriv := polarCoefficients_hasDerivAt m (hG 0) (hG 2) (Ioi_mem_nhds hr)
    (fun s hs' θ hθ =>
      azimuthPolar_radial_deriv hp hs (hJ.continuous 0) (hJ.continuous 2) he₀ he₂
        ht hs' m ⟨θ,Ioo_subset_Icc_self hθ⟩ hθ)
  exact hDeriv

/-- The shifted source action uses the spherical Laplacian and the genuine
second time derivative of the switched source. -/
theorem FrameSmooth.angularMoment_shifted_low_order
    {M L : ℝ} {F : Field} {J : Fin 7 → Field}
    (hF : FrameSmooth M F) (hJ : SourceComponents M timeCutoff F J)
    (hS : SourceCylinderSupport M L (Chart.source M timeCutoff (lift F)))
    (m : ℤ) (ω : ℝ) {r : ℝ} (hr : M < r) :
    let U := angularMoment (hJ.continuous 0) 2 (ω:ℂ) m r
    let B : Field := fun t s θ => J 0 t s θ-J 6 t s θ
    let hB : Joint B := (hJ.continuous 0).sub (hJ.continuous 6)
    let T₂ := angularMoment (hJ.continuous 3) 2 (ω:ℂ) m r
    ∃ d : SphericalDomain m U,
      ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U+sphericalOperator m U d+kerrModePotential M m (ω:ℂ) U =
        angularMoment hB 2 (ω:ℂ) m r-((1+M^2:ℝ):ℂ) • T₂+
          (M:ℂ)^2 • coefficientCosineSquared m T₂ := by
  intro U B hB T₂
  let f := Chart.source M timeCutoff (lift F)
  obtain ⟨A₁,A₂,hs,hp⟩ := hF.pair_source
  have he₀ : EqOn (packed (lift (J 0))) (packed f) (exterior M) :=
    fun x hx => hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have heB : EqOn (packed (lift B)) (packed (fun t s θ a => f t s θ a-spherical f t s θ a))
      (exterior M) := by
    intro x hx
    have hs₀ := hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
    have hs₆ := hJ.values 6 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
    change lift (J 0) x.1 x.2.1 x.2.2.1 x.2.2.2-lift (J 6) x.1 x.2.1 x.2.2.1 x.2.2.2 = _
    rw [hs₀,hs₆]
    rfl
  have hSpherical := angularMoment_one_add_spherical (b := 2) hp hs m (ω:ℂ) hr
    (hJ.continuous 0) hB he₀ heB
  obtain ⟨_,_,_,hShift⟩ := hF.angularMoment_shifted_source hJ m ω (b := 2)
  obtain ⟨d,_⟩ := hShift r hr
  have hSph : U+sphericalOperator m U d = angularMoment hB 2 (ω:ℂ) m r := by
    apply lp.ext
    funext j
    simp only [lp.coeFn_add,Pi.add_apply,sphericalOperator_apply,← one_add_mul]
    exact hSpherical j
  have hTime : T₂ = (-((ω:ℂ)^2)) • U := hF.angularMoment_time_squared_source hJ hS hr m (ω:ℂ)
  have hBase : ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U = U-((1+M^2:ℝ):ℂ) • T₂ := by
    rw [hTime]
    apply lp.ext
    funext j
    simp only [lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,smul_eq_mul]
    push_cast
    ring
  have hPotential : kerrModePotential M m (ω:ℂ) U = (M:ℂ)^2 • coefficientCosineSquared m T₂ := by
    rw [hTime,map_smul,smul_smul]
    simp only [kerrModePotential,kerrAngularPerturbation,smul_apply]
    congr 1
    ring
  refine ⟨d,?_⟩
  rw [hBase,hPotential,← hSph]
  abel

set_option maxHeartbeats 850000 in
/-- The actual switched source of a smooth regular-frame field has two
integrable shifted angular actions at every real frequency and azimuthal index. -/
theorem FrameSmooth.logarithmicFrequencySource_real_angular_graph
    {M b R₁ : ℝ} {F : ExtremalKerr.Field} {J : Fin 7 → ExtremalKerr.Field}
    (hF : FrameSmooth M F) (hM : 0 < M) (hJ : SourceComponents M timeCutoff F J)
    (hSupport : ∀ t > 0, t ≤ b → ∀ r > M, R₁ < r →
      ∀ θ ∈ Ioo 0 Real.pi, ∀ a, lift (J 0) t r θ a = 0)
    (m : ℤ) (ω : ℝ) :
    let L := logarithmicFrequencySource M b (hJ.continuous 0) m (ω:ℂ)
    ∃ J₁ J₂ : ℝ → AngularCoefficients, Integrable J₂ ∧
      (∀ x, realAngularAction M m ω (L x) (J₁ x)) ∧
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) := by
  classical
  obtain ⟨U,V,hs,hp₀⟩ := hF.pair_source
  let F₀ := Chart.source M timeCutoff (lift F)
  let F₁ := shiftPolarExpression M m ω F₀
  let F₂ := shiftPolarExpression M m ω F₁
  have hp₁ : Pair M U V F₁ := pair_shiftPolarExpression hp₀ hs m ω
  have hp₂ : Pair M U V F₂ := pair_shiftPolarExpression hp₁ hs m ω
  obtain ⟨A₁,hA₁,hA₁'⟩ := hp₁.extension hs
  obtain ⟨A₂,hA₂,hA₂'⟩ := hp₂.extension hs
  have hA₀ : EqOn (packed (lift (J 0))) (packed F₀) (exterior M) :=
    fun x hx => hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have he₁ : EqOn (packed (lift A₁)) (packed F₁) (exterior M) := fun x hx =>
    hA₁' x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have he₂ : EqOn (packed (lift A₂)) (packed F₂) (exterior M) := fun x hx =>
    hA₂' x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  let Y := Real.log (max 1 (R₁-M+1))
  let Z (x : ℝ) := kerrRadialFactor M (m:ℝ) (ω:ℂ) x
  let J₁ := (Iic Y).indicator (fun x => Z x • angularMoment hA₁ b (ω:ℂ) m (M+Real.exp x))
  let J₂ := (Iic Y).indicator (fun x => Z x • angularMoment hA₂ b (ω:ℂ) m (M+Real.exp x))
  refine ⟨J₁,J₂,angularMoment_radialFactor_integrable hM hA₂ b m ω Y,?_⟩
  have hAct (x : ℝ) : realAngularAction M m ω
      (logarithmicFrequencySource M b (hJ.continuous 0) m (ω:ℂ) x) (J₁ x) ∧
      realAngularAction M m ω (J₁ x) (J₂ x) := by
    by_cases hx : x ≤ Y
    · have hr : M < M+Real.exp x := lt_add_of_pos_right _ (Real.exp_pos x)
      have h₁ := angularMoment_realAngularAction (b := b) (hJ.continuous 0) hA₁
        (fun _ ht => pair_realAngularAction hp₀ hs m ω (hJ.continuous 0) hA₁ hA₀ he₁ ht hr)
      have h₂ := angularMoment_realAngularAction (b := b) hA₁ hA₂
        (fun _ ht => pair_realAngularAction hp₁ hs m ω hA₁ hA₂ he₁ he₂ ht hr)
      simp only [J₁,J₂,indicator_of_mem (show x ∈ Iic Y from hx),logarithmicFrequencySource_eq_angularMoment]
      exact ⟨realAngularAction_smul_of h₁ (Z x),realAngularAction_smul_of h₂ (Z x)⟩
    · have hx' : Real.exp Y < Real.exp x := Real.exp_lt_exp.mpr (lt_of_not_ge hx)
      have hY : Real.exp Y = max 1 (R₁-M+1) := Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))
      rw [hY] at hx'
      have hZero : angularMoment (hJ.continuous 0) b (ω:ℂ) m (M+Real.exp x) = 0 :=
        angularMoment_zero_of_source_support (hJ.continuous 0) b (ω:ℂ) m (M+Real.exp x)
          (fun t ht htb => hSupport t ht htb _ (lt_add_of_pos_right _ (Real.exp_pos x))
            (by linarith [le_max_right 1 (R₁-M+1)]))
      have h0 : logarithmicFrequencySource M b (hJ.continuous 0) m (ω:ℂ) x = 0 := by
        rw [logarithmicFrequencySource_eq_angularMoment,hZero,smul_zero]
      simp only [J₁,J₂,indicator_of_notMem (show x ∉ Iic Y from hx),h0]
      have hz₀ : realAngularAction M m ω 0 0 := realAngularAction_iff_coefficients.mpr (fun j => by simp)
      exact ⟨hz₀,hz₀⟩
  exact ⟨fun x => (hAct x).1,fun x => (hAct x).2⟩

/-- Localized Cauchy data supply the source graph hypothesis used in the
noncritical real-frequency angular limit. -/
theorem CauchyEstimates.logarithmicFrequencySource_real_angular_graph
    {M R₀ v γ b : ℝ} {F G H : ExtremalKerr.Field} {J : Fin 7 → ExtremalKerr.Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
    (hM : 0 < M) (hF : FrameSmooth M F) (m : ℤ) (ω : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
    ∃ J₁ J₂ : ℝ → AngularCoefficients, Integrable J₂ ∧
      (∀ x, realAngularAction M m ω (L x) (J₁ x)) ∧
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) := by
  apply hF.logarithmicFrequencySource_real_angular_graph hM h.components (R₁ := R₀+v*b)
  intro t ht htb r hr hR θ hθ a
  exact h.source_exterior_zero ht htb hr hθ hR a

/-- For a geometric smooth solution with localized initial data, the
canonical switched source supplies the two integrable angular actions. -/
theorem Solves.switchedSource_real_angular_graph
    {M R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hLoc : Localized M R₀ f g) (m : ℤ) (ω : ℝ) :
    let hJ := (Smooth.regular u v M).source_spec
    let L := logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ)
    ∃ J₁ J₂ : ℝ → AngularCoefficients, Integrable J₂ ∧
      (∀ x, realAngularAction M m ω (L x) (J₁ x)) ∧
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) := by
  apply (Smooth.regular u v M).logarithmicFrequencySource_real_angular_graph hM
    (Smooth.regular u v M).source_spec (R₁ := R₀+128*2)
  intro t ht htb r hr hR θ hθ a
  have hz : switchedSource M u v 0 t r θ = 0 := by
    by_contra hne
    have hs := h.source_support hM hLoc 0 ht.le hr.le (Ioo_subset_Icc_self hθ) hne
    linarith [hs.2]
  change lift (switchedSource M u v 0) t r θ a = 0
  simp only [Chart.lift,hz,ContinuousMap.zero_apply]

/-- The noncritical real response of a smooth localized Cauchy field has
an angular cutoff limit and a radial inverse-distance bound on each exterior. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_exterior_limit_of_smooth
    {M R₀ v γ b : ℝ} {F G H : ExtremalKerr.Field} {J : Fin 7 → ExtremalKerr.Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (m : ℤ) {ω : ℝ} (hω : ω ≠ 0)
    (hκ : realKappa M (m:ℝ) ω ≠ 0) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
    ∃ (B : ℝ) (n₀ : ℕ) (hSmall : ∀ k : ℕ, 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k))
      (U : ℝ → AngularCoefficients), 0 ≤ B ∧ ∀ y,
      let Wₖ := fun k => kerrRealCumulativeResponse hM m (n₀+k) ω hω hκ (hSmall k) L y
      SphericalDomain m (U y) ∧ Tendsto Wₖ atTop (𝓝 (U y)) ∧
      Tendsto (fun k => exteriorPolarProfile M m (ω:ℂ) y (Wₖ k)) atTop
        (𝓝 (exteriorPolarProfile M m (ω:ℂ) y (U y))) ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.exp y →
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U y)‖ ≤ (1+M/δ)*B := by
  obtain ⟨J₁,J₂,hInt,h₁,h₂⟩ := h.logarithmicFrequencySource_real_angular_graph hM hF m ω
  obtain ⟨C,hC,hLimit⟩ := h.cumulativeFrequencyResponse_real_exterior_limit hM
  obtain ⟨n₀,hn,U,hU⟩ := hLimit m hω hκ hInt h₁ h₂
  let B := (Real.sqrt |ω|)⁻¹*
    (C*‖polarGraphObservation m‖*(realAngularShift M m ω+M^2*ω^2)*
      (realFrequencyLog M m ω)^2*∫ x, ‖J₂ x‖)
  have hB : 0 ≤ B := by
    have hI : 0 ≤ ∫ x, ‖J₂ x‖ := integral_nonneg (fun _ => norm_nonneg _)
    unfold B realAngularShift
    positivity
  refine ⟨B,n₀,hn,U,hB,fun y => ?_⟩
  obtain ⟨hd,hUt,hP,hEst⟩ := hU y
  refine ⟨hd,hUt,hP,?_⟩
  intro δ hδ hrs
  simpa only [B,mul_assoc] using hEst hδ hrs

end
end ExtremalKerr
