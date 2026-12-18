import ExtremalKerr.KerrRealSourceGraph
import ExtremalKerr.KerrFrequencyStripSource

/-! Joint real-frequency and azimuthal decay of the switched source in the squared angular graph. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory AngularSpectral Radial.Entire Chart Chart.Energy.Frame
open scoped Topology
attribute [local instance] positivePeriod

local instance realDecayNormedSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance realDecayScalarTower : IsScalarTower ℝ ℂ AngularCoefficients :=
  IsScalarTower.restrictScalars ℝ ℂ _

private def oneSubSpherical (F : Function4) : Function4 :=
  fun t r θ a => F t r θ a-spherical F t r θ a

private def cosineSquaredSource (F : Function4) : Function4 :=
  fun t r θ a => (Real.cos θ:ℂ)^2*F t r θ a

private theorem pair_oneSubSpherical {M : ℝ} {U V : Fields} {F : Function4}
    (h : Pair M U V F) (hs : SmoothPair M U V) : Pair M U V (oneSubSpherical F) := by
  have h' := h.add ((pair_const M U V (-1)).mul (h.sphere hs))
  convert h' using 1
  funext t r θ a
  simp [oneSubSpherical,sub_eq_add_neg]

private theorem pair_cosineSquaredSource {M : ℝ} {U V : Fields} {F : Function4}
    (h : Pair M U V F) : Pair M U V (cosineSquaredSource F) := by
  have hc : Pair M U V (fun _ _ θ _ => (Real.cos θ:ℂ)) := Pair.real (Regular.sphere .z)
  convert (hc.mul hc).mul h using 1
  funext t r θ a
  simp [cosineSquaredSource,pow_two]

private theorem support_oneSubSpherical {M R : ℝ} {F : Function4}
    (h : SourceCylinderSupport M R F) : SourceCylinderSupport M R (oneSubSpherical F) := by
  have h' := h.add (h.spherical.mul_left (fun _ _ _ _ => -1))
  convert h' using 1
  funext t r θ a
  simp [oneSubSpherical,sub_eq_add_neg]

private theorem support_cosineSquaredSource {M R : ℝ} {F : Function4}
    (h : SourceCylinderSupport M R F) : SourceCylinderSupport M R (cosineSquaredSource F) :=
  h.mul_left (fun _ _ θ _ => (Real.cos θ:ℂ)^2)

private theorem source_angularMoment_eq {A : Field} (hA : Joint A) (m : ℤ) (ω r : ℝ) :
    angularMoment hA 2 (ω:ℂ) m r = polarCoefficients m (sourcePolarMoment hA m ω r) := by
  let f := fun t : ℝ => Complex.exp (I*(ω:ℂ)*(t:ℂ)) • azimuthPolar hA m (t,r)
  have hf : Continuous f :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (I*(ω:ℂ)*(t:ℂ)))).smul
      ((azimuthPolar hA m).continuous.comp (continuous_id.prodMk continuous_const))
  change _ = polarCoefficients m (∫ t in Icc 0 2, f t)
  rw [← (polarCoefficients m).integral_comp_comm hf.integrableOn_Icc]
  simp only [angularMoment,map_smul,f]

private theorem source_angularMoment_decay {M R : ℝ} {U V : Fields} {F : Function4}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hS : SourceCylinderSupport M R F)
    {A : Field} (hA : Joint A) (heA : EqOn (packed (lift A)) (packed F) (exterior M)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc M R, M < r → ∀ m : ℤ, ∀ ω : ℝ,
      ‖angularMoment hA 2 (ω:ℂ) m r‖ ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  obtain ⟨C,hC,hB⟩ := hF.sourcePolarMoment_decay hs hS hA heA N N
  refine ⟨‖continuousPolarToLp‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro r hr hrM m ω
  have hden : 0 < (1+|ω|)^N*(1+|(m:ℝ)|)^N := by positivity
  have hNorm : ‖angularMoment hA 2 (ω:ℂ) m r‖ =
      ‖continuousPolarToLp (sourcePolarMoment hA m ω r)‖ := by
    rw [source_angularMoment_eq]
    exact (polarFourier m).norm_map _
  rw [hNorm,mul_div_assoc]
  refine (continuousPolarToLp.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (le_div_iff₀ hden).mpr
  rw [mul_comm]
  exact hB r hr hrM m ω

private theorem exists_source_angularMoment_decay {M R : ℝ} {U V : Fields} {F : Function4}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hS : SourceCylinderSupport M R F) (N : ℕ) :
    ∃ (A : Field) (hA : Joint A) (C : ℝ), 0 ≤ C ∧
      EqOn (packed (lift A)) (packed F) (exterior M) ∧
      ∀ r ∈ Icc M R, M < r → ∀ m : ℤ, ∀ ω : ℝ,
        ‖angularMoment hA 2 (ω:ℂ) m r‖ ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  obtain ⟨A,hA,hE⟩ := hF.extension hs
  have he : EqOn (packed (lift A)) (packed F) (exterior M) := fun x hx =>
    hE x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  obtain ⟨C,hC,hB⟩ := source_angularMoment_decay hF hs hS hA he N
  exact ⟨A,hA,C,hC,he,hB⟩

private def combineAngularMoments (M : ℝ) (m : ℤ) (ω : ℝ) (u s v : AngularCoefficients) :
    AngularCoefficients :=
  ((realAngularShift M m ω-1:ℝ):ℂ) • u+s+ (-(M:ℂ)^2*(ω:ℂ)^2) • v

private theorem realAngularAction_combine {M : ℝ} {m : ℤ} {ω : ℝ} {u s v : AngularCoefficients}
    (hS : ∀ j, (1+(sphericalValue m j:ℂ))*u j = s j)
    (hC : coefficientCosineSquared m u = v) :
    realAngularAction M m ω u (combineAngularMoments M m ω u s v) := by
  rw [realAngularAction_iff_coefficients]
  intro j
  simp only [combineAngularMoments,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    kerrModePotential,kerrAngularPerturbation,smul_apply,hC,ofReal_sub,ofReal_one]
  linear_combination hS j

private theorem one_add_spherical_combine {M : ℝ} {m : ℤ} {ω : ℝ}
    {u s v us ss vs : AngularCoefficients}
    (hu : ∀ j, (1+(sphericalValue m j:ℂ))*u j = us j)
    (hs : ∀ j, (1+(sphericalValue m j:ℂ))*s j = ss j)
    (hv : ∀ j, (1+(sphericalValue m j:ℂ))*v j = vs j) (j : ℕ) :
    (1+(sphericalValue m j:ℂ))*combineAngularMoments M m ω u s v j =
      combineAngularMoments M m ω us ss vs j := by
  simp only [combineAngularMoments,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  linear_combination ((realAngularShift M m ω-1:ℝ):ℂ)*(hu j) + (hs j) + (-(M:ℂ)^2*(ω:ℂ)^2)*(hv j)

private theorem cosineSquared_combine {M : ℝ} {m : ℤ} {ω : ℝ}
    {u s v uc sc vc : AngularCoefficients}
    (hu : coefficientCosineSquared m u = uc) (hs : coefficientCosineSquared m s = sc)
    (hv : coefficientCosineSquared m v = vc) :
    coefficientCosineSquared m (combineAngularMoments M m ω u s v) =
      combineAngularMoments M m ω uc sc vc := by
  simp only [combineAngularMoments,map_add,map_smul,hu,hs,hv]

private theorem combineAngularMoments_bound {M : ℝ} (hM : 0 < M) {m : ℤ} {ω B : ℝ}
    {u s v : AngularCoefficients} (hu : ‖u‖ ≤ B) (hs : ‖s‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖combineAngularMoments M m ω u s v‖ ≤
      (realAngularShift M m ω+M^2*ω^2)*B := by
  let β := realAngularShift M m ω-1
  have hβ : 0 ≤ β := by
    dsimp [β,realAngularShift]
    linarith only [show 0 ≤ M^2*ω^2 by positivity,show 0 ≤ 2*M*|(m:ℝ)*ω| by positivity]
  have hc : ‖-(M:ℂ)^2*(ω:ℂ)^2‖ = M^2*ω^2 := by
    rw [norm_mul,norm_neg,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  unfold combineAngularMoments
  calc
    _ ≤ ‖(β:ℂ) • u‖+‖s‖+‖(-(M:ℂ)^2*(ω:ℂ)^2) • v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ β*B+B+(M^2*ω^2)*B := by
      rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hβ,hc]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu hβ) hs)
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by dsimp [β]; ring

theorem shiftedAngularSize_bound {M : ℝ} (hM : 0 < M) (m : ℤ) (ω : ℝ) :
    realAngularShift M m ω+M^2*ω^2 ≤ (1+2*M^2+2*M)*((1+|ω|)^2*(1+|(m:ℝ)|)^2) := by
  let a := 1+|ω|
  let b := 1+|(m:ℝ)|
  let E := a^2*b^2
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hW : |ω| ≤ a := le_add_of_nonneg_left zero_le_one
  have hM' : |(m:ℝ)| ≤ b := le_add_of_nonneg_left zero_le_one
  have hE : 1 ≤ E := by
    dsimp [E]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb)
  have hsq : ω^2 ≤ E := by
    rw [← sq_abs ω]
    exact (pow_le_pow_left₀ (abs_nonneg _) hW 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hb))
  have hprod : |(m:ℝ)*ω| ≤ E := by
    rw [abs_mul,mul_comm]
    apply (mul_le_mul hW hM' (abs_nonneg _) ha').trans
    calc
      a*b ≤ 1*(a*b)^2 := by
        rw [one_mul,pow_two]
        exact le_mul_of_one_le_right (mul_nonneg ha' hb')
          (one_le_mul_of_one_le_of_one_le ha hb)
      _ = E := by dsimp [E]; ring
  change realAngularShift M m ω+M^2*ω^2 ≤ (1+2*M^2+2*M)*E
  unfold realAngularShift
  linarith only [hE,mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*M^2 by positivity),
    mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*M by positivity)]

private theorem radialDecayNorm_integrable {M R D ω : ℝ} (hM : 0 < M) (hR : M < R)
    {m : ℤ} {Q : ℝ → AngularCoefficients} (hQ : Continuous Q)
    (h : ∀ r ∈ Icc M R, M < r → ‖Q r‖ ≤ D) :
    let Y := Real.log (R-M)
    let K := ∫ x in Iic Y, Real.exp (x/2)
    let G := (Iic Y).indicator (fun x => kerrRadialFactor M (m:ℝ) (ω:ℂ) x • Q (M+Real.exp x))
    Integrable G ∧ (∫ x, ‖G x‖) ≤ D*K := by
  let Y := Real.log (R-M)
  let f := fun x => kerrRadialFactor M (m:ℝ) (ω:ℂ) x • Q (M+Real.exp x)
  let G := (Iic Y).indicator f
  let g := (Iic Y).indicator (fun x => D*Real.exp (x/2))
  have hf : Continuous f := by
    have hk : Continuous (fun x => kerrRadialFactor M (m:ℝ) (ω:ℂ) x) := by
      unfold kerrRadialFactor Radial.kappa
      fun_prop
    exact hk.smul (hQ.comp (continuous_const.add Real.continuous_exp))
  have hExp : IntegrableOn (fun x => Real.exp (x/2)) (Iic Y) := by
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm ((2:ℝ)⁻¹)] using
      integrableOn_exp_mul_Iic (a := (1:ℝ)/2) (by norm_num) Y
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Iic).mpr (hExp.const_mul D)
  have hbound (x : ℝ) : ‖G x‖ ≤ g x := by
    by_cases hx : x ∈ Iic Y
    · rw [show G x = f x from indicator_of_mem hx _,show g x = D*Real.exp (x/2) from indicator_of_mem hx _]
      have hxR : M+Real.exp x ≤ R := by
        have he := Real.exp_le_exp.mpr (show x ≤ Y from hx)
        rw [show Real.exp Y = R-M from Real.exp_log (sub_pos.mpr hR)] at he
        linarith
      have hr : M < M+Real.exp x := lt_add_of_pos_right _ (Real.exp_pos x)
      have hp : 0 < M+Real.exp x := hM.trans hr
      have hn := kerrRadialFactor_weighted_norm hM (m:ℝ) (ω:ℂ) x
      rw [show kerrAxisWeight M (ω:ℂ).im x = M+Real.exp x by simp [kerrAxisWeight],
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at hn
      have hz : ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) x‖ = Real.exp (x/2) := mul_left_cancel₀ hp.ne' hn
      change ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) x • Q (M+Real.exp x)‖ ≤ _
      rw [norm_smul,hz,mul_comm (Real.exp (x/2))]
      exact mul_le_mul_of_nonneg_right (h _ ⟨hr.le,hxR⟩ hr) (Real.exp_pos _).le
    · rw [show G x = 0 from indicator_of_notMem hx _,show g x = 0 from indicator_of_notMem hx _,norm_zero]
  have hG : Integrable G := hg.mono' (hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall hbound)
  refine ⟨hG,?_⟩
  have he := integral_mono hG.norm hg hbound
  change (∫ x, ‖G x‖) ≤ D*∫ x in Iic Y, Real.exp (x/2)
  simpa only [g,integral_indicator measurableSet_Iic,integral_const_mul] using he

set_option maxHeartbeats 1050000 in
/-- The square of the shifted angular operator applied to the real switched
source is integrable in logarithmic radius and decays to any prescribed
polynomial order jointly in the real frequency and the azimuthal index. -/
theorem FrameSmooth.logarithmicFrequencySource_real_angular_graph_decay
    {M R : ℝ} {F : Field} {J : Fin 7 → Field}
    (hF : FrameSmooth M F) (hM : 0 < M) (hR : M < R)
    (hJ : SourceComponents M timeCutoff F J)
    (hSupport : SourceCylinderSupport M R (lift (J 0))) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (ω : ℝ),
    let L := logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ)
    ∃ J₁ J₂ : ℝ → AngularCoefficients, Integrable J₂ ∧
      (∀ x, realAngularAction M m ω (L x) (J₁ x)) ∧
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) ∧
      (∫ x, ‖J₂ x‖) ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  classical
  obtain ⟨U,V,hclass,hu,hv⟩ := hF
  obtain ⟨hp,hq⟩ := hclass.periodic
  have hs : SmoothPair M U V :=
    ⟨hu,hv,fun x hx => hp _ hx.1 _ hx.2.1 _ hx.2.2.1 _,
      fun x hx => hq _ hx.1 _ hx.2.1 _ hx.2.2.1 _⟩
  have hP : Pair M U V (lift F) :=
    ⟨_,_,.left [],.right [],fun x hx =>
      hclass.values _ (show 0 < x.1 from hx.1).le _ (show M < x.2.1 from hx.2.1).le _
        (Ioo_subset_Icc_self hx.2.2.1) _⟩
  let F₀ := Chart.source M timeCutoff (lift F)
  have hP₀ : Pair M U V F₀ := hP.source hs
  have hA₀ : EqOn (packed (lift (J 0))) (packed F₀) (exterior M) := fun x hx =>
    hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have hS₀ : SourceCylinderSupport M R F₀ := fun x hx => (hA₀ hx.1).symm.trans (hSupport hx)
  let P := N+4
  obtain ⟨C₀,hC₀,h₀⟩ := source_angularMoment_decay hP₀ hs hS₀ (hJ.continuous 0) hA₀ P
  have hPs := pair_oneSubSpherical hP₀ hs
  have hSs := support_oneSubSpherical hS₀
  have hPc := pair_cosineSquaredSource hP₀
  have hSc := support_cosineSquaredSource hS₀
  obtain ⟨As,hAs,Cs,hCs,heAs,hNs⟩ := exists_source_angularMoment_decay hPs hs hSs P
  obtain ⟨Ac,hAc,Cc,hCc,heAc,hNc⟩ := exists_source_angularMoment_decay hPc hs hSc P
  obtain ⟨Ass,hAss,Css,hCss,heAss,hNss⟩ :=
    exists_source_angularMoment_decay (pair_oneSubSpherical hPs hs) hs (support_oneSubSpherical hSs) P
  obtain ⟨Asc,hAsc,Csc,hCsc,heAsc,hNsc⟩ :=
    exists_source_angularMoment_decay (pair_oneSubSpherical hPc hs) hs (support_oneSubSpherical hSc) P
  obtain ⟨Acs,hAcs,Ccs,hCcs,heAcs,hNcs⟩ :=
    exists_source_angularMoment_decay (pair_cosineSquaredSource hPs) hs (support_cosineSquaredSource hSs) P
  obtain ⟨Acc,hAcc,Ccc,hCcc,heAcc,hNcc⟩ :=
    exists_source_angularMoment_decay (pair_cosineSquaredSource hPc) hs (support_cosineSquaredSource hSc) P
  let B := C₀+Cs+Cc+Css+Csc+Ccs+Ccc
  let K := 1+2*M^2+2*M
  let Y := Real.log (R-M)
  let I := ∫ x in Iic Y, Real.exp (x/2)
  have hI : 0 ≤ I := integral_nonneg fun x => (Real.exp_pos (x/2)).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨K^2*B*I,by positivity,fun m ω => ?_⟩
  let a := 1+|ω|
  let b := 1+|(m:ℝ)|
  let d := a^P*b^P
  have hd : 0 < d := by dsimp [d,a,b]; positivity
  let u := angularMoment (hJ.continuous 0) 2 (ω:ℂ) m
  let s := angularMoment hAs 2 (ω:ℂ) m
  let c := angularMoment hAc 2 (ω:ℂ) m
  let ss := angularMoment hAss 2 (ω:ℂ) m
  let sc := angularMoment hAsc 2 (ω:ℂ) m
  let cs := angularMoment hAcs 2 (ω:ℂ) m
  let cc := angularMoment hAcc 2 (ω:ℂ) m
  let F₁ := fun r => combineAngularMoments M m ω (u r) (s r) (c r)
  let F₂ := fun r => combineAngularMoments M m ω (F₁ r)
    (combineAngularMoments M m ω (s r) (ss r) (sc r))
    (combineAngularMoments M m ω (c r) (cs r) (cc r))
  let Z := fun x => kerrRadialFactor M (m:ℝ) (ω:ℂ) x
  let J₁ := (Iic Y).indicator (fun x => Z x • F₁ (M+Real.exp x))
  let J₂ := (Iic Y).indicator (fun x => Z x • F₂ (M+Real.exp x))
  have hF₂c : Continuous F₂ := by
    have u' : Continuous u := angularMoment_continuous (hJ.continuous 0) 2 (ω:ℂ) m
    have s' : Continuous s := angularMoment_continuous hAs 2 (ω:ℂ) m
    have c' : Continuous c := angularMoment_continuous hAc 2 (ω:ℂ) m
    have ss' : Continuous ss := angularMoment_continuous hAss 2 (ω:ℂ) m
    have sc' : Continuous sc := angularMoment_continuous hAsc 2 (ω:ℂ) m
    have cs' : Continuous cs := angularMoment_continuous hAcs 2 (ω:ℂ) m
    have cc' : Continuous cc := angularMoment_continuous hAcc 2 (ω:ℂ) m
    unfold F₂ F₁ combineAngularMoments
    fun_prop
  let A := realAngularShift M m ω+M^2*ω^2
  have hA : 0 ≤ A := by dsimp [A,realAngularShift]; positivity
  have hBound (r : ℝ) (hr : r ∈ Icc M R) (hrM : M < r) : ‖F₂ r‖ ≤ A^2*(B/d) := by
    have hLift {k v : ℝ} (h₁ : v ≤ k/d) (h₂ : k ≤ B) : v ≤ B/d :=
      h₁.trans (div_le_div_of_nonneg_right h₂ hd.le)
    have hu₀ : ‖u r‖ ≤ B/d := hLift (h₀ r hr hrM m ω) (by dsimp [B]; linarith)
    have huS : ‖s r‖ ≤ B/d := hLift (hNs r hr hrM m ω) (by dsimp [B]; linarith)
    have huC : ‖c r‖ ≤ B/d := hLift (hNc r hr hrM m ω) (by dsimp [B]; linarith)
    have huSS : ‖ss r‖ ≤ B/d := hLift (hNss r hr hrM m ω) (by dsimp [B]; linarith)
    have huSC : ‖sc r‖ ≤ B/d := hLift (hNsc r hr hrM m ω) (by dsimp [B]; linarith)
    have huCS : ‖cs r‖ ≤ B/d := hLift (hNcs r hr hrM m ω) (by dsimp [B]; linarith)
    have huCC : ‖cc r‖ ≤ B/d := hLift (hNcc r hr hrM m ω) (by dsimp [B]; linarith)
    exact (combineAngularMoments_bound hM (combineAngularMoments_bound hM hu₀ huS huC)
      (combineAngularMoments_bound hM huS huSS huSC)
      (combineAngularMoments_bound hM huC huCS huCC)).trans_eq (by change A*(A*(B/d)) = _; ring)
  obtain ⟨hInt,hEst⟩ := radialDecayNorm_integrable (m := m) (ω := ω) hM hR hF₂c hBound
  have hGraph (x : ℝ) : realAngularAction M m ω
      (logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ) x) (J₁ x) ∧
      realAngularAction M m ω (J₁ x) (J₂ x) := by
    by_cases hx : x ≤ Y
    · let r := M+Real.exp x
      have hr : M < r := lt_add_of_pos_right _ (Real.exp_pos _)
      have hsu := angularMoment_one_add_spherical (b := 2) hP₀ hs m (ω:ℂ) hr
        (hJ.continuous 0) hAs hA₀ heAs
      have hss := angularMoment_one_add_spherical (b := 2) hPs hs m (ω:ℂ) hr hAs hAss heAs heAss
      have hsc := angularMoment_one_add_spherical (b := 2) hPc hs m (ω:ℂ) hr hAc hAsc heAc heAsc
      have hcu := angularMoment_cosineSquared (b := 2) m (ω:ℂ) hr (hJ.continuous 0) hAc hA₀ heAc
      have hcs := angularMoment_cosineSquared (b := 2) m (ω:ℂ) hr hAs hAcs heAs heAcs
      have hcc := angularMoment_cosineSquared (b := 2) m (ω:ℂ) hr hAc hAcc heAc heAcc
      have h₁ : realAngularAction M m ω (u r) (F₁ r) := realAngularAction_combine hsu hcu
      have h₂ : realAngularAction M m ω (F₁ r) (F₂ r) :=
        realAngularAction_combine (one_add_spherical_combine hsu hss hsc) (cosineSquared_combine hcu hcs hcc)
      simp only [J₁,J₂,indicator_of_mem (show x ∈ Iic Y from hx),logarithmicFrequencySource_eq_angularMoment]
      exact ⟨realAngularAction_smul_of h₁ (Z x),realAngularAction_smul_of h₂ (Z x)⟩
    · have hx' : Real.exp Y < Real.exp x := Real.exp_lt_exp.mpr (lt_of_not_ge hx)
      rw [show Real.exp Y = R-M from Real.exp_log (sub_pos.mpr hR)] at hx'
      have hr : M < M+Real.exp x := lt_add_of_pos_right _ (Real.exp_pos _)
      have hOut : R < M+Real.exp x := by linarith
      have hz : angularMoment (hJ.continuous 0) 2 (ω:ℂ) m (M+Real.exp x) = 0 :=
        angularMoment_zero_of_source_support _ _ _ _ _ (fun t ht _ θ hθ α =>
          hSupport (x := (t,M+Real.exp x,θ,α)) ⟨⟨ht,hr,hθ,mem_univ _⟩,Or.inr hOut⟩)
      have h0 : logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ) x = 0 := by
        rw [logarithmicFrequencySource_eq_angularMoment,hz,smul_zero]
      simp only [J₁,J₂,indicator_of_notMem (show x ∉ Iic Y from hx),h0]
      have hz₀ : realAngularAction M m ω 0 0 := realAngularAction_iff_coefficients.mpr (fun j => by simp)
      exact ⟨hz₀,hz₀⟩
  refine ⟨J₁,J₂,hInt,fun x => (hGraph x).1,fun x => (hGraph x).2,?_⟩
  have hA_le : A ≤ K*(a^2*b^2) := shiftedAngularSize_bound hM m ω
  calc
    (∫ x, ‖J₂ x‖) ≤ (A^2*(B/d))*I := hEst
    _ ≤ ((K*(a^2*b^2))^2*(B/d))*I := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hA_le _) (div_nonneg hB hd.le)) hI
    _ = K^2*B*I/(a^N*b^N) := by
      have ha : a ≠ 0 := by dsimp [a]; positivity
      have hb : b ≠ 0 := by dsimp [b]; positivity
      dsimp only [d,P]
      rw [pow_add,pow_add]
      field_simp [ha,hb]

/-- Localized smooth geometric solutions supply the rapid graph bound for
the actual canonical switched source. -/
theorem Solves.switchedSource_real_angular_graph_decay
    {M R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hLoc : Localized M R₀ f g) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (ω : ℝ),
    let hJ := (Smooth.regular u v M).source_spec
    let L := logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ)
    ∃ J₁ J₂ : ℝ → AngularCoefficients, Integrable J₂ ∧
      (∀ x, realAngularAction M m ω (L x) (J₁ x)) ∧
      (∀ x, realAngularAction M m ω (J₁ x) (J₂ x)) ∧
      (∫ x, ‖J₂ x‖) ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  let R := max (M+1) (R₀+128*2)
  have hR : M < R := (lt_add_of_pos_right M zero_lt_one).trans_le (le_max_left _ _)
  apply (Smooth.regular u v M).logarithmicFrequencySource_real_angular_graph_decay hM hR
    (Smooth.regular u v M).source_spec _ N
  intro x hx
  have he := hx.1
  have hz : switchedSource M u v 0 x.1 x.2.1 x.2.2.1 = 0 := by
    by_contra hne
    have hh := h.source_support hM hLoc 0 (show 0 < x.1 from he.1).le (show M < x.2.1 from he.2.1).le
      (Ioo_subset_Icc_self he.2.2.1) hne
    rcases hx.2 with htime | hr
    · exact htime hh.1
    · have hle : x.2.1 ≤ R := hh.2.trans ((by linarith [hh.1.2] : R₀+128*x.1 ≤ R₀+128*2).trans
        (le_max_right _ _))
      exact hr.not_ge hle
  change lift (switchedSource M u v 0) x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
  simp only [Chart.lift,hz,ContinuousMap.zero_apply]

set_option maxHeartbeats 1150000 in
/-- The real exterior angular limit has rapid decay jointly in the real
frequency and azimuthal index, up to the explicit radial threshold factors. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_exterior_decay
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0),
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m (ω:ℂ)
    ∃ (n₀ : ℕ) (hSmall : ∀ k : ℕ, 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k))
      (U : ℝ → AngularCoefficients), ∀ y,
      let Wₖ := fun k => kerrRealCumulativeResponse hM m (n₀+k) ω hω hκ (hSmall k) L y
      SphericalDomain m (U y) ∧ Tendsto Wₖ atTop (𝓝 (U y)) ∧
      Tendsto (fun k => exteriorPolarProfile M m (ω:ℂ) y (Wₖ k)) atTop
        (𝓝 (exteriorPolarProfile M m (ω:ℂ) y (U y))) ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.exp y →
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (U y)‖ ≤
          (1+M/δ)*(Real.sqrt |ω|)⁻¹*(realFrequencyLog M m ω)^2*
            (C/((1+|ω|)^N*(1+|(m:ℝ)|)^N)) := by
  let R := max (M+1) (R₀+v*2)
  have hR : M < R := (lt_add_of_pos_right M zero_lt_one).trans_le (le_max_left _ _)
  obtain ⟨Cs,hCs,hSource⟩ := hF.logarithmicFrequencySource_real_angular_graph_decay hM hR
    h.components h.sourceCylinderSupport (N+2)
  obtain ⟨Co,hCo,hObs⟩ := polarGraphObservation_uniform_norm
  obtain ⟨Cg,hCg,hLimit⟩ := h.cumulativeFrequencyResponse_real_exterior_limit hM
  let K := 1+2*M^2+2*M
  let C := Cg*Co*K*Cs
  refine ⟨C,by dsimp [C,K]; positivity,?_⟩
  intro m ω hω hκ
  obtain ⟨J₁,J₂,hInt,h₁,h₂,hSrc⟩ := hSource m ω
  obtain ⟨n₀,hn,U,hU⟩ := hLimit m hω hκ hInt h₁ h₂
  refine ⟨n₀,hn,U,fun y => ?_⟩
  obtain ⟨hd,hUt,hP,hEst⟩ := hU y
  refine ⟨hd,hUt,hP,?_⟩
  intro δ hδ hrs
  let a := 1+|ω|
  let b := 1+|(m:ℝ)|
  let A := realAngularShift M m ω+M^2*ω^2
  let Lg := (realFrequencyLog M m ω)^2
  let Ls := ∫ x, ‖J₂ x‖
  let D := (1+M/δ)*(Real.sqrt |ω|)⁻¹
  have hA : 0 ≤ A := by dsimp [A,realAngularShift]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hLs : 0 ≤ Ls := integral_nonneg fun _ => norm_nonneg _
  have hAB : A ≤ K*(a^2*b^2) := shiftedAngularSize_bound hM m ω
  have hBnd : Cg*‖polarGraphObservation m‖*A*Lg*Ls ≤
      Cg*Co*(K*(a^2*b^2))*Lg*(Cs/(a^(N+2)*b^(N+2))) := by
    have h₀ := mul_le_mul_of_nonneg_left (hObs m) hCg.le
    have h₁ := mul_le_mul h₀ hAB hA (mul_nonneg hCg.le hCo)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (realFrequencyLog M m ω))
    exact mul_le_mul h₂ hSrc hLs (by dsimp [Lg,K,a,b]; positivity)
  calc
    _ ≤ D*(Cg*‖polarGraphObservation m‖*A*Lg*Ls) := hEst hδ hrs
    _ ≤ D*(Cg*Co*(K*(a^2*b^2))*Lg*(Cs/(a^(N+2)*b^(N+2)))) :=
      mul_le_mul_of_nonneg_left hBnd hD
    _ = _ := by
      have ha : a ≠ 0 := by dsimp [a]; positivity
      have hb : b ≠ 0 := by dsimp [b]; positivity
      change _ = D*Lg*(C/(a^N*b^N))
      dsimp only [C]
      rw [pow_add,pow_add]
      field_simp [ha,hb]

end
end ExtremalKerr
