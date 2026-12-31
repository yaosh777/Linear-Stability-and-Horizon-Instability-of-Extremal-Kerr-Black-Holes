import ExtremalKerr.KerrRealSourceGraph
import ExtremalKerr.KerrFrequencyStripSource
import ExtremalKerr.AngularSpectralSummability

/-! Joint real-frequency and azimuthal decay of the switched source in powers of the angular graph. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory AngularSpectral Radial.Entire Chart Chart.Energy.Frame
open scoped Topology InnerProductSpace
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
    rw [angularMoment_eq_sourcePolarMoment]
    exact (polarFourier m).norm_map _
  rw [hNorm,mul_div_assoc]
  refine (continuousPolarToLp.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (le_div_iff₀ hden).mpr
  rw [mul_comm]
  exact hB r hr hrM m ω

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

private theorem real_radialFactor_norm {M : ℝ} (hM : 0 < M) (m ω x : ℝ) :
    ‖kerrRadialFactor M m (ω:ℂ) x‖ = Real.exp (x/2) := by
  have hp : 0 < M+Real.exp x := add_pos hM (Real.exp_pos x)
  have hn := kerrRadialFactor_weighted_norm hM m (ω:ℂ) x
  rw [show kerrAxisWeight M (ω:ℂ).im x = M+Real.exp x by simp [kerrAxisWeight],
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at hn
  exact mul_left_cancel₀ hp.ne' hn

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
      change ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) x • Q (M+Real.exp x)‖ ≤ _
      rw [norm_smul,real_radialFactor_norm hM,mul_comm (Real.exp (x/2))]
      exact mul_le_mul_of_nonneg_right (h _ ⟨hr.le,hxR⟩ hr) (Real.exp_pos _).le
    · rw [show G x = 0 from indicator_of_notMem hx _,show g x = 0 from indicator_of_notMem hx _,norm_zero]
  have hG : Integrable G := hg.mono' (hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall hbound)
  refine ⟨hG,?_⟩
  have he := integral_mono hG.norm hg hbound
  change (∫ x, ‖G x‖) ≤ D*∫ x in Iic Y, Real.exp (x/2)
  simpa only [g,integral_indicator measurableSet_Iic,integral_const_mul] using he

private theorem realAngularAction_add_of {M : ℝ} {m : ℤ} {ω : ℝ}
    {u v u' v' : AngularCoefficients}
    (hu : realAngularAction M m ω u u') (hv : realAngularAction M m ω v v') :
    realAngularAction M m ω (u+v) (u'+v') := by
  rw [realAngularAction_iff_coefficients] at hu hv ⊢
  intro j
  simp only [map_add,lp.coeFn_add,Pi.add_apply]
  linear_combination hu j+hv j

private theorem realAngularAction_combine_steps {M : ℝ} {m : ℤ} {ω : ℝ}
    {u s v u' s' v' : AngularCoefficients}
    (hu : realAngularAction M m ω u u') (hs : realAngularAction M m ω s s')
    (hv : realAngularAction M m ω v v') :
    realAngularAction M m ω (combineAngularMoments M m ω u s v)
      (combineAngularMoments M m ω u' s' v') :=
  realAngularAction_add_of
    (realAngularAction_add_of (realAngularAction_smul_of hu _) hs)
    (realAngularAction_smul_of hv _)

private theorem combineAngularMoments_smul (M : ℝ) (m : ℤ) (ω : ℝ) (z : ℂ)
    (u s v : AngularCoefficients) :
    combineAngularMoments M m ω (z • u) (z • s) (z • v) =
      z • combineAngularMoments M m ω u s v := by
  simp only [combineAngularMoments,smul_smul,smul_add,mul_comm]

private def logAngularMoment (M : ℝ) {A : Field} (hA : Joint A) (m : ℤ) (ω x : ℝ) :
    AngularCoefficients :=
  kerrRadialFactor M (m:ℝ) (ω:ℂ) x • angularMoment hA 2 (ω:ℂ) m (M+Real.exp x)

private theorem logAngularMoment_integrable_decay {M R : ℝ} {U V : Fields} {F : Function4}
    (hM : 0 < M) (hR : M < R) (hF : Pair M U V F) (hs : SmoothPair M U V)
    (hS : SourceCylinderSupport M R F) {A : Field} (hA : Joint A)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, ∀ ω : ℝ, Integrable (logAngularMoment M hA m ω) ∧
      (∫ x, ‖logAngularMoment M hA m ω x‖) ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) ∧
      ∀ x, ‖logAngularMoment M hA m ω x‖ ≤ Real.exp (x/2)*(C/((1+|ω|)^N*(1+|(m:ℝ)|)^N)) := by
  obtain ⟨C,hC,hBound⟩ := source_angularMoment_decay hF hs hS hA heA N
  let Y := Real.log (R-M)
  let K := ∫ x in Iic Y, Real.exp (x/2)
  have hK : 0 ≤ K := integral_nonneg (fun x => (Real.exp_pos (x/2)).le)
  refine ⟨C*(K+1),by positivity,fun m ω => ?_⟩
  have hC₁ : C ≤ C*(K+1) := by nlinarith only [mul_nonneg hC hK]
  have hCK : C*K ≤ C*(K+1) := by linarith only [hC]
  have hden : 0 ≤ (1+|ω|)^N*(1+|(m:ℝ)|)^N := by positivity
  have hCut (x : ℝ) :
      (Iic Y).indicator (logAngularMoment M hA m ω) x = logAngularMoment M hA m ω x := by
    by_cases hx : x ∈ Iic Y
    · exact indicator_of_mem hx _
    · let r := M+Real.exp x
      have hx' : Real.exp Y < Real.exp x := Real.exp_lt_exp.mpr (lt_of_not_ge hx)
      rw [show Real.exp Y = R-M from Real.exp_log (sub_pos.mpr hR)] at hx'
      have hr : M < r := lt_add_of_pos_right _ (Real.exp_pos _)
      have hOut : R < r := by dsimp only [r]; linarith
      have hz : angularMoment hA 2 (ω:ℂ) m r = 0 :=
        angularMoment_zero_of_source_support hA 2 (ω:ℂ) m r (fun t ht _ θ hθ a => by
          have he : (t,r,θ,a) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
          exact (heA he).trans (hS (x := (t,r,θ,a)) ⟨he,Or.inr hOut⟩))
      rw [indicator_of_notMem hx]
      change 0 = _ • angularMoment hA 2 (ω:ℂ) m r
      rw [hz,smul_zero]
  obtain ⟨hInt,hEst⟩ := radialDecayNorm_integrable (m := m) (ω := ω) hM hR
    (angularMoment_continuous hA 2 (ω:ℂ) m) (fun r hr hrM => hBound r hr hrM m ω)
  change Integrable ((Iic Y).indicator (logAngularMoment M hA m ω)) at hInt
  change (∫ x, ‖(Iic Y).indicator (logAngularMoment M hA m ω) x‖) ≤
    (C/((1+|ω|)^N*(1+|(m:ℝ)|)^N))*K at hEst
  rw [funext hCut] at hInt hEst
  refine ⟨hInt,?_,?_⟩
  · exact (hEst.trans_eq (by rw [div_mul_eq_mul_div])).trans
      (div_le_div_of_nonneg_right hCK hden)
  · intro x
    by_cases hx : x ≤ Y
    · have hXR := Real.exp_le_exp.mpr hx
      rw [show Real.exp Y = R-M from Real.exp_log (sub_pos.mpr hR)] at hXR
      have hr : M < M+Real.exp x := lt_add_of_pos_right _ (Real.exp_pos x)
      change ‖kerrRadialFactor M (m:ℝ) (ω:ℂ) x • angularMoment hA 2 (ω:ℂ) m (M+Real.exp x)‖ ≤ _
      rw [norm_smul,real_radialFactor_norm hM]
      exact mul_le_mul_of_nonneg_left
        ((hBound _ ⟨hr.le,by linarith⟩ hr m ω).trans (div_le_div_of_nonneg_right hC₁ hden))
        (Real.exp_pos _).le
    · have hx' : x ∉ Iic Y := hx
      rw [← hCut x,indicator_of_notMem hx',norm_zero]
      positivity

set_option maxHeartbeats 2300000 in
/-- A compact smooth source lies in every finite angular graph power.
The bound is uniform jointly in the real frequency and azimuthal index. -/
private theorem logAngularMoment_graph_power_decay {M R : ℝ} (hM : 0 < M) (hR : M < R) (p : ℕ) :
    ∀ {U V : Fields} {F : Function4} {A : Field}, Pair M U V F → SmoothPair M U V →
      SourceCylinderSupport M R F → ∀ (hA : Joint A),
      EqOn (packed (lift A)) (packed F) (exterior M) → ∀ N : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, ∀ ω : ℝ,
        ∃ J : ℕ → ℝ → AngularCoefficients, J 0 = logAngularMoment M hA m ω ∧
          (∀ k ≤ p, Integrable (J k)) ∧
          (∀ k < p, ∀ x, realAngularAction M m ω (J k x) (J (k+1) x)) ∧
          (∫ x, ‖J p x‖) ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) ∧
          ∀ x, ‖J p x‖ ≤ Real.exp (x/2)*(C/((1+|ω|)^N*(1+|(m:ℝ)|)^N)) := by
  induction p with
  | zero =>
    intro U V F A hF hs hS hA heA N
    obtain ⟨C,hC,h⟩ := logAngularMoment_integrable_decay hM hR hF hs hS hA heA N
    refine ⟨C,hC,fun m ω => ?_⟩
    obtain ⟨hInt,hEst,hPoint⟩ := h m ω
    exact ⟨fun _ => logAngularMoment M hA m ω,rfl,fun _ _ => hInt,
      fun k hk => (Nat.not_lt_zero k hk).elim,hEst,hPoint⟩
  | succ p ih =>
    intro U V F A hF hs hS hA heA N
    have hFs := pair_oneSubSpherical hF hs
    have hFc := pair_cosineSquaredSource hF
    obtain ⟨As,hAs,hEs⟩ := hFs.extension hs
    obtain ⟨Ac,hAc,hEc⟩ := hFc.extension hs
    have heAs : EqOn (packed (lift As)) (packed (oneSubSpherical F)) (exterior M) := fun x hx =>
      hEs x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
    have heAc : EqOn (packed (lift Ac)) (packed (cosineSquaredSource F)) (exterior M) := fun x hx =>
      hEc x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
    obtain ⟨B₀,hB₀,hU⟩ := ih hF hs hS hA heA (N+2)
    obtain ⟨B₁,hB₁,hS'⟩ := ih hFs hs (support_oneSubSpherical hS) hAs heAs (N+2)
    obtain ⟨B₂,hB₂,hV⟩ := ih hFc hs (support_cosineSquaredSource hS) hAc heAc (N+2)
    let K := 1+2*M^2+2*M
    have hK : 0 ≤ K := by unfold K; positivity
    refine ⟨K*(B₀+B₁+B₂),by positivity,fun m ω => ?_⟩
    obtain ⟨U₀,hU₀,hUI,hUG,hUB,hUP⟩ := hU m ω
    obtain ⟨U₁,hU₁,hSI,hSG,hSB,hSP⟩ := hS' m ω
    obtain ⟨U₂,hU₂,hVI,hVG,hVB,hVP⟩ := hV m ω
    let J : ℕ → ℝ → AngularCoefficients
      | 0 => logAngularMoment M hA m ω
      | k+1 => fun x => combineAngularMoments M m ω (U₀ k x) (U₁ k x) (U₂ k x)
    refine ⟨J,rfl,?_,?_,?_⟩
    · intro k hk
      cases k with
      | zero =>
        change Integrable (logAngularMoment M hA m ω)
        rw [← hU₀]
        exact hUI 0 (Nat.zero_le p)
      | succ k =>
        have hk' : k ≤ p := Nat.le_of_succ_le_succ hk
        exact ((Integrable.smul (((realAngularShift M m ω-1:ℝ):ℂ)) (hUI k hk')).add (hSI k hk')).add
          (Integrable.smul (-(M:ℂ)^2*(ω:ℂ)^2) (hVI k hk'))
    · intro k hk x
      cases k with
      | zero =>
        change realAngularAction M m ω (logAngularMoment M hA m ω x)
          (combineAngularMoments M m ω (U₀ 0 x) (U₁ 0 x) (U₂ 0 x))
        rw [hU₀,hU₁,hU₂]
        let r := M+Real.exp x
        let z := kerrRadialFactor M (m:ℝ) (ω:ℂ) x
        have hr : M < r := lt_add_of_pos_right _ (Real.exp_pos _)
        have hSx := angularMoment_one_add_spherical (b := 2) hF hs m (ω:ℂ) hr hA hAs heA heAs
        have hCx := angularMoment_cosineSquared (b := 2) m (ω:ℂ) hr hA hAc heA heAc
        change realAngularAction M m ω (z • angularMoment hA 2 (ω:ℂ) m r)
          (combineAngularMoments M m ω (z • angularMoment hA 2 (ω:ℂ) m r)
            (z • angularMoment hAs 2 (ω:ℂ) m r) (z • angularMoment hAc 2 (ω:ℂ) m r))
        rw [combineAngularMoments_smul]
        exact realAngularAction_smul_of (realAngularAction_combine hSx hCx) z
      | succ k =>
        have hk' : k < p := Nat.lt_of_succ_lt_succ hk
        exact realAngularAction_combine_steps (hUG k hk' x) (hSG k hk' x) (hVG k hk' x)
    · let v (x : ℝ) := ‖U₀ p x‖+‖U₁ p x‖+‖U₂ p x‖
      let A := realAngularShift M m ω+M^2*ω^2
      let a := 1+|ω|
      let b := 1+|(m:ℝ)|
      let d := a^(N+2)*b^(N+2)
      have hA₀ : 0 ≤ A := by dsimp [A,realAngularShift]; positivity
      have hd : 0 < d := by unfold d a b; positivity
      have hInt₀ := hUI p le_rfl
      have hInt₁ := hSI p le_rfl
      have hInt₂ := hVI p le_rfl
      have hJ : Integrable (J (p+1)) :=
        ((Integrable.smul (((realAngularShift M m ω-1:ℝ):ℂ)) hInt₀).add hInt₁).add
          (Integrable.smul (-(M:ℂ)^2*(ω:ℂ)^2) hInt₂)
      have hVI : Integrable v := (hInt₀.norm.add hInt₁.norm).add hInt₂.norm
      have hPoint (x : ℝ) : ‖J (p+1) x‖ ≤ A*v x := by
        exact combineAngularMoments_bound hM (by unfold v; linarith [norm_nonneg (U₁ p x),norm_nonneg (U₂ p x)])
          (by unfold v; linarith [norm_nonneg (U₀ p x),norm_nonneg (U₂ p x)])
          (by unfold v; linarith [norm_nonneg (U₀ p x),norm_nonneg (U₁ p x)])
      have hI : (∫ x, v x) ≤ (B₀+B₁+B₂)/d := by
        unfold v
        have h01 : Integrable (fun x : ℝ => ‖U₀ p x‖+‖U₁ p x‖) := hInt₀.norm.add hInt₁.norm
        rw [integral_add h01 hInt₂.norm,integral_add hInt₀.norm hInt₁.norm,add_div,add_div]
        exact add_le_add (add_le_add hUB hSB) hVB
      have hA_le : A ≤ K*(a^2*b^2) := shiftedAngularSize_bound hM m ω
      have hB : 0 ≤ (B₀+B₁+B₂)/d := div_nonneg (by positivity) hd.le
      have hCancel : (K*(a^2*b^2))*((B₀+B₁+B₂)/d) =
          (K*(B₀+B₁+B₂))/(a^N*b^N) := by
        have ha : a ≠ 0 := by unfold a; positivity
        have hb : b ≠ 0 := by unfold b; positivity
        dsimp only [d]
        rw [pow_add,pow_add]
        field_simp [ha,hb]
      refine ⟨?_,?_⟩
      · calc
          _ ≤ ∫ x, A*v x := integral_mono hJ.norm (hVI.const_mul A) hPoint
          _ = A*∫ x, v x := integral_const_mul _ _
          _ ≤ A*((B₀+B₁+B₂)/d) := mul_le_mul_of_nonneg_left hI hA₀
          _ ≤ (K*(a^2*b^2))*((B₀+B₁+B₂)/d) := mul_le_mul_of_nonneg_right hA_le hB
          _ = _ := hCancel
      · intro x
        have hv : v x ≤ Real.exp (x/2)*((B₀+B₁+B₂)/d) := by
          rw [add_div,add_div,mul_add,mul_add]
          exact add_le_add (add_le_add (hUP x) (hSP x)) (hVP x)
        calc
          _ ≤ A*v x := hPoint x
          _ ≤ A*(Real.exp (x/2)*((B₀+B₁+B₂)/d)) := mul_le_mul_of_nonneg_left hv hA₀
          _ = Real.exp (x/2)*(A*((B₀+B₁+B₂)/d)) := by ring
          _ ≤ Real.exp (x/2)*((K*(a^2*b^2))*((B₀+B₁+B₂)/d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le hB) (Real.exp_pos _).le
          _ = _ := by rw [hCancel]

/-- The real logarithmic Cauchy source admits an integrable angular
graph chain of any order with rapid joint frequency and azimuthal decay. -/
theorem FrameSmooth.logarithmicFrequencySource_real_angular_graph_power_decay
    {M R : ℝ} {F : Field} {J : Fin 7 → Field}
    (hF : FrameSmooth M F) (hM : 0 < M) (hR : M < R)
    (hJ : SourceComponents M timeCutoff F J)
    (hSupport : SourceCylinderSupport M R (lift (J 0))) (p N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, ∀ ω : ℝ,
      ∃ G : ℕ → ℝ → AngularCoefficients,
        G 0 = logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ) ∧
        (∀ k ≤ p, Integrable (G k)) ∧
        (∀ k < p, ∀ x, realAngularAction M m ω (G k x) (G (k+1) x)) ∧
        (∫ x, ‖G p x‖) ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  obtain ⟨U,V,hs,hP⟩ := hF.pair_source
  let F₀ := Chart.source M timeCutoff (lift F)
  have hA₀ : EqOn (packed (lift (J 0))) (packed F₀) (exterior M) := fun x hx =>
    hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have hS₀ : SourceCylinderSupport M R F₀ := fun x hx => (hA₀ hx.1).symm.trans (hSupport hx)
  obtain ⟨C,hC,h⟩ := logAngularMoment_graph_power_decay hM hR p hP hs hS₀
    (hJ.continuous 0) hA₀ N
  refine ⟨C,hC,fun m ω => ?_⟩
  obtain ⟨G,hG₀,hInt,hAct,hEst,_⟩ := h m ω
  refine ⟨G,hG₀.trans ?_,hInt,hAct,hEst⟩
  funext x
  exact (logarithmicFrequencySource_eq_angularMoment (hJ.continuous 0) m (ω:ℂ) x).symm

/-- The squared graph estimate used by the qualitative exterior bound. -/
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
  obtain ⟨C,hC,h⟩ := hF.logarithmicFrequencySource_real_angular_graph_power_decay hM hR hJ hSupport 2 N
  refine ⟨C,hC,fun m ω => ?_⟩
  obtain ⟨G,hG₀,hInt,hAct,hEst⟩ := h m ω
  refine ⟨G 1,G 2,hInt 2 le_rfl,fun x => ?_,fun x => hAct 1 (by decide) x,hEst⟩
  rw [← hG₀]
  exact hAct 0 (by decide) x


private theorem Solves.switchedSource_cylinder_support
    {M R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hLoc : Localized M R₀ f g) (i : Fin 7) :
    SourceCylinderSupport M (max (M+1) (R₀+128*2)) (lift (switchedSource M u v i)) := by
  intro x hx
  have he := hx.1
  have hz : switchedSource M u v i x.1 x.2.1 x.2.2.1 = 0 := by
    by_contra hne
    have hh := h.source_support hM hLoc i (show 0 < x.1 from he.1).le
      (show M < x.2.1 from he.2.1).le (Ioo_subset_Icc_self he.2.2.1) hne
    rcases hx.2 with htime | hr
    · exact htime hh.1
    · have hle : x.2.1 ≤ max (M+1) (R₀+128*2) :=
        hh.2.trans ((by linarith [hh.1.2] : R₀+128*x.1 ≤ R₀+128*2).trans (le_max_right _ _))
      exact hr.not_ge hle
  change lift (switchedSource M u v i) x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
  simp only [Chart.lift,hz,ContinuousMap.zero_apply]

/-- Localized smooth geometric solutions supply every angular graph
power of the actual canonical switched source. -/
theorem Solves.switchedSource_real_angular_graph_power_decay
    {M R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hLoc : Localized M R₀ f g) (p N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, ∀ ω : ℝ,
      let hJ := (Smooth.regular u v M).source_spec
      ∃ G : ℕ → ℝ → AngularCoefficients,
        G 0 = logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ) ∧
        (∀ k ≤ p, Integrable (G k)) ∧
        (∀ k < p, ∀ x, realAngularAction M m ω (G k x) (G (k+1) x)) ∧
        (∫ x, ‖G p x‖) ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  let R := max (M+1) (R₀+128*2)
  have hR : M < R := (lt_add_of_pos_right M zero_lt_one).trans_le (le_max_left _ _)
  exact (Smooth.regular u v M).logarithmicFrequencySource_real_angular_graph_power_decay hM hR
    (Smooth.regular u v M).source_spec (h.switchedSource_cylinder_support hM hLoc 0) p N

/-- The squared graph estimate for the actual canonical switched source. -/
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
  obtain ⟨C,hC,hG⟩ := h.switchedSource_real_angular_graph_power_decay hM hLoc 2 N
  refine ⟨C,hC,fun m ω => ?_⟩
  obtain ⟨G,hG₀,hInt,hAct,hEst⟩ := hG m ω
  refine ⟨G 1,G 2,hInt 2 le_rfl,fun x => ?_,fun x => hAct 1 (by decide) x,hEst⟩
  rw [← hG₀]
  exact hAct 0 (by decide) x

private theorem angularSource_realEigenvalue_lower {M ω ν : ℝ} {m : ℤ}
    {e : AngularCoefficients} (he : SphericalDomain m e) (hNorm : ‖e‖ = 1)
    (hEig : sphericalOperator m e he+kerrModePotential M m (ω:ℂ) e = (ν:ℂ) • e) :
    -(M^2*ω^2) ≤ ν := by
  have hSum := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) e (sphericalOperator m e he))
  have hD : 0 ≤ (⟪e,sphericalOperator m e he⟫_ℂ).re := by
    change 0 ≤ Complex.reCLM ⟪e,sphericalOperator m e he⟫_ℂ
    rw [← hSum.tsum_eq]
    apply tsum_nonneg
    intro j
    change 0 ≤ (⟪e j,(sphericalValue m j:ℂ)*e j⟫_ℂ).re
    rw [← smul_eq_mul,inner_smul_right,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    have hj : 0 ≤ (⟪(e j:ℂ),e j⟫_ℂ).re := by
      change 0 ≤ RCLike.re ⟪(e j:ℂ),e j⟫_ℂ
      exact inner_self_nonneg (𝕜 := ℂ) (x := (e j:ℂ))
    exact mul_nonneg (sphericalValue_nonneg m j) hj
  have hV : ‖kerrModePotential M m (ω:ℂ)‖ ≤ M^2*ω^2 := by
    simpa only [kerrModePotential,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      kerrAngularPerturbation_physical_norm M m (ω:ℂ)
  have hInner := norm_inner_le_norm (𝕜 := ℂ) e (kerrModePotential M m (ω:ℂ) e)
  rw [hNorm,one_mul] at hInner
  have hVe := (kerrModePotential M m (ω:ℂ)).le_opNorm e
  rw [hNorm,mul_one] at hVe
  have hP := hInner.trans (hVe.trans hV)
  have hNeg : -(M^2*ω^2) ≤ (⟪e,kerrModePotential M m (ω:ℂ) e⟫_ℂ).re := by
    have hh := abs_re_le_norm ⟪e,kerrModePotential M m (ω:ℂ) e⟫_ℂ
    linarith only [hP,hh,neg_abs_le (⟪e,kerrModePotential M m (ω:ℂ) e⟫_ℂ).re]
  have hSelf : ⟪e,e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hNorm]; norm_num
  have hEq := congrArg (fun z : AngularCoefficients => (⟪e,z⟫_ℂ).re) hEig
  simp only [inner_add_right,inner_smul_right,hSelf,mul_one,add_re,ofReal_re] at hEq
  linarith only [hD,hNeg,hEq]

private theorem angularSource_mode_weight {M ω ν : ℝ} {m : ℤ}
    (hM : 0 < M) {e : AngularCoefficients} (he : SphericalDomain m e) (hNorm : ‖e‖ = 1)
    (hEig : sphericalOperator m e he+kerrModePotential M m (ω:ℂ) e = (ν:ℂ) • e) :
    let δ := realAngularShift M m ω
    let ρ := δ+ν
    1 ≤ ρ ∧ 1+|ν| ≤ δ*ρ := by
  intro δ ρ
  have hν₀ := angularSource_realEigenvalue_lower he hNorm hEig
  have hAbs : 0 ≤ 2*M*|(m:ℝ)*ω| := by positivity
  have hδ : 1 ≤ δ := by
    unfold δ realAngularShift
    linarith only [hAbs,show 0 ≤ M^2*ω^2 by positivity]
  have hρ : 1 ≤ ρ := by unfold ρ δ realAngularShift; linarith only [hν₀,hAbs]
  refine ⟨hρ,?_⟩
  by_cases hν : 0 ≤ ν
  · rw [abs_of_nonneg hν]
    have hh : 1+ν ≤ ρ := by unfold ρ; linarith only [hδ]
    exact hh.trans (le_mul_of_one_le_left (zero_le_one.trans hρ) hδ)
  · rw [abs_of_neg (lt_of_not_ge hν)]
    have hh : 1+-ν ≤ δ := by unfold δ realAngularShift; linarith only [hν₀,hAbs]
    exact hh.trans (le_mul_of_one_le_right (zero_le_one.trans hδ) hρ)


private theorem angularGraph_mode_bound {M ω ν : ℝ} {m : ℤ}
    (hM : 0 < M) {e : AngularCoefficients} (he : SphericalDomain m e) (hNorm : ‖e‖ = 1)
    (hEig : sphericalOperator m e he+kerrModePotential M m (ω:ℂ) e = (ν:ℂ) • e)
    {p : ℕ} {G : ℕ → AngularCoefficients}
    (hAct : ∀ k < p, realAngularAction M m ω (G k) (G (k+1))) :
    (1+|ν|)^p*‖⟪e,G 0⟫_ℂ‖ ≤ (realAngularShift M m ω)^p*‖G p‖ := by
  let δ := realAngularShift M m ω
  let ρ := δ+ν
  obtain ⟨hρ,hWeight⟩ := angularSource_mode_weight hM he hNorm hEig
  have hδ : 0 ≤ δ := by unfold δ realAngularShift; positivity
  have hE : realAngularAction M m ω e ((ρ:ℂ) • e) := by
    refine ⟨he,?_⟩
    rw [add_assoc,hEig,← add_smul]
    simp only [ρ,δ,ofReal_add]
  have hPair : ∀ k ≤ p, ⟪e,G k⟫_ℂ = (ρ:ℂ)^k*⟪e,G 0⟫_ℂ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hkp : k < p := by omega
      rw [realAngularAction_pair hE (hAct k hkp),ih (le_of_lt hkp),pow_succ]
      ring
  calc
    _ ≤ (δ*ρ)^p*‖⟪e,G 0⟫_ℂ‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hWeight _) (norm_nonneg _)
    _ = δ^p*‖⟪e,G p⟫_ℂ‖ := by
      rw [hPair p le_rfl,norm_mul,norm_pow,Complex.norm_of_nonneg (zero_le_one.trans hρ),mul_pow,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ _)
      simpa only [hNorm,one_mul] using norm_inner_le_norm e (G p)

private theorem angularGraph_fourierWeight {M C : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (m : ℤ) (ω : ℝ) (p N : ℕ) :
    (realAngularShift M m ω)^p*(C/((1+|ω|)^(N+2*p)*(1+|(m:ℝ)|)^(N+2*p))) ≤
      (1+2*M^2+2*M)^p*C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  let K := 1+2*M^2+2*M
  let a := 1+|ω|
  let b := 1+|(m:ℝ)|
  let δ := realAngularShift M m ω
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hδ : 0 ≤ δ := by unfold δ realAngularShift; positivity
  have hδ_le : δ ≤ K*(a^2*b^2) :=
    (le_add_of_nonneg_right (show 0 ≤ M^2*ω^2 by positivity)).trans (shiftedAngularSize_bound hM m ω)
  calc
    _ ≤ (K*(a^2*b^2))^p*(C/(a^(N+2*p)*b^(N+2*p))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hδ_le _)
        (div_nonneg hC (mul_nonneg (pow_nonneg ha.le _) (pow_nonneg hb.le _)))
    _ = _ := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,pow_add a,pow_add b]
      field_simp [ha.ne',hb.ne']
      dsimp only [K,a,b]
      ring

private theorem source_angularMoment_mode_pointwise_decay {M R : ℝ} {U V : Fields}
    {F : Function4} {A : Field} (hM : 0 < M) (hR : M < R) (hF : Pair M U V F)
    (hs : SmoothPair M U V) (hSupport : SourceCylinderSupport M R F)
    (hA : Joint A) (heA : EqOn (packed (lift A)) (packed F) (exterior M)) (p N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (ω ν : ℝ) (e : AngularCoefficients) (he : SphericalDomain m e),
      ‖e‖ = 1 →
      sphericalOperator m e he+kerrModePotential M m (ω:ℂ) e = (ν:ℂ) • e →
      ∀ r > M, (1+|ν|)^p*‖⟪e,angularMoment hA 2 (ω:ℂ) m r⟫_ℂ‖ ≤
        C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  obtain ⟨C,hC,hG⟩ := logAngularMoment_graph_power_decay hM hR p hF hs hSupport hA heA (N+2*p)
  let K := 1+2*M^2+2*M
  refine ⟨K^p*C,by unfold K; positivity,?_⟩
  intro m ω ν e he hNorm hEig r hr
  obtain ⟨G,hG₀,_,hAct,_,hPoint⟩ := hG m ω
  let y := Real.log (r-M)
  let δ := realAngularShift M m ω
  have hy := Real.exp_pos (y/2)
  have hδ : 0 ≤ δ := by unfold δ realAngularShift; positivity
  have hCoeff := angularGraph_mode_bound hM he hNorm hEig (G := fun k => G k y)
    (fun k hk => hAct k hk y)
  have hNorm₀ : ‖⟪e,G 0 y⟫_ℂ‖ = Real.exp (y/2)*‖⟪e,angularMoment hA 2 (ω:ℂ) m r⟫_ℂ‖ := by
    rw [hG₀]
    unfold logAngularMoment
    rw [inner_smul_right,norm_mul,real_radialFactor_norm hM]
    rw [show M+Real.exp y = r by rw [Real.exp_log (sub_pos.mpr hr)]; ring]
  rw [hNorm₀,mul_left_comm] at hCoeff
  apply (mul_le_mul_iff_of_pos_left hy).mp
  calc
    _ ≤ δ^p*‖G p y‖ := hCoeff
    _ ≤ δ^p*(Real.exp (y/2)*(C/((1+|ω|)^(N+2*p)*(1+|(m:ℝ)|)^(N+2*p)))) :=
      mul_le_mul_of_nonneg_left (hPoint y) (pow_nonneg hδ _)
    _ = Real.exp (y/2)*(δ^p*(C/((1+|ω|)^(N+2*p)*(1+|(m:ℝ)|)^(N+2*p)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (angularGraph_fourierWeight hM hC m ω p N) hy.le


set_option maxHeartbeats 1900000 in
/-- Pointwise spectral bounds for the actual switched source, its physical
radial derivative and its real-frequency derivative. Each bound holds
all the way down the open exterior with a constant independent of the radius. -/
theorem Solves.switchedSource_real_mode_jet_decay
    {M R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hLoc : Localized M R₀ f g) (p N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (ω ν : ℝ) (e : AngularCoefficients) (he : SphericalDomain m e),
      ‖e‖ = 1 →
      sphericalOperator m e he+kerrModePotential M m (ω:ℂ) e = (ν:ℂ) • e →
      ∀ r > M,
      let hJ := (Smooth.regular u v M).source_spec
      let D := C/((1+|ω|)^N*(1+|(m:ℝ)|)^N)
      (1+|ν|)^p*‖⟪e,angularMoment (hJ.continuous 0) 2 (ω:ℂ) m r⟫_ℂ‖ ≤ D ∧
      (1+|ν|)^p*‖⟪e,angularMoment (hJ.continuous 2) 2 (ω:ℂ) m r⟫_ℂ‖ ≤ D ∧
      (1+|ν|)^p*‖⟪e,angularMoment_frequencyDerivative (hJ.continuous 0) m ω r⟫_ℂ‖ ≤ D := by
  let R := max (M+1) (R₀+128*2)
  have hR : M < R := (lt_add_of_pos_right M zero_lt_one).trans_le (le_max_left _ _)
  let hF := Smooth.regular u v M
  let hJ := hF.source_spec
  let F₀ := Chart.source M timeCutoff (lift (Smooth.field u v))
  let Fω : Function4 := fun t r θ a => (I*(t:ℂ))*F₀ t r θ a
  obtain ⟨U,V,hs,hP⟩ := hF.pair_source
  change Pair M U V F₀ at hP
  have hT : Pair M U V (fun t _ _ _ => (t:ℂ)) := Pair.real (Regular.time contDiff_id)
  have hPω : Pair M U V Fω := ((pair_const M U V I).mul hT).mul hP
  have he₀ : EqOn (packed (lift (hF.source 0))) (packed F₀) (exterior M) := fun x hx =>
    hJ.values 0 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have he₂ : EqOn (packed (lift (hF.source 2))) (packed (Chart.R F₀)) (exterior M) := fun x hx =>
    hJ.values 2 x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
  have heω : EqOn (packed (lift (timeWeightedField (hF.source 0)))) (packed Fω) (exterior M) := by
    intro x hx
    change (I*(x.1:ℂ))*packed (lift (hF.source 0)) x = (I*(x.1:ℂ))*packed F₀ x
    rw [he₀ hx]
  have hS₀ : SourceCylinderSupport M R F₀ := fun x hx =>
    (he₀ hx.1).symm.trans (h.switchedSource_cylinder_support hM hLoc 0 hx)
  have hS₂ := hS₀.radial
  have hSω : SourceCylinderSupport M R Fω := hS₀.mul_left (fun t _ _ _ => I*(t:ℂ))
  obtain ⟨C₀,hC₀,h₀⟩ :=
    source_angularMoment_mode_pointwise_decay hM hR hP hs hS₀ (hJ.continuous 0) he₀ p N
  obtain ⟨C₂,hC₂,h₂⟩ :=
    source_angularMoment_mode_pointwise_decay hM hR (hP.radial hs) hs hS₂ (hJ.continuous 2) he₂ p N
  obtain ⟨Cω,hCω,hω⟩ :=
    source_angularMoment_mode_pointwise_decay hM hR hPω hs hSω
      (hJ.continuous 0).timeWeightedField heω p N
  let C := max (max C₀ C₂) Cω
  refine ⟨C,(hC₀.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
  intro m ω ν e he hNorm hEig r hr
  have hden : 0 ≤ (1+|ω|)^N*(1+|(m:ℝ)|)^N := by positivity
  have hC₀' : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂' : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCω' : Cω ≤ C := le_max_right _ _
  refine ⟨(h₀ m ω ν e he hNorm hEig r hr).trans (div_le_div_of_nonneg_right hC₀' hden),
    (h₂ m ω ν e he hNorm hEig r hr).trans (div_le_div_of_nonneg_right hC₂' hden),?_⟩
  rw [angularMoment_frequencyDerivative_eq_timeWeighted]
  exact (hω m ω ν e he hNorm hEig r hr).trans (div_le_div_of_nonneg_right hCω' hden)

set_option maxHeartbeats 1700000 in
/-- The projection of the actual switched source onto any normalized
real spheroidal mode has arbitrary spectral decay in the radial
integral, jointly with rapid frequency and azimuthal decay. -/
theorem Solves.switchedSource_real_mode_power_decay
    {M R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hLoc : Localized M R₀ f g) (p N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (ω ν : ℝ) (e : AngularCoefficients) (he : SphericalDomain m e),
      ‖e‖ = 1 →
      sphericalOperator m e he+kerrModePotential M m (ω:ℂ) e = (ν:ℂ) • e →
      let hJ := (Smooth.regular u v M).source_spec
      let L := logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ)
      let c (x : ℝ) := ⟪e,L x⟫_ℂ
      Integrable c ∧
        (1+|ν|)^p*(∫ x, ‖c x‖) ≤ C/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  let K := 1+2*M^2+2*M
  obtain ⟨C,hC,hG⟩ := h.switchedSource_real_angular_graph_power_decay hM hLoc p (N+2*p)
  refine ⟨K^p*C,by unfold K; positivity,?_⟩
  intro m ω ν e he hNorm hEig hJ L c
  obtain ⟨G,hG₀,hInt,hAct,hEst⟩ := hG m ω
  change G 0 = L at hG₀
  let δ := realAngularShift M m ω
  have hδ : 0 ≤ δ := by unfold δ realAngularShift; positivity
  have hCoeff (x : ℝ) : (1+|ν|)^p*‖c x‖ ≤ δ^p*‖G p x‖ := by
    have hB := angularGraph_mode_bound hM he hNorm hEig (G := fun k => G k x)
      (fun k hk => hAct k hk x)
    simpa only [hG₀,c] using hB
  have hL : Integrable L := by rw [← hG₀]; exact hInt 0 (Nat.zero_le p)
  have hc : Integrable c := (innerSL ℂ e).integrable_comp hL
  refine ⟨hc,?_⟩
  calc
    _ = ∫ x, (1+|ν|)^p*‖c x‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ x, δ^p*‖G p x‖ := integral_mono (hc.norm.const_mul _)
      ((hInt p le_rfl).norm.const_mul _) hCoeff
    _ = δ^p*(∫ x, ‖G p x‖) := integral_const_mul _ _
    _ ≤ δ^p*(C/((1+|ω|)^(N+2*p)*(1+|(m:ℝ)|)^(N+2*p))) :=
      mul_le_mul_of_nonneg_left hEst (pow_nonneg hδ _)
    _ ≤ _ := angularGraph_fourierWeight hM hC m ω p N


set_option maxHeartbeats 2300000 in
/-- The non-diagonal angular response to the localized Cauchy source
has an absolutely summable radial integral whenever the radial kernels
obey the indicated polynomial bound. -/
theorem Solves.switchedSource_real_offDiagonal_integrals_bound
    {M R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) (hLoc : Localized M R₀ f g) (P Q N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [DecidableEq ι] (m : ℤ) (ω : ℝ)
      {ν : ι → ℝ} {e : ι → AngularCoefficients} (_ : Orthonormal ℂ e)
      (hd : ∀ i, SphericalDomain m (e i)),
      (∀ i, sphericalOperator m (e i) (hd i)+kerrModePotential M m (ω:ℂ) (e i) = (ν i:ℂ) • e i) →
      ∀ {B : ℝ}, 0 ≤ B → ∀ {r : ι × ι → ℝ → ℂ},
      (∀ p, AEStronglyMeasurable (r p)) →
      (∀ p x, ‖r p x‖ ≤ B*((1+|ν p.1|)^P*(1+|ν p.2|)^Q)) →
      let hJ := (Smooth.regular u v M).source_spec
      let L := logarithmicFrequencySource M 2 (hJ.continuous 0) m (ω:ℂ)
      let σ := -M^2*ω^2
      let c : ℂ := -2*(M:ℂ)^2*(ω:ℂ)
      let V' := c • coefficientCosineSquared m+
        (2*(M:ℂ)^2*(ω:ℂ)-2*M*(m:ℝ)) • ContinuousLinearMap.id ℂ AngularCoefficients
      let A (p : ι × ι) (x : ℝ) :=
        if p.1 = p.2 then 0 else ⟪e p.1,V' (e p.2)⟫_ℂ*r p x*⟪e p.2,L x⟫_ℂ
      let a (p : ι × ι) := ∫ x, ‖A p x‖
      (∀ p, Integrable (A p)) ∧ Summable a ∧
        (∑' p, a p) ≤ ‖c‖*C*B*((1+(m.natAbs:ℝ))^2*(1+|σ|))^(P+2)*
          (1+|σ|)^(P+3)*(1+|σ| ^ 2)^2/((1+|ω|)^N*(1+|(m:ℝ)|)^N) := by
  obtain ⟨Cs,hCs,hSource⟩ := h.switchedSource_real_mode_power_decay hM hLoc (P+Q+5) N
  obtain ⟨C,hC,hMatrix⟩ := angularCosineSquared_double_sum_bound P Q
  refine ⟨C*Cs,mul_nonneg hC.le hCs,?_⟩
  intro ι _ m ω ν e he hd hEig B hB r hMeas hRad hJ L σ c V' A a
  let D := (1+|ω|)^N*(1+|(m:ℝ)|)^N
  have hD : 0 < D := by unfold D; positivity
  let E (p : ι × ι) := B*((1+|ν p.1|)^P*(1+|ν p.2|)^Q)
  have hE (p : ι × ι) : 0 ≤ E p := by unfold E; positivity
  let s (i : ι) (x : ℝ) := ⟪e i,L x⟫_ℂ
  let S (i : ι) := ∫ x, ‖s i x‖
  have hS₀ (i : ι) : 0 ≤ S i := integral_nonneg (fun x => norm_nonneg _)
  have hData (i : ι) : Integrable (s i) ∧ (1+|ν i|)^(P+Q+5)*S i ≤ Cs/D :=
    hSource m ω (ν i) (e i) (hd i) (he.1 i) (hEig i)
  have hEig' (i : ι) : sphericalOperator m (e i) (hd i)+(σ:ℂ) • coefficientCosineSquared m (e i) =
      (ν i:ℂ) • e i := by
    simpa only [σ,kerrModePotential,kerrAngularPerturbation,ofReal_neg,ofReal_mul,ofReal_pow,smul_apply] using hEig i
  let Z (p : ι × ι) := ⟪e p.1,coefficientCosineSquared m (e p.2)⟫_ℂ
  let W (p : ι × ι) := ‖Z p*(E p:ℂ)*(S p.2:ℂ)‖
  have hRadW (i j : ι) : ‖(E (i,j):ℂ)‖ ≤ B*((1+|ν i|)^P*(1+|ν j|)^Q) :=
    (Complex.norm_of_nonneg (hE (i,j))).le
  have hSW (j : ι) : ‖(S j:ℂ)‖ ≤ (Cs/D)/(1+|ν j|)^(P+Q+5) := by
    rw [Complex.norm_of_nonneg (hS₀ j)]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (hData j).2
  have hW := hMatrix m σ he hd hEig' (div_nonneg hCs hD.le) hB
    (r := fun p => (E p:ℂ)) (s := fun j => (S j:ℂ)) hRadW hSW
  have hCoef (i j : ι) (hij : i ≠ j) : ⟪e i,V' (e j)⟫_ℂ = c*Z (i,j) := by
    have hOrth : ⟪e i,e j⟫_ℂ = 0 := he.2 hij
    simp only [V',Z,add_apply,smul_apply,ContinuousLinearMap.id_apply,inner_add_right,inner_smul_right,
      hOrth,mul_zero,add_zero]
  have hPoint (p : ι × ι) (x : ℝ) : ‖A p x‖ ≤ (‖c‖*‖Z p‖*E p)*‖s p.2 x‖ := by
    rcases p with ⟨i,j⟩
    by_cases hij : i = j
    · simp only [A,ite_eq_left hij,norm_zero]
      positivity
    · dsimp only [A]
      rw [ite_eq_right hij,hCoef i j hij]
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRad (i,j) x) (by positivity)) (norm_nonneg _)
  have hAM (p : ι × ι) : AEStronglyMeasurable (A p) := by
    rcases p with ⟨i,j⟩
    by_cases hij : i = j
    · simp only [A,ite_eq_left hij]
      exact aestronglyMeasurable_const
    · simp only [A,ite_eq_right hij]
      exact (aestronglyMeasurable_const.mul (hMeas (i,j))).mul (hData j).1.aestronglyMeasurable
  have hAI (p : ι × ι) : Integrable (A p) :=
    ((hData p.2).1.norm.const_mul _).mono' (hAM p) (Eventually.of_forall (hPoint p))
  have hAB (p : ι × ι) : a p ≤ ‖c‖*W p := calc
    _ ≤ ∫ x, (‖c‖*‖Z p‖*E p)*‖s p.2 x‖ :=
      integral_mono (hAI p).norm ((hData p.2).1.norm.const_mul _) (hPoint p)
    _ = _ := by
      rw [integral_const_mul]
      change (‖c‖*‖Z p‖*E p)*S p.2 = ‖c‖*W p
      simp only [W,norm_mul,Complex.norm_of_nonneg (hE p),Complex.norm_of_nonneg (hS₀ p.2),mul_assoc]
  have hMaj : Summable (fun p : ι × ι => ‖c‖*W p) := hW.1.mul_left _
  have hSum := hMaj.of_nonneg_of_le (fun p => integral_nonneg (fun x => norm_nonneg _)) hAB
  refine ⟨hAI,hSum,?_⟩
  calc
    _ ≤ ∑' p : ι × ι, ‖c‖*W p := hSum.tsum_le_tsum hAB hMaj
    _ = ‖c‖*(∑' p : ι × ι, W p) := tsum_mul_left
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hW.2 (norm_nonneg c) using 1
      dsimp only [D]
      ring

set_option maxHeartbeats 1150000 in
/-- The real exterior angular limit has rapid decay jointly in the real
frequency and azimuthal index, up to the explicit radial threshold factors. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_exterior_decay_continuous
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M)
    (hF : FrameSmooth M F) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) {ω : ℝ} (hω : ω ≠ 0)
      (hκ : realKappa M (m:ℝ) ω ≠ 0),
    let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m (ω:ℂ)
    ∃ (n₀ : ℕ) (hSmall : ∀ k : ℕ, 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k))
      (U : ℝ → AngularCoefficients),
      Continuous (fun y => exteriorPolarProfile M m (ω:ℂ) y (U y)) ∧ ∀ y,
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
  obtain ⟨Cg,hCg,hLimit⟩ := h.cumulativeFrequencyResponse_real_exterior_limit_continuous hM
  let K := 1+2*M^2+2*M
  let C := Cg*Co*K*Cs
  refine ⟨C,by dsimp [C,K]; positivity,?_⟩
  intro m ω hω hκ
  obtain ⟨J₁,J₂,hInt,h₁,h₂,hSrc⟩ := hSource m ω
  obtain ⟨n₀,hn,U,hCont,hU⟩ := hLimit m hω hκ hInt h₁ h₂
  refine ⟨n₀,hn,U,hCont,fun y => ?_⟩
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

/-- Weighted decay in the real frequency, with the angular cutoff removed. -/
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
  obtain ⟨C,hC,hDecay⟩ := h.cumulativeFrequencyResponse_real_exterior_decay_continuous hM hF N
  refine ⟨C,hC,?_⟩
  intro m ω hω hκ L
  obtain ⟨n₀,hn,U,_,hU⟩ := hDecay m hω hκ
  exact ⟨n₀,hn,U,hU⟩
end
end ExtremalKerr
