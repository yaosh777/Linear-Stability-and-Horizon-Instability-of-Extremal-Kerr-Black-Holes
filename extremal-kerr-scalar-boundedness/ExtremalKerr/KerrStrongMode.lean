import ExtremalKerr.KerrAngularModeProfiles
import ExtremalKerr.KerrModeForcing
import ExtremalKerr.KerrModeEquation
import ExtremalKerr.AngularWeakDomain
import ExtremalKerr.KerrContourGreenCenter

/-! The stationary equation in the complete angular coefficient space. -/

namespace ExtremalKerr.Chart
noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology
open AngularSpectral Radial.Entire
attribute [local instance] positivePeriod

/-- Express a continuous modal profile in the logarithmic Green variable. -/
def logarithmicPolarMode (M : ℝ) (ζ : ℂ) (m : ℤ) {u : ℝ → ℝ → ℂ}
    (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2)) (y : ℝ) : AngularCoefficients :=
  kerrRadialFactor M (m : ℝ) ζ y • polarCoefficients m (polarCurve hu (M+Real.exp y))

set_option maxHeartbeats 1800000 in
/-- A pointwise stationary mode with continuous radial and polar
derivatives solves the strong equation in the full angular domain. -/
theorem strong_logarithmic_mode {M : ℝ} (ζ : ℂ) (m : ℤ)
    {u ur urr uθ uθθ S : ℝ → ℝ → ℂ}
    (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hur : Continuous (fun p : ℝ × ℝ => ur p.1 p.2))
    (hurr : Continuous (fun p : ℝ × ℝ => urr p.1 p.2))
    (huθ : Continuous (fun p : ℝ × ℝ => uθ p.1 p.2))
    (hS : Continuous (fun p : ℝ × ℝ => S p.1 p.2))
    (hRad : ∀ r > M, ∀ θ ∈ Ioo 0 Real.pi,
      HasDerivAt (u · θ) (ur r θ) r ∧ HasDerivAt (ur · θ) (urr r θ) r)
    (hPolar : ∀ r > M, ∀ θ ∈ Ioo 0 Real.pi,
      HasDerivAt (u r) (uθ r θ) θ ∧ HasDerivAt (uθ r) (uθθ r θ) θ)
    (hEq : ∀ r > M, ∀ θ ∈ Ioo 0 Real.pi,
      (delta M r:ℂ)*urr r θ +
        (2*((r:ℂ)-M)+4*(M:ℂ)*r*(-I*ζ)+2*M*I*m)*ur r θ +
        ((timeCoeff M r θ:ℂ)*ζ^2-2*I*M*ζ)*u r θ +
        (uθθ r θ+(Real.cos θ/Real.sin θ:ℝ)*uθ r θ-(m:ℂ)^2/(Real.sin θ:ℂ)^2*u r θ) =
        S r θ) :
    let U := logarithmicPolarMode M ζ m hu
    let L := logarithmicPolarMode M ζ m hS
    ∃ (V : ℝ → AngularCoefficients) (hDom : ∀ y, SphericalDomain m (U y)),
      (∀ y, HasDerivAt U (V y) y) ∧
      ∀ y, HasDerivAt V (L y - kerrModeAxisQ M (m:ℝ) (ζ,0) y • U y +
        (sphericalOperator m (U y) (hDom y) + kerrModePotential M m ζ (U y))) y := by
  intro U₀ L₀
  let T := kerrRadialFactor M (m:ℝ) ζ
  let B := kerrRadialDrift M (m:ℝ) ζ
  let x := Real.exp
  let r := fun y => M+x y
  let q := kerrModeAxisQ M (m:ℝ) (ζ,0)
  let c := (M:ℂ)^2*ζ^2
  let R := fun y θ => T y*u (r y) θ
  let L := fun y θ => T y*S (r y) θ
  let K := fun r θ =>
    (delta M r:ℂ)*urr r θ +
      (2*((r:ℂ)-M)+4*(M:ℂ)*r*(-I*ζ)+2*M*I*m)*ur r θ +
      ((timeCoeff M r θ:ℂ)*ζ^2-2*I*M*ζ)*u r θ
  let P := fun y θ => T y*K (r y) θ
  let V := fun y θ => T y*((x y:ℂ)*ur (r y) θ+B y*u (r y) θ)
  let D := fun y θ => P y θ - (q y+c*(Real.cos θ:ℂ)^2)*R y θ
  let A := fun y θ => P y θ - L y θ
  have hr (y : ℝ) : M < r y := lt_add_of_pos_right _ (Real.exp_pos _)
  have rCont : Continuous r := continuous_const.add Real.continuous_exp
  have xCont : Continuous x := Real.continuous_exp
  have TCont : Continuous T := continuous_iff_continuousAt.mpr fun y =>
    (kerrRadialFactor_deriv M (m:ℝ) ζ y).continuousAt
  have BCont : Continuous B := continuous_iff_continuousAt.mpr fun y =>
    (kerrRadialDrift_deriv M (m:ℝ) ζ y).continuousAt
  have QCont : Continuous q := by
    unfold q kerrModeAxisQ kerrSeparatedQ separatedQ endpointPosition radialSeparation
    simp_rw [div_eq_mul_inv,← exp_neg]
    fun_prop
  have hMap : Continuous (fun p : ℝ × ℝ => (r p.1,p.2)) :=
    (rCont.comp continuous_fst).prodMk continuous_snd
  have hR : Continuous (fun p : ℝ × ℝ => R p.1 p.2) :=
    (TCont.comp continuous_fst).mul (hu.comp hMap)
  have hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2) :=
    (TCont.comp continuous_fst).mul (hS.comp hMap)
  have hKrr : Continuous (fun p : ℝ × ℝ => (delta M p.1 : ℂ)) := by
    unfold delta
    fun_prop
  have hKr : Continuous (fun p : ℝ × ℝ =>
      2*((p.1:ℂ)-M)+4*(M:ℂ)*p.1*(-I*ζ)+2*M*I*m) := by fun_prop
  have hK₀ : Continuous (fun p : ℝ × ℝ =>
      (timeCoeff M p.1 p.2:ℂ)*ζ^2-2*I*M*ζ) := by
    unfold timeCoeff rho2
    fun_prop
  have hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2) :=
    ((hKrr.mul hurr).add (hKr.mul hur)).add (hK₀.mul hu)
  have hP : Continuous (fun p : ℝ × ℝ => P p.1 p.2) :=
    (TCont.comp continuous_fst).mul (hK.comp hMap)
  have hV : Continuous (fun p : ℝ × ℝ => V p.1 p.2) := by
    exact (TCont.comp continuous_fst).mul
      (((continuous_ofReal.comp (xCont.comp continuous_fst)).mul (hur.comp hMap)).add
        ((BCont.comp continuous_fst).mul (hu.comp hMap)))
  have hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) :=
    hP.sub (((QCont.comp continuous_fst).add
      (continuous_const.mul (((continuous_ofReal.comp Real.continuous_cos).comp continuous_snd).pow 2))).mul hR)
  have hA : Continuous (fun p : ℝ × ℝ => A p.1 p.2) := hP.sub hL
  have hRadial (y θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
      HasDerivAt (R · θ) (V y θ) y ∧ HasDerivAt (V · θ) (D y θ) y := by
    obtain ⟨hf,hg⟩ := hRad (r y) (hr y) θ hθ
    have he : (delta M (r y):ℂ)*urr (r y) θ +
        (2*(Real.exp y:ℂ)+4*(M:ℂ)*(M+Real.exp y)*(-I*ζ)+2*M*I*(m:ℝ))*ur (r y) θ +
        ((timeCoeff M (r y) θ:ℂ)*ζ^2-2*I*M*ζ)*u (r y) θ + 0 =
          K (r y) θ := by
      simp [K,r,x,Complex.ofReal_intCast]
    obtain ⟨hF,hG⟩ := kerrRadialConjugation_of_regular (M := M) (m := (m:ℝ)) (ζ := ζ)
      (y := y) (θ := θ) (a := 0) hf hg he
    refine ⟨hF,?_⟩
    simpa only [D,P,q,c,R,T,r,x,mul_zero,sub_zero] using hG
  have hAngular (y θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
      A y θ = -T y*uθθ (r y) θ -
        (Real.cos θ/Real.sin θ : ℝ)*(T y*uθ (r y) θ) +
        (m:ℂ)^2/(Real.sin θ:ℂ)^2*R y θ := by
    have hMode := hEq (r y) (hr y) θ hθ
    change K (r y) θ +
      (uθθ (r y) θ+(Real.cos θ/Real.sin θ:ℝ)*uθ (r y) θ-
        (m:ℂ)^2/(Real.sin θ:ℂ)^2*u (r y) θ) = S (r y) θ at hMode
    dsimp only [A,P,L,R]
    linear_combination T y * hMode
  let Uc := fun y => polarCoefficients m (polarCurve hR y)
  let Ac := fun y => polarCoefficients m (polarCurve hA y)
  let Vc := fun y => polarCoefficients m (polarCurve hV y)
  let Dc := fun y => polarCoefficients m (polarCurve hD y)
  let Lc := fun y => polarCoefficients m (polarCurve hL y)
  have hUcEq : Uc = U₀ := by
    funext y
    have he : polarCurve hR y = T y • polarCurve hu (r y) := by
      ext θ
      rfl
    exact (congrArg (polarCoefficients m) he).trans (map_smul _ _ _)
  have hLcEq : Lc = L₀ := by
    funext y
    have he : polarCurve hL y = T y • polarCurve hS (r y) := by
      ext θ
      rfl
    exact (congrArg (polarCoefficients m) he).trans (map_smul _ _ _)
  have hUc (y : ℝ) : HasDerivAt Uc (Vc y) y :=
    polarCoefficients_hasDerivAt m hR hV univ_mem (fun t _ θ hθ => (hRadial t θ hθ).1)
  have hVc (y : ℝ) : HasDerivAt Vc (Dc y) y :=
    polarCoefficients_hasDerivAt m hV hD univ_mem (fun t _ θ hθ => (hRadial t θ hθ).2)
  have hOp (y : ℝ) : ∃ hDom : SphericalDomain m (Uc y),
      sphericalOperator m (Uc y) hDom = Ac y := by
    let f := R y
    let df := fun θ => T y*uθ (r y) θ
    let ddf := fun θ => T y*uθθ (r y) θ
    have hf : Continuous f := hR.comp (continuous_const.prodMk continuous_id)
    have hdf : Continuous df := continuous_const.mul (huθ.comp (continuous_const.prodMk continuous_id))
    have hfd (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : HasDerivAt f (df θ) θ :=
      ((hPolar (r y) (hr y) θ hθ).1).const_mul (T y)
    have hdd (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : HasDerivAt df (ddf θ) θ :=
      ((hPolar (r y) (hr y) θ hθ).2).const_mul (T y)
    have hKA : (polarFourier m).symm (Ac y) =ᵐ[polarArea]
        fun θ => -ddf θ - ((Real.cos θ/Real.sin θ:ℝ):ℂ)*df θ +
          (m:ℂ)^2/(Real.sin θ:ℂ)^2*f θ := by
      apply (polarCoefficients_polarCurve_ae m hA y).trans
      filter_upwards [polarArea_ae_polarInterval] with θ hθ
      rw [hAngular y θ hθ]
      dsimp only [df,ddf,f]
      ring
    obtain ⟨hDom,hEq⟩ := polarFourier_domain_of_angularExpression m
      (polarCoefficients_polarCurve_ae m hR y) hKA hf.continuousOn hdf.continuousOn hfd hdd
    simpa only [LinearIsometryEquiv.apply_symm_apply,Uc,Ac] using
      (show ∃ hDom : SphericalDomain m (polarFourier m ((polarFourier m).symm (Uc y))),
        sphericalOperator m (polarFourier m ((polarFourier m).symm (Uc y))) hDom =
          polarFourier m ((polarFourier m).symm (Ac y)) from ⟨hDom,hEq⟩)
  choose hDom hAction using hOp
  rw [← hUcEq,← hLcEq]
  refine ⟨Vc,hDom,hUc,?_⟩
  intro y
  apply (hVc y).congr_deriv
  have he : polarCurve hD y = polarCurve hL y - q y • polarCurve hR y +
      (polarCurve hA y + (-c) • (cosineSquaredPolar*polarCurve hR y)) := by
    ext θ
    simp only [polarCurve_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,
      cosineSquaredPolar,ContinuousMap.coe_mk,D,A]
    ring
  change polarCoefficients m (polarCurve hD y) =
    polarCoefficients m (polarCurve hL y) - q y • Uc y +
      (sphericalOperator m (Uc y) (hDom y)+kerrModePotential M m ζ (Uc y))
  rw [he,map_add,map_add,map_sub,map_smul,map_smul,polarCoefficients_cosineSquared,hAction]
  simp only [Uc,Ac,c,kerrModePotential,kerrAngularPerturbation,smul_apply,neg_mul]

def logarithmicModeValue (M s : ℝ) (m : ℤ) (U V : Energy.Profile) (y θ : ℝ) : ℂ :=
  kerrRadialFactor M (m:ℝ) ((s:ℂ)*I) y * profileMode m U.u V.u (M+Real.exp y) θ

theorem logarithmicModeValue_continuous (M s : ℝ) (m : ℤ) (U V : Energy.Profile) :
    Continuous (fun p : ℝ × ℝ => logarithmicModeValue M s m U V p.1 p.2) := by
  have hT : Continuous (kerrRadialFactor M (m:ℝ) ((s:ℂ)*I)) :=
    continuous_iff_continuousAt.mpr fun y => (kerrRadialFactor_deriv M _ _ y).continuousAt
  have hMap : Continuous (fun p : ℝ × ℝ => (M+Real.exp p.1,p.2)) := by fun_prop
  have hF := (profileMode_continuous m U.u V.u).comp hMap
  exact (hT.comp continuous_fst).mul hF

def logarithmicModeCoefficients (M s : ℝ) (m : ℤ) (U V : Energy.Profile) (y : ℝ) :
    AngularCoefficients :=
  polarCoefficients m (polarCurve (logarithmicModeValue_continuous M s m U V) y)

/-- The stationary Cauchy transform solves the strong logarithmic equation. -/
theorem PairAt.strongMode {M b s : ℝ} {u : Function4} {U V : Energy.Profile}
    {J : Fin 7 → Field} {Z : ℝ → ℝ → RingField} {χ : ℝ → ℂ} {F : Field}
    (h : PairAt M 0 u U V) (hs : StationaryState M s J u Z)
    (hJ : SourceComponents M χ F J) (hc : Switch χ b) (m : ℤ) :
    let ζ : ℂ := (s:ℂ)*I
    let R := logarithmicModeCoefficients M s m U V
    let L := logarithmicSourceCoefficients M b s (hJ.continuous 0) m
    ∃ (V₁ : ℝ → AngularCoefficients) (hDom : ∀ y, SphericalDomain m (R y)),
      (∀ y, HasDerivAt R (V₁ y) y) ∧
      ∀ y, HasDerivAt V₁ (L y - kerrModeAxisQ M (m:ℝ) (ζ,0) y • R y +
        (sphericalOperator m (R y) (hDom y) + kerrModePotential M m ζ (R y))) y := by
  intro ζ R L
  have hPeriod (r : ℝ) (hr : M < r) (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
      Function.Periodic (fun a => u 0 r θ a) (2*Real.pi) := by
    intro a
    change u 0 r θ (a+2*Real.pi) = u 0 r θ a
    rw [← hs.represents r hr θ (Ioo_subset_Icc_self hθ) (a+2*Real.pi),
      ← hs.represents r hr θ (Ioo_subset_Icc_self hθ) a]
    simp
  have hU := profileMode_continuous m U.u V.u
  have hL := stationaryModeSource_continuous (hJ.continuous 0) b s m
  have hRad (r : ℝ) (hr : M < r) (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :=
    (show HasDerivAt (fun x => profileMode m U.u V.u x θ) (profileMode m U.v V.v r θ) r ∧
      HasDerivAt (fun x => profileMode m U.v V.v x θ) (profileMode m U.rr V.rr r θ) r from
      let hh := h.modeJet hPeriod m hr hθ; ⟨hh.1,hh.2.1⟩)
  have hPolar (r : ℝ) (hr : M < r) (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :=
    (show HasDerivAt (profileMode m U.u V.u r) (profileMode m U.q V.q r θ) θ ∧
      HasDerivAt (profileMode m U.q V.q r) (profileMode m U.dd V.dd r θ) θ from
      let hh := h.modeJet hPeriod m hr hθ; ⟨hh.2.2.1,hh.2.2.2.1⟩)
  have hStrong := strong_logarithmic_mode ζ m hU (profileMode_continuous m U.v V.v)
    (profileMode_continuous m U.rr V.rr) (profileMode_continuous m U.q V.q) hL hRad hPolar (fun r hr θ hθ => by
      have hEq := h.stationaryMode hs m hr hθ
      have he : chartMode m (rhs s J r θ) = stationaryModeSource b s J m r θ := by
        unfold stationaryModeSource
        exact congrArg (chartMode m) (funext (hJ.rhs_eq_compact hc s hr hθ))
      exact hEq.trans he)
  have hREq : R = logarithmicPolarMode M ζ m hU := by
    funext y
    have he : polarCurve (logarithmicModeValue_continuous M s m U V) y =
        kerrRadialFactor M (m : ℝ) ζ y • polarCurve hU (M+Real.exp y) := by
      ext θ
      rfl
    exact (congrArg (polarCoefficients m) he).trans (map_smul _ _ _)
  have hLEq : L = logarithmicPolarMode M ζ m hL := by
    funext y
    have he : polarCurve (logarithmicModeSource_continuous M b s (hJ.continuous 0) m) y =
        kerrRadialFactor M (m : ℝ) ζ y • polarCurve hL (M+Real.exp y) := by
      ext θ
      rfl
    exact (congrArg (polarCoefficients m) he).trans (map_smul _ _ _)
  rw [hREq,hLEq]
  exact hStrong

end
end ExtremalKerr.Chart

