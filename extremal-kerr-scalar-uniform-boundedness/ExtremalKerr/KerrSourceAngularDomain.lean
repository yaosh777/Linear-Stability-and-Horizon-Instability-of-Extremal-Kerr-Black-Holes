import ExtremalKerr.ComplexSphere
import ExtremalKerr.SourceTrace
import ExtremalKerr.KerrPolarProfiles
import ExtremalKerr.AngularWeakDomain

/-! Spherical operator graphs for the continuous extensions of regular frame expressions. -/

namespace ExtremalKerr
noncomputable section
open Complex MeasureTheory Set Filter AngularSpectral
open scoped Topology
attribute [local instance] positivePeriod

private theorem chartMode_add (m : ℤ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    chartMode m (fun a => f a+g a) = chartMode m f+chartMode m g := by
  let T : ℝ := 2*Real.pi-0
  let w := fun a : ℝ => fourier (-m) (a : AddCircle T)
  have hw : Continuous w := (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  have h (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable (fun a => w a • u a)
      volume 0 (2*Real.pi) := (hw.smul hu).intervalIntegrable _ _
  simp only [chartMode,fourierCoeffOn_eq_integral,smul_add]
  simpa only [T,w,smul_add] using
    congrArg (fun z : ℂ => (1/T:ℝ) • z) (intervalIntegral.integral_add (h _ hf) (h _ hg))

private theorem chartMode_mul_const_left (m : ℤ) (c : ℂ) (f : ℝ → ℂ) :
    chartMode m (fun a => c*f a) = c*chartMode m f :=
  fourierCoeffOn.const_mul f c m Real.two_pi_pos

namespace Chart.Energy.Frame

private theorem combine_continuous {a b : Fn} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => combine (a x) (b x)) := by
  unfold combine
  exact (continuous_ofReal.comp ha).add (continuous_const.mul (continuous_ofReal.comp hb))

private theorem polar_mode_interior_eq {A : ExtremalKerr.Field} (hA : Joint A)
    {t r θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (m : ℤ) {f : ℝ → ℂ}
    (hf : ∀ a, lift A t r θ a = f a) :
    azimuthPolar hA m (t,r) ⟨θ,Ioo_subset_Icc_self hθ⟩ = chartMode m f := by
  rw [azimuthPolar_apply,← chartMode_periodicLift]
  exact congrArg (chartMode m) (funext hf)

variable {M : ℝ} {U V : Fields}

set_option maxHeartbeats 850000 in
/-- The azimuthal mode of minus the spherical Laplacian is the action of
the diagonal spherical operator, including the regular polar endpoint traces. -/
theorem Pair.polarCoefficients_spherical {F : Function4} (hF : Pair M U V F)
    (hs : SmoothPair M U V) {A B : ExtremalKerr.Field} (hA : Joint A) (hB : Joint B)
    (hAF : EqOn (packed (lift A)) (packed F) (exterior M))
    (hBF : EqOn (packed (lift B)) (packed (spherical F)) (exterior M))
    {t r : ℝ} (ht : 0 < t) (hr : M < r) (m : ℤ) :
    let u := polarCoefficients m (azimuthPolar hA m (t,r))
    ∃ d : SphericalDomain m u,
      sphericalOperator m u d = -polarCoefficients m (azimuthPolar hB m (t,r)) := by
  obtain ⟨a,b,ha,hb,hF⟩ := hF
  obtain ⟨l,q,p,d,s,_,hqc,hpR,hdc,hsc,hq,hp,hd,hpp,hlEq⟩ := ha.angular_jet_continuous hs
  obtain ⟨L,Q,P,D,S,_,hQc,hPR,hDc,hSc,hQ,hP,hD,hPP,hLEq⟩ := hb.angular_jet_continuous hs
  let z (f g : Fn) (θ α : ℝ) := combine (f (t,r,θ,α)) (g (t,r,θ,α))
  let u := fun θ => chartMode m (z a b θ)
  let du := fun θ => chartMode m (z q Q θ)
  let ddu := fun θ => chartMode m (z d D θ)
  let pA := azimuthPolar hA m (t,r)
  let pB := azimuthPolar hB m (t,r)
  have hx (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) (α : ℝ) : (t,r,θ,α) ∈ exterior M :=
    ⟨ht,hr,hθ,mem_univ _⟩
  have hz {f g : Fn} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x : ℝ × ℝ => z f g x.1 x.2) :=
    (combine_continuous hf hg).comp
      ((continuous_const : Continuous (fun _ : ℝ × ℝ => t)).prodMk
        ((continuous_const : Continuous (fun _ : ℝ × ℝ => r)).prodMk continuous_id))
  have haZ := hz ha.cont hb.cont
  have hqZ := hz hqc hQc
  have hdZ := hz hdc hDc
  have hpZ := hz hpR.cont hPR.cont
  have hsZ := hz hsc hSc
  have hdu (θ) (hθ : θ ∈ Ioo 0 Real.pi) : HasDerivAt u (du θ) θ :=
    chartMode_spatial_deriv m haZ hqZ (isOpen_Ioo.mem_nhds hθ)
      (fun v hv α _ => combine_deriv (hq _ (hx v hv α)) (hQ _ (hx v hv α)))
  have hddu (θ) (hθ : θ ∈ Ioo 0 Real.pi) : HasDerivAt du (ddu θ) θ :=
    chartMode_spatial_deriv m hqZ hdZ (isOpen_Ioo.mem_nhds hθ)
      (fun v hv α _ => combine_deriv (hd _ (hx v hv α)) (hD _ (hx v hv α)))
  have hProjA (θ) (hθ : θ ∈ Ioo 0 Real.pi) : pA ⟨θ,Ioo_subset_Icc_self hθ⟩ = u θ :=
    polar_mode_interior_eq hA hθ m fun α =>
      (hAF (hx θ hθ α)).trans (hF _ (hx θ hθ α))
  have hProjB (θ) (hθ : θ ∈ Ioo 0 Real.pi) :
      pB ⟨θ,Ioo_subset_Icc_self hθ⟩ = chartMode m (z l L θ) := by
    apply polar_mode_interior_eq hB hθ m
    intro α
    let x : Event := (t,r,θ,α)
    have h := hx θ hθ α
    have h₁ := polar_pair hF hq hQ
    have h₂ := polar_pair h₁ hd hD
    have h₃ := axial_pair (axial_pair hF hp hP) hpp hPP
    change packed (lift B) x = combine (l x) (L x)
    rw [hBF h]
    change packed (Chart.D (Chart.D F)) x + ((Real.cos θ/Real.sin θ:ℝ):ℂ)*packed (Chart.D F) x +
      packed (Chart.P (Chart.P F)) x/(Real.sin θ:ℂ)^2 = _
    rw [h₁ x h,h₂ x h,h₃ x h,hlEq x h,hLEq x h]
    unfold combine
    push_cast
    ring
  have hLap (θ) (hθ : θ ∈ Ioo 0 Real.pi) :
      chartMode m (z l L θ) =
        ddu θ + ((Real.cos θ / Real.sin θ : ℝ):ℂ)*du θ -
          (m:ℂ)^2/(Real.sin θ:ℂ)^2*u θ := by
    have hθc := Ioo_subset_Icc_self hθ
    have hcont {f : ℝ → ℝ → ℂ} (hc : Continuous (fun x : ℝ × ℝ => f x.1 x.2)) :
        Continuous (f θ) := hc.comp (continuous_const.prodMk continuous_id)
    have hper {f g : Fn} (hf : Regular U V f) (hg : Regular U V g) :
        z f g θ (2*Real.pi) = z f g θ 0 := by
      exact congrArg₂ combine
        (by simpa only [zero_add] using hf.closed_circle hs ht.le hr.le hθc 0)
        (by simpa only [zero_add] using hg.closed_circle hs ht.le hr.le hθc 0)
    have hP₁ : chartMode m (z p P θ) = I*(m:ℂ)*u θ :=
      chartMode_azimuth_deriv m (fun α _ => combine_deriv (hp _ (hx θ hθ α)) (hP _ (hx θ hθ α)))
        (hcont hpZ) (hper ha hb)
    have hP₂ : chartMode m (z s S θ) = (I*(m:ℂ))^2*u θ := by
      rw [chartMode_azimuth_deriv m (f := z p P θ) (df := z s S θ)
        (fun α _ => combine_deriv (hpp _ (hx θ hθ α)) (hPP _ (hx θ hθ α)))
        (hcont hsZ) (hper hpR hPR),hP₁]
      ring
    let c : ℂ := (Real.cos θ / Real.sin θ : ℝ)
    let w : ℂ := ((Real.sin θ:ℂ)^2)⁻¹
    have hEq : z l L θ = fun α => z d D θ α+c*z q Q θ α+w*z s S θ α := by
      funext α
      have ha := hlEq (t,r,θ,α) (hx θ hθ α)
      have hb := hLEq (t,r,θ,α) (hx θ hθ α)
      simp only [z,ha,hb,combine,c,w]
      push_cast
      simp only [div_eq_mul_inv]
      ring
    have hdcθ := hcont hdZ
    have hqcθ := (hcont hqZ).const_mul c
    have hscθ := (hcont hsZ).const_mul w
    have hFirst : chartMode m (fun α => z d D θ α + c*z q Q θ α + w*z s S θ α) =
        chartMode m (fun α => z d D θ α+c*z q Q θ α) + chartMode m (fun α => w*z s S θ α) :=
      chartMode_add m (hdcθ.add hqcθ) hscθ
    rw [hEq,hFirst,chartMode_add m hdcθ hqcθ,
      chartMode_mul_const_left m c (z q Q θ),chartMode_mul_const_left m w (z s S θ),hP₂]
    change ddu θ+c*du θ+w*((I*(m:ℂ))^2*u θ) = _
    rw [mul_pow,I_sq]
    unfold w c
    simp only [div_eq_mul_inv]
    ring
  have hAF' : continuousPolarToLp pA =ᵐ[polarArea] u := by
    filter_upwards [continuousPolarToLp_ae pA,polarArea_ae_polarInterval] with θ hθ hInt
    rw [hθ]
    change pA (projIcc 0 Real.pi Real.pi_pos.le θ) = u θ
    rw [projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hInt)]
    exact hProjA θ hInt
  have hBF' : continuousPolarToLp (-pB) =ᵐ[polarArea] fun θ =>
      -ddu θ - ((Real.cos θ/Real.sin θ:ℝ):ℂ)*du θ + (m:ℂ)^2/(Real.sin θ:ℂ)^2*u θ := by
    filter_upwards [continuousPolarToLp_ae (-pB),polarArea_ae_polarInterval] with θ hθ hInt
    rw [hθ]
    change -pB (projIcc 0 Real.pi Real.pi_pos.le θ) = _
    rw [projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hInt),hProjB θ hInt,hLap θ hInt]
    ring
  have hGraph := polarFourier_domain_of_angularExpression m hAF' hBF'
    (chartMode_continuous_parameter m haZ).continuousOn
    (chartMode_continuous_parameter m hqZ).continuousOn hdu hddu
  obtain ⟨dom,hDom⟩ := hGraph
  refine ⟨dom,?_⟩
  change _ = -polarCoefficients m pB
  exact hDom.trans (map_neg (polarCoefficients m) pB)

end Chart.Energy.Frame
end
end ExtremalKerr
