import ExtremalKerr.ShortTimeModalTrace
import ExtremalKerr.KerrModeDifferentiation
import ExtremalKerr.AmbientData

/-! Azimuthal traces of the regular spatial derivatives of the scalar field. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Filter Complex MeasureTheory
attribute [local instance] positivePeriod

/-- A component of the complex field obtained from the two real energy profiles. -/
def modeComponent (m : ℤ) (c : Scalar → C(Event,ℝ)) (u v : Smooth Ambient) (x : ℝ × ℝ × ℝ) : ℂ :=
  chartMode m (fun a => combine (c u.profile (x.1,x.2.1,x.2.2,a))
    (c v.profile (x.1,x.2.1,x.2.2,a)))

@[fun_prop] theorem modeComponent_continuous (m : ℤ) (c : Scalar → C(Event,ℝ)) (u v : Smooth Ambient) :
    Continuous (modeComponent m c u v) := by
  apply chartMode_continuous_parameter
  unfold combine
  fun_prop

theorem modeComponent_value (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    modeComponent m Scalar.u u v (t,r,θ) = coeff (Smooth.field u v t r θ) m := by
  change chartMode m (periodicLift (Smooth.field u v t r θ)) = _
  exact chartMode_periodicLift m _

private theorem smooth_radial (u : Smooth Ambient) (x : Event) :
    HasDerivAt (fun r => u.pull.val (x.1,r,x.2.2)) ((u.act .R).pull.val x) x.2.1 :=
  (u.gradient (embed x)).comp_hasDerivAt x.2.1 (embed_radial x)

private theorem smooth_axial (u : Smooth Ambient) (x : Event) :
    HasDerivAt (fun a => u.pull.val (x.1,x.2.1,x.2.2.1,a)) ((u.act .Z).pull.val x) x.2.2.2 :=
  (u.gradient (embed x)).comp_hasDerivAt x.2.2.2 (embed_axial x)

private theorem smooth_polar_periodic (u : Smooth Ambient) (t r θ : ℝ) :
    Function.Periodic (fun a => u.profile.q (t,r,θ,a)) (2*Real.pi) := by
  intro a
  have h₁ := (u.pull.jet (t,r,θ,a+2*Real.pi)).d
  have h₂ := (u.pull.jet (t,r,θ,a)).d
  exact (h₁.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [Smooth.pull,embed])).unique h₂

private theorem smooth_polar_axial (u : Smooth Ambient) (x : Event) :
    HasDerivAt (fun a => u.profile.q (x.1,x.2.1,x.2.2.1,a)) ((u.act .Z).profile.q x) x.2.2.2 := by
  have hu : u.pull.atVec Smooth.eA = (u.act .Z).pull :=
    Subtype.ext (funext fun y => (u.tangents y).2.2.2)
  have h := ((u.pull.atVec Smooth.eD).jet x).a
  have he := (u.pull.exchange Smooth.eA Smooth.eD x).trans
    (congrArg (fun f : Smooth Event => (f.atVec Smooth.eD).val x) hu)
  exact h.congr_deriv he

theorem modeComponent_radial (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    HasDerivAt (fun x => modeComponent m Scalar.u u v (t,x,θ))
      (modeComponent m Scalar.u (u.act .R) (v.act .R) (t,r,θ)) r := by
  unfold modeComponent
  refine chartMode_spatial_deriv m
    (u := fun x a => combine (u.profile.u (t,x,θ,a)) (v.profile.u (t,x,θ,a)))
    (du := fun x a => combine ((u.act .R).profile.u (t,x,θ,a)) ((v.act .R).profile.u (t,x,θ,a)))
    ?_ ?_ (U := univ) univ_mem ?_
  · unfold combine
    fun_prop
  · unfold combine
    fun_prop
  · intro x _ a _
    exact combine_deriv (smooth_radial u (t,x,θ,a)) (smooth_radial v (t,x,θ,a))

theorem modeComponent_polar (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    HasDerivAt (fun y => modeComponent m Scalar.u u v (t,r,y))
      (modeComponent m Scalar.q u v (t,r,θ)) θ := by
  unfold modeComponent
  refine chartMode_spatial_deriv m
    (u := fun y a => combine (u.profile.u (t,r,y,a)) (v.profile.u (t,r,y,a)))
    (du := fun y a => combine (u.profile.q (t,r,y,a)) (v.profile.q (t,r,y,a)))
    ?_ ?_ (U := univ) univ_mem ?_
  · unfold combine
    fun_prop
  · unfold combine
    fun_prop
  · intro y _ a _
    exact combine_deriv (u.pull.jet (t,r,y,a)).d (v.pull.jet (t,r,y,a)).d

theorem modeComponent_axial (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    modeComponent m Scalar.u (u.act .Z) (v.act .Z) (t,r,θ) =
      I*(m:ℂ)*modeComponent m Scalar.u u v (t,r,θ) := by
  apply chartMode_azimuth_deriv
  · intro a _
    exact combine_deriv (smooth_axial u (t,r,θ,a)) (smooth_axial v (t,r,θ,a))
  · unfold combine
    fun_prop
  · simp [Smooth.profile,Smooth.pack,Smooth.cm,Smooth.pull,embed]

theorem modeComponent_polar_axial (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    modeComponent m Scalar.q (u.act .Z) (v.act .Z) (t,r,θ) =
      I*(m:ℂ)*modeComponent m Scalar.q u v (t,r,θ) := by
  apply chartMode_azimuth_deriv
  · intro a _
    exact combine_deriv (smooth_polar_axial u (t,r,θ,a)) (smooth_polar_axial v (t,r,θ,a))
  · unfold combine
    fun_prop
  · have hu : u.profile.q (t,r,θ,0+2*Real.pi) = u.profile.q (t,r,θ,0) :=
      smooth_polar_periodic u t r θ 0
    have hv : v.profile.q (t,r,θ,0+2*Real.pi) = v.profile.q (t,r,θ,0) :=
      smooth_polar_periodic v t r θ 0
    simpa only [zero_add] using congrArg₂ combine hu hv

theorem modeComponent_normalized_azimuth (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    (Real.sin θ : ℂ)*modeComponent m Scalar.b u v (t,r,θ) = I*(m:ℂ)*modeComponent m Scalar.u u v (t,r,θ) := by
  rw [← modeComponent_axial]
  unfold modeComponent
  have hm (c : ℂ) (f : ℝ → ℂ) : chartMode m (fun a => c*f a) = c*chartMode m f :=
    fourierCoeffOn.const_mul f c m Real.two_pi_pos
  rw [← hm]
  congr 1
  funext a
  have hu : (u.act .Z).pull.val (t,r,θ,a) = Real.sin θ*u.profile.b (t,r,θ,a) :=
    ((u.tangents (t,r,θ,a)).2.2.2).symm.trans (u.unscale (t,r,θ,a))
  have hv : (v.act .Z).pull.val (t,r,θ,a) = Real.sin θ*v.profile.b (t,r,θ,a) :=
    ((v.tangents (t,r,θ,a)).2.2.2).symm.trans (v.unscale (t,r,θ,a))
  change _ = combine ((u.act .Z).pull.val (t,r,θ,a)) ((v.act .Z).pull.val (t,r,θ,a))
  rw [hu,hv]
  simp only [combine,Complex.ofReal_mul]
  ring

private theorem modeComponent_axis_zero (m : ℤ) (hm : m ≠ 0) (u v : Smooth Ambient) (t r : ℝ) :
    modeComponent m Scalar.u u v (t,r,0) = 0 := by
  have hn := modeComponent_normalized_azimuth m u v t r 0
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  rw [Real.sin_zero,Complex.ofReal_zero,zero_mul] at hn
  exact (mul_eq_zero.mp hn.symm).resolve_left (mul_ne_zero I_ne_zero hmc)

/-- A nonzero mode on a finite-time slice, up to the polar and horizon traces.
Its right-hand side uses only the regular polar and azimuthal derivatives
of the radially and axially commuted fields. -/
theorem nonzero_mode_spatial_bound (m : ℤ) (hm : m ≠ 0) (u v : Smooth Ambient) {M L t r θ : ℝ}
    (hr : r ∈ Icc M L) (hθ : θ ∈ Icc 0 Real.pi)
    (hL : ∀ y ∈ Icc 0 Real.pi, Smooth.field u v t L y = 0) :
    (m:ℝ)^2*‖coeff (Smooth.field u v t r θ) m‖^2 ≤
      ∫ x in M..L, ∫ y in (0:ℝ)..Real.pi, Real.sin y*
        (‖modeComponent m Scalar.b (u.act .R) (v.act .R) (t,x,y)‖^2+
          ‖modeComponent m Scalar.q (u.act .Z) (v.act .Z) (t,x,y)‖^2+
          ‖modeComponent m Scalar.b (u.act .Z) (v.act .Z) (t,x,y)‖^2+
          ‖modeComponent m Scalar.q (u.act .R) (v.act .R) (t,x,y)‖^2) := by
  rw [← sq_abs (m:ℝ),← modeComponent_value]
  apply ShortTimeTrace.nonzero_mode_sq_le hr hθ
    (u := fun p => modeComponent m Scalar.u u v (t,p.1,p.2))
    (v := fun p => modeComponent m Scalar.u (u.act .R) (v.act .R) (t,p.1,p.2))
    (q := fun p => modeComponent m Scalar.q u v (t,p.1,p.2))
    (s := fun p => modeComponent m Scalar.q (u.act .R) (v.act .R) (t,p.1,p.2))
    (bR := fun p => modeComponent m Scalar.b (u.act .R) (v.act .R) (t,p.1,p.2))
    (qZ := fun p => modeComponent m Scalar.q (u.act .Z) (v.act .Z) (t,p.1,p.2))
    (bZ := fun p => modeComponent m Scalar.b (u.act .Z) (v.act .Z) (t,p.1,p.2))
  all_goals try fun_prop
  · intro x _ y _
    exact modeComponent_radial m u v t x y
  · intro x _ y _
    exact ⟨modeComponent_polar m u v t x y,modeComponent_polar m (u.act .R) (v.act .R) t x y⟩
  · intro y hy
    rw [modeComponent_value,hL y hy]
    simp [coeff,fourierCoeff]
  · intro x _
    exact modeComponent_axis_zero m hm u v t x
  · intro x _ y hy
    have hNorm (z : ℂ) : ‖I*(m:ℂ)*z‖ = |(m:ℝ)| *‖z‖ := by
      rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_intCast]
    have hb (a b : Smooth Ambient) : Real.sin y*‖modeComponent m Scalar.b a b (t,x,y)‖ =
        |(m:ℝ)| *‖modeComponent m Scalar.u a b (t,x,y)‖ := by
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2),hNorm] using
          congrArg norm (modeComponent_normalized_azimuth m a b t x y)
    have hq := congrArg norm (modeComponent_polar_axial m u v t x y)
    have hz := congrArg norm (modeComponent_axial m u v t x y)
    rw [hNorm] at hq hz
    exact ⟨(hb (u.act .R) (v.act .R)).symm,hq.symm,by
      rw [hb (u.act .Z) (v.act .Z),hz,pow_two,mul_assoc]⟩

private theorem modeComponent_polar_second (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    HasDerivAt (fun y => modeComponent m Scalar.q u v (t,r,y))
      (modeComponent m Scalar.dd u v (t,r,θ)) θ := by
  unfold modeComponent
  refine chartMode_spatial_deriv m
    (u := fun y a => combine (u.profile.q (t,r,y,a)) (v.profile.q (t,r,y,a)))
    (du := fun y a => combine (u.profile.dd (t,r,y,a)) (v.profile.dd (t,r,y,a)))
    ?_ ?_ (U := univ) univ_mem ?_
  · unfold combine
    fun_prop
  · unfold combine
    fun_prop
  · intro y _ a _
    exact combine_deriv ((u.pull.atVec Smooth.eD).jet (t,r,y,a)).d ((v.pull.atVec Smooth.eD).jet (t,r,y,a)).d

private theorem modeComponent_add (m : ℤ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    chartMode m (fun a => f a+g a) = chartMode m f+chartMode m g := by
  let T : ℝ := 2*Real.pi-0
  let W := fun a : ℝ => fourier (-m) (a : AddCircle T)
  have hw : Continuous W := (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  have h (j : ℝ → ℂ) (hj : Continuous j) :
      IntervalIntegrable (fun a => W a • j a) MeasureTheory.volume 0 (2*Real.pi) :=
    (hw.smul hj).intervalIntegrable _ _
  simp only [chartMode, fourierCoeffOn_eq_integral, smul_add]
  simpa only [T,W,smul_add] using
    congrArg (fun z : ℂ => (1/T:ℝ) • z) (intervalIntegral.integral_add (h _ hf) (h _ hg))

private theorem modeComponent_scale (m : ℤ) (c : ℂ) (f : ℝ → ℂ) :
    chartMode m (fun a => c*f a) = c*chartMode m f :=
  fourierCoeffOn.const_mul f c m Real.two_pi_pos

private theorem modeComponent_second_axial_zero (u v : Smooth Ambient) (t r θ : ℝ) :
    modeComponent 0 Scalar.pp u v (t,r,θ) = 0 := by
  have eq (a : Smooth Ambient) : a.pull.atVec Smooth.eA = (a.act .Z).pull :=
    Subtype.ext (funext fun y => (a.tangents y).2.2.2)
  have he (w : Smooth Ambient) (x : Event) : w.profile.pp x = ((w.act .Z).act .Z).pull.val x := by
    change ((w.pull.atVec Smooth.eA).atVec Smooth.eA).val x = _
    rw [eq w,eq (w.act .Z)]
  calc
    _ = modeComponent 0 Scalar.u ((u.act .Z).act .Z) ((v.act .Z).act .Z) (t,r,θ) := by
      unfold modeComponent
      congr 1
      funext a
      rw [he,he]
      rfl
    _ = 0 := by rw [modeComponent_axial]; simp

def sphericalMode (m : ℤ) (u v : Smooth Ambient) (x : ℝ × ℝ × ℝ) : ℂ :=
  modeComponent m Scalar.u ((u.act .X).act .X) ((v.act .X).act .X) x+
    modeComponent m Scalar.u ((u.act .Y).act .Y) ((v.act .Y).act .Y) x+
    modeComponent m Scalar.u ((u.act .Z).act .Z) ((v.act .Z).act .Z) x

@[fun_prop] theorem sphericalMode_continuous (m : ℤ) (u v : Smooth Ambient) :
    Continuous (sphericalMode m u v) := by unfold sphericalMode; fun_prop

private theorem sphericalMode_zero_eq (M : ℝ) (u v : Smooth Ambient) {t r θ : ℝ}
    (ht : 0 < t) (hr : M < r) (hθ : θ ∈ Ioo 0 Real.pi) :
    sphericalMode 0 u v (t,r,θ) = modeComponent 0 Scalar.dd u v (t,r,θ)+
      (Real.cos θ/Real.sin θ : ℝ)*modeComponent 0 Scalar.q u v (t,r,θ) := by
  let F (c : Scalar → C(Event,ℝ)) := fun a => combine (c u.profile (t,r,θ,a)) (c v.profile (t,r,θ,a))
  let A (i : Dir) := fun a => combine (((u.act i).act i).pull.val (t,r,θ,a)) (((v.act i).act i).pull.val (t,r,θ,a))
  have hAc (i : Dir) : Continuous (A i) := by
    let J : Scalar → C(Event,ℝ) := Scalar.u
    change Continuous (fun a => combine (J ((u.act i).act i).profile (t,r,θ,a))
      (J ((v.act i).act i).profile (t,r,θ,a)))
    unfold combine
    fun_prop
  have hFc (c : Scalar → C(Event,ℝ)) : Continuous (F c) := by unfold F combine; fun_prop
  let c : ℂ := ↑(Real.cos θ/Real.sin θ)
  let d : ℂ := ↑((Real.sin θ)^2)⁻¹
  have hEq (a : ℝ) : A .X a+A .Y a+A .Z a = F Scalar.dd a+c*F Scalar.q a+d*F Scalar.pp a := by
    have hx : (t,r,θ,a) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
    have hU := (u.tower M).laplacian [] hx
    have hV := (v.tower M).laplacian [] hx
    change ((u.act .X).act .X).pull.val (t,r,θ,a)+((u.act .Y).act .Y).pull.val (t,r,θ,a)+
      ((u.act .Z).act .Z).pull.val (t,r,θ,a) =
        u.profile.dd (t,r,θ,a)+Real.cos θ/Real.sin θ*u.profile.q (t,r,θ,a)+
          u.profile.pp (t,r,θ,a)/(Real.sin θ)^2 at hU
    change ((v.act .X).act .X).pull.val (t,r,θ,a)+((v.act .Y).act .Y).pull.val (t,r,θ,a)+
      ((v.act .Z).act .Z).pull.val (t,r,θ,a) =
        v.profile.dd (t,r,θ,a)+Real.cos θ/Real.sin θ*v.profile.q (t,r,θ,a)+
          v.profile.pp (t,r,θ,a)/(Real.sin θ)^2 at hV
    unfold A F c d combine
    -- Collect the real and imaginary parts before applying the scalar identities.
    calc
      _ = (↑(((u.act .X).act .X).pull.val (t,r,θ,a)+((u.act .Y).act .Y).pull.val (t,r,θ,a)+
            ((u.act .Z).act .Z).pull.val (t,r,θ,a)) : ℂ)+I*
          (↑(((v.act .X).act .X).pull.val (t,r,θ,a)+((v.act .Y).act .Y).pull.val (t,r,θ,a)+
            ((v.act .Z).act .Z).pull.val (t,r,θ,a)) : ℂ) := by push_cast; ring
      _ = _ := by rw [hU,hV]; push_cast; ring
  have he := congrArg (chartMode 0) (funext hEq)
  have ha1 := modeComponent_add 0 (f := fun a => A .X a+A .Y a) ((hAc .X).add (hAc .Y)) (hAc .Z)
  have ha2 := modeComponent_add 0 (hAc .X) (hAc .Y)
  have hf1 := modeComponent_add 0 (f := fun a => F Scalar.dd a+c*F Scalar.q a)
    (g := fun a => d*F Scalar.pp a) ((hFc Scalar.dd).add ((hFc Scalar.q).const_mul c))
    ((hFc Scalar.pp).const_mul d)
  have hf2 := modeComponent_add 0 (g := fun a => c*F Scalar.q a) (hFc Scalar.dd) ((hFc Scalar.q).const_mul c)
  rw [ha1,ha2,hf1,hf2,modeComponent_scale,modeComponent_scale] at he
  change sphericalMode 0 u v (t,r,θ) = modeComponent 0 Scalar.dd u v (t,r,θ)+
    c*modeComponent 0 Scalar.q u v (t,r,θ)+d*modeComponent 0 Scalar.pp u v (t,r,θ) at he
  rwa [modeComponent_second_axial_zero,mul_zero,add_zero] at he

private theorem sphericalMode_zero_derivative (M : ℝ) (u v : Smooth Ambient) {t r θ : ℝ}
    (ht : 0 < t) (hr : M < r) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun y => (Real.sin y : ℂ)*modeComponent 0 Scalar.q u v (t,r,y))
      ((Real.sin θ : ℂ)*sphericalMode 0 u v (t,r,θ)) θ := by
  have h := (Real.hasDerivAt_sin θ).ofReal_comp.mul (modeComponent_polar_second 0 u v t r θ)
  rw [sphericalMode_zero_eq M u v ht hr hθ]
  refine h.congr_deriv ?_
  have hn : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  push_cast
  have hn' : Complex.sin (θ:ℂ) ≠ 0 := by simpa only [Complex.ofReal_sin] using hn
  field_simp [hn']
  ring

/-- The zero azimuthal mode on a finite-time slice. The angular Laplacian
of the radial derivative is a sum of third-order spatial derivatives. -/
theorem zero_mode_spatial_bound (u v : Smooth Ambient) {M L t r θ : ℝ} (ht : 0 < t)
    (hr : r ∈ Icc M L) (hθ : θ ∈ Icc 0 Real.pi) (hL : ∀ y ∈ Icc 0 Real.pi, Smooth.field u v t L y = 0) :
    ‖coeff (Smooth.field u v t r θ) 0‖^2 ≤ (L-M)*(∫ x in M..L, ∫ y in (0:ℝ)..Real.pi,
      Real.sin y*(‖modeComponent 0 Scalar.u (u.act .R) (v.act .R) (t,x,y)‖^2+
        2*Real.pi^2*‖sphericalMode 0 (u.act .R) (v.act .R) (t,x,y)‖^2)) := by
  rw [← modeComponent_value]
  apply ShortTimeTrace.zero_mode_sq_le hr hθ
    (u := fun p => modeComponent 0 Scalar.u u v (t,p.1,p.2))
    (v := fun p => modeComponent 0 Scalar.u (u.act .R) (v.act .R) (t,p.1,p.2))
    (q := fun p => modeComponent 0 Scalar.q (u.act .R) (v.act .R) (t,p.1,p.2))
    (g := fun p => sphericalMode 0 (u.act .R) (v.act .R) (t,p.1,p.2))
  all_goals try fun_prop
  · intro x _ y _
    exact modeComponent_radial 0 u v t x y
  · intro x _ y _
    exact modeComponent_polar 0 (u.act .R) (v.act .R) t x y
  · intro x hx y hy
    exact sphericalMode_zero_derivative M (u.act .R) (v.act .R) ht hx.1 hy
  · intro y hy
    rw [modeComponent_value,hL y hy]
    simp [coeff,fourierCoeff]

private theorem smooth_polar_time (u : Smooth Ambient) (x : Event) :
    HasDerivAt (fun t => u.profile.q (t,x.2)) ((u.act .T).profile.q x) x.1 := by
  have hu : u.pull.atVec Smooth.eT = (u.act .T).pull :=
    Subtype.ext (funext fun y => (u.tangents y).1)
  have he := (u.pull.exchange Smooth.eT Smooth.eD x).trans
    (congrArg (fun f : Smooth Event => (f.atVec Smooth.eD).val x) hu)
  exact ((u.pull.atVec Smooth.eD).jet x).t.congr_deriv he

private theorem smooth_azimuth_time (u : Smooth Ambient) (x : Event)
    (hθ : x.2.2.1 ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun t => u.profile.b (t,x.2)) ((u.act .T).profile.b x) x.1 := by
  have hu : u.pull.atVec Smooth.eT = (u.act .T).pull :=
    Subtype.ext (funext fun y => (u.tangents y).1)
  have he := (u.pull.exchange Smooth.eT Smooth.eA x).trans
    (congrArg (fun f : Smooth Event => (f.atVec Smooth.eA).val x) hu)
  have hn := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hw (f : Smooth Ambient) (t : ℝ) :
      (Real.sin x.2.2.1)⁻¹*(f.pull.atVec Smooth.eA).val (t,x.2) = f.profile.b (t,x.2) := by
    rw [f.unscale (t,x.2)]
    change (Real.sin x.2.2.1)⁻¹*(Real.sin x.2.2.1*f.angular.val (t,x.2)) = f.angular.val (t,x.2)
    rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  have h := (((u.pull.atVec Smooth.eA).jet x).t.congr_deriv he).const_mul (Real.sin x.2.2.1)⁻¹
  have hv : (Real.sin x.2.2.1)⁻¹*((u.act .T).pull.atVec Smooth.eA).val x = ((u.act .T).profile.b x) :=
    hw (u.act .T) x.1
  exact (h.congr_deriv hv).congr_of_eventuallyEq (Eventually.of_forall (fun t => (hw u t).symm))

theorem modeComponent_polar_time (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    HasDerivAt (fun y => modeComponent m Scalar.q u v (y,r,θ))
      (modeComponent m Scalar.q (u.act .T) (v.act .T) (t,r,θ)) t := by
  unfold modeComponent
  refine chartMode_spatial_deriv m
    (u := fun y a => combine (u.profile.q (y,r,θ,a)) (v.profile.q (y,r,θ,a)))
    (du := fun y a => combine ((u.act .T).profile.q (y,r,θ,a)) ((v.act .T).profile.q (y,r,θ,a)))
    ?_ ?_ (U := univ) univ_mem ?_
  · unfold combine
    fun_prop
  · unfold combine
    fun_prop
  · intro y _ a _
    exact combine_deriv (smooth_polar_time u (y,r,θ,a)) (smooth_polar_time v (y,r,θ,a))

theorem modeComponent_azimuth_time (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ)
    (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun y => modeComponent m Scalar.b u v (y,r,θ))
      (modeComponent m Scalar.b (u.act .T) (v.act .T) (t,r,θ)) t := by
  unfold modeComponent
  refine chartMode_spatial_deriv m
    (u := fun y a => combine (u.profile.b (y,r,θ,a)) (v.profile.b (y,r,θ,a)))
    (du := fun y a => combine ((u.act .T).profile.b (y,r,θ,a)) ((v.act .T).profile.b (y,r,θ,a)))
    ?_ ?_ (U := univ) univ_mem ?_
  · unfold combine
    fun_prop
  · unfold combine
    fun_prop
  · intro y _ a _
    exact combine_deriv (smooth_azimuth_time u (y,r,θ,a) hθ)
      (smooth_azimuth_time v (y,r,θ,a) hθ)

/-- Parseval on the azimuthal circle for each regular frame component. -/
theorem modeComponent_finite_parseval (c : Scalar → C(Event,ℝ)) (u v : Smooth Ambient)
    (t r θ : ℝ) (s : Finset ℤ) :
    ∑ m ∈ s, ‖modeComponent m c u v (t,r,θ)‖^2 ≤
      (2*Real.pi)⁻¹*∫ a in (0:ℝ)..2*Real.pi,
        ‖combine (c u.profile (t,r,θ,a)) (c v.profile (t,r,θ,a))‖^2 := by
  let f := fun a => combine (c u.profile (t,r,θ,a)) (c v.profile (t,r,θ,a))
  have hf : Continuous f := by unfold f combine; fun_prop
  have hLp : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Ioc 0 (2*Real.pi))) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      ((hf.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hs := hasSum_sq_fourierCoeffOn Real.two_pi_pos hLp
  exact (hs.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq
    (by simpa only [sub_zero,smul_eq_mul,modeComponent,chartMode,f] using hs.tsum_eq)

/-- Squared angular derivatives in one azimuthal mode. -/
def angularModeEnergy (m : ℤ) (u v : Smooth Ambient) (x : ℝ × ℝ × ℝ) : ℝ :=
  ‖modeComponent m Scalar.q u v x‖^2+‖modeComponent m Scalar.b u v x‖^2

@[fun_prop] theorem angularModeEnergy_continuous (m : ℤ) (u v : Smooth Ambient) :
    Continuous (angularModeEnergy m u v) := by unfold angularModeEnergy; fun_prop

/-- Angular mode energy on the switch interval, including one time derivative. -/
def angularModeTimeEnergy (m : ℤ) (u v : Smooth Ambient) (p : ℝ × ℝ) : ℝ :=
  ∫ t in (0:ℝ)..2, angularModeEnergy m u v (t,p)+angularModeEnergy m (u.act .T) (v.act .T) (t,p)

@[fun_prop] theorem angularModeTimeEnergy_continuous (m : ℤ) (u v : Smooth Ambient) :
    Continuous (angularModeTimeEnergy m u v) := by
  unfold angularModeTimeEnergy
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

private theorem angularModeEnergy_le_time (m : ℤ) (u v : Smooth Ambient) {t r θ : ℝ}
    (ht : t ∈ Icc 0 2) (hθ : θ ∈ Ioo 0 Real.pi) :
    angularModeEnergy m u v (t,r,θ) ≤ 2*angularModeTimeEnergy m u v (r,θ) := by
  have cq : Continuous (fun s => modeComponent m Scalar.q u v (s,r,θ)) := by fun_prop
  have cb : Continuous (fun s => modeComponent m Scalar.b u v (s,r,θ)) := by fun_prop
  have dq : Continuous (fun s => modeComponent m Scalar.q (u.act .T) (v.act .T) (s,r,θ)) := by fun_prop
  have db : Continuous (fun s => modeComponent m Scalar.b (u.act .T) (v.act .T) (s,r,θ)) := by fun_prop
  have hq := ShortTimeTrace.time_norm_sq_le cq dq (fun s _ => modeComponent_polar_time m u v s r θ) ht
  have hb := ShortTimeTrace.time_norm_sq_le cb db (fun s _ => modeComponent_azimuth_time m u v s r θ hθ) ht
  have he : angularModeTimeEnergy m u v (r,θ) =
      (∫ s in (0:ℝ)..2, ‖modeComponent m Scalar.q u v (s,r,θ)‖^2+
        ‖modeComponent m Scalar.q (u.act .T) (v.act .T) (s,r,θ)‖^2)+
      (∫ s in (0:ℝ)..2, ‖modeComponent m Scalar.b u v (s,r,θ)‖^2+
        ‖modeComponent m Scalar.b (u.act .T) (v.act .T) (s,r,θ)‖^2) := by
    have hIntQ : IntervalIntegrable (fun s => ‖modeComponent m Scalar.q u v (s,r,θ)‖^2+
        ‖modeComponent m Scalar.q (u.act .T) (v.act .T) (s,r,θ)‖^2) volume 0 2 :=
      ((cq.norm.pow 2).add (dq.norm.pow 2)).intervalIntegrable _ _
    have hIntB : IntervalIntegrable (fun s => ‖modeComponent m Scalar.b u v (s,r,θ)‖^2+
        ‖modeComponent m Scalar.b (u.act .T) (v.act .T) (s,r,θ)‖^2) volume 0 2 :=
      ((cb.norm.pow 2).add (db.norm.pow 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hIntQ hIntB]
    unfold angularModeTimeEnergy
    apply intervalIntegral.integral_congr
    intro s _
    simp only [angularModeEnergy]
    ring
  unfold angularModeEnergy
  rw [he]
  linarith only [hq,hb]

/-- Uniform short-time bound for a nonzero azimuthal mode in terms of
an integrable spacetime energy for the radially and axially commuted fields. -/
theorem nonzero_mode_spacetime_bound (m : ℤ) (hm : m ≠ 0) (u v : Smooth Ambient) {M L t r θ : ℝ}
    (ht : t ∈ Icc 0 2) (hr : r ∈ Icc M L) (hθ : θ ∈ Icc 0 Real.pi)
    (hL : ∀ y ∈ Icc 0 Real.pi, Smooth.field u v t L y = 0) :
    (m:ℝ)^2*‖coeff (Smooth.field u v t r θ) m‖^2 ≤
      2*∫ x in M..L, ∫ y in (0:ℝ)..Real.pi, Real.sin y*
        (angularModeTimeEnergy m (u.act .R) (v.act .R) (x,y)+
          angularModeTimeEnergy m (u.act .Z) (v.act .Z) (x,y)) := by
  have hspace := nonzero_mode_spatial_bound m hm u v hr hθ hL
  let E := fun p : ℝ × ℝ => Real.sin p.2*(angularModeEnergy m (u.act .R) (v.act .R) (t,p)+
    angularModeEnergy m (u.act .Z) (v.act .Z) (t,p))
  let D := fun p : ℝ × ℝ => Real.sin p.2*(angularModeTimeEnergy m (u.act .R) (v.act .R) p+
    angularModeTimeEnergy m (u.act .Z) (v.act .Z) p)
  have hE : Continuous E := by unfold E; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have hS : (∫ x in M..L, ∫ y in (0:ℝ)..Real.pi, Real.sin y*
      (‖modeComponent m Scalar.b (u.act .R) (v.act .R) (t,x,y)‖^2+
        ‖modeComponent m Scalar.q (u.act .Z) (v.act .Z) (t,x,y)‖^2+
        ‖modeComponent m Scalar.b (u.act .Z) (v.act .Z) (t,x,y)‖^2+
        ‖modeComponent m Scalar.q (u.act .R) (v.act .R) (t,x,y)‖^2)) =
      ∫ x in M..L, ∫ y in (0:ℝ)..Real.pi, E (x,y) := by
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro y _
    simp only [E,angularModeEnergy]
    ring
  rw [hS] at hspace
  refine hspace.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  have hE' : Continuous (fun x => ∫ y in (0:ℝ)..Real.pi, E (x,y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hE 0 Real.pi
  have hD' : Continuous (fun x => ∫ y in (0:ℝ)..Real.pi, D (x,y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD 0 Real.pi
  apply intervalIntegral.integral_mono_on (hr.1.trans hr.2) (hE'.intervalIntegrable _ _)
    ((hD'.const_mul 2).intervalIntegrable _ _)
  intro x _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
    ((hE.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (((hD.comp (continuous_const.prodMk continuous_id)).const_mul 2).intervalIntegrable _ _)
  intro y hy
  have hr := angularModeEnergy_le_time m (u.act .R) (v.act .R) (r := x) ht hy
  have hz := angularModeEnergy_le_time m (u.act .Z) (v.act .Z) (r := x) ht hy
  have h := mul_le_mul_of_nonneg_left (add_le_add hr hz) (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).le
  change E (x,y) ≤ 2*D (x,y)
  simp only [E,D]
  linarith only [h]

end
end ExtremalKerr.Chart.Energy.Frame
