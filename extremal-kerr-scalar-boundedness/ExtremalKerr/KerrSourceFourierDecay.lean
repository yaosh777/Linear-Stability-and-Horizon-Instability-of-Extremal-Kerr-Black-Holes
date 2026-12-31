import ExtremalKerr.ComplexSphere
import ExtremalKerr.SourceTrace
import ExtremalKerr.KerrLaplacePolar
import ExtremalKerr.KerrModeDifferentiation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Quantitative Fourier decay of regular source expressions on a compact time cylinder. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Set MeasureTheory Chart Chart.Energy.Frame
open scoped Topology
attribute [local instance] positivePeriod

def sourceCylinderOutside (M R : ℝ) : Set Energy.Event :=
  exterior M ∩ {x | x.1 ∉ Icc (1:ℝ) 2 ∨ R < x.2.1}

def SourceCylinderSupport (M R : ℝ) (F : Function4) : Prop :=
  EqOn (packed F) (fun _ => 0) (sourceCylinderOutside M R)

private theorem isOpen_sourceCylinderOutside (M R : ℝ) : IsOpen (sourceCylinderOutside M R) :=
  (open_exterior M).inter ((isClosed_Icc.preimage continuous_fst).isOpen_compl.union
    (isOpen_lt continuous_const continuous_snd.fst))

namespace SourceCylinderSupport

variable {M R : ℝ} {F G : Function4}

theorem add (hf : SourceCylinderSupport M R F) (hg : SourceCylinderSupport M R G) :
    SourceCylinderSupport M R (fun t r θ a => F t r θ a+G t r θ a) := by
  intro x hx
  change packed F x+packed G x = 0
  rw [hf hx,hg hx,add_zero]

theorem mul_left (hf : SourceCylinderSupport M R F) (G : Function4) :
    SourceCylinderSupport M R (fun t r θ a => G t r θ a*F t r θ a) := by
  intro x hx
  change packed G x*packed F x = 0
  rw [hf hx,mul_zero]

theorem time (h : SourceCylinderSupport M R F) : SourceCylinderSupport M R (Chart.T F) := by
  intro x hx
  let e := fun s : ℝ => (s,x.2)
  have he : Continuous e := continuous_id.prodMk continuous_const
  have hn := (isOpen_sourceCylinderOutside M R).mem_nhds hx
  have hf := (h.eventuallyEq_of_mem hn).comp_tendsto (he.tendsto x.1)
  change deriv (packed F ∘ e) x.1 = 0
  rw [hf.deriv_eq]
  simp [Function.comp_def]

theorem radial (h : SourceCylinderSupport M R F) : SourceCylinderSupport M R (Chart.R F) := by
  intro x hx
  let e := fun s : ℝ => (x.1,s,x.2.2)
  have he : Continuous e := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hn := (isOpen_sourceCylinderOutside M R).mem_nhds hx
  have hf := (h.eventuallyEq_of_mem hn).comp_tendsto (he.tendsto x.2.1)
  change deriv (packed F ∘ e) x.2.1 = 0
  rw [hf.deriv_eq]
  simp [Function.comp_def]

theorem axial (h : SourceCylinderSupport M R F) : SourceCylinderSupport M R (Chart.P F) := by
  intro x hx
  let e := fun s : ℝ => (x.1,x.2.1,x.2.2.1,s)
  have he : Continuous e := continuous_const.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hn := (isOpen_sourceCylinderOutside M R).mem_nhds hx
  have hf := (h.eventuallyEq_of_mem hn).comp_tendsto (he.tendsto x.2.2.2)
  change deriv (packed F ∘ e) x.2.2.2 = 0
  rw [hf.deriv_eq]
  simp [Function.comp_def]

private theorem polar (h : SourceCylinderSupport M R F) : SourceCylinderSupport M R (Chart.D F) := by
  intro x hx
  let e := fun s : ℝ => (x.1,x.2.1,s,x.2.2.2)
  have he : Continuous e := continuous_const.prodMk
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hn := (isOpen_sourceCylinderOutside M R).mem_nhds hx
  have hf := (h.eventuallyEq_of_mem hn).comp_tendsto (he.tendsto x.2.2.1)
  change deriv (packed F ∘ e) x.2.2.1 = 0
  rw [hf.deriv_eq]
  simp [Function.comp_def]

theorem spherical (h : SourceCylinderSupport M R F) :
    SourceCylinderSupport M R (Chart.spherical F) := by
  intro x hx
  change packed (Chart.D (Chart.D F)) x +
    (↑(Real.cos x.2.2.1/Real.sin x.2.2.1):ℂ)*packed (Chart.D F) x +
    packed (Chart.P (Chart.P F)) x/(Real.sin x.2.2.1:ℂ)^2 = 0
  rw [h.polar.polar hx,h.polar hx,h.axial.axial hx,mul_zero,zero_add,zero_div,zero_add]

end SourceCylinderSupport

/-- The polar-valued Fourier moment of the source on the switching window. -/
def sourcePolarMoment {A : Field} (hA : Joint A) (m : ℤ) (ω : ℂ) (r : ℝ) : C(PolarInterval,ℂ) :=
  ∫ t in Icc (0:ℝ) 2, Complex.exp (I*ω*(t:ℂ)) • azimuthPolar hA m (t,r)

private theorem sourcePolarIntegrand_continuous {A : Field} (hA : Joint A) (m : ℤ) (ω : ℂ) (r : ℝ) :
    Continuous (fun t : ℝ => Complex.exp (I*ω*(t:ℂ)) • azimuthPolar hA m (t,r)) :=
  (by fun_prop : Continuous (fun t : ℝ => Complex.exp (I*ω*(t:ℂ)))).smul
    ((azimuthPolar hA m).continuous.comp (continuous_id.prodMk continuous_const))

private theorem packed_lift_continuous {A : Field} (hA : Joint A) : Continuous (packed (lift A)) := by
  unfold packed Chart.lift
  have hc : Continuous (fun x : Energy.Event => A x.1 x.2.1 x.2.2.1) :=
    hA.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst))
  exact hc.eval ((AddCircle.continuous_mk' (2*Real.pi)).comp continuous_snd.snd.snd)

private theorem pair_axial {M : ℝ} {U V : Fields} {F : Function4}
    (hF : Pair M U V F) (hs : SmoothPair M U V) : Pair M U V (Chart.P F) := by
  obtain ⟨a,b,ha,hb,he⟩ := hF
  obtain ⟨g,hg,da⟩ := ha.gradient hs
  obtain ⟨k,hk,db⟩ := hb.gradient hs
  exact ⟨g .Z,k .Z,hg .Z,hk .Z,axial_pair he da.axial db.axial⟩

private theorem pair_lift_time_deriv {M : ℝ} {U V : Fields} {F : Function4} {A : Field}
    (hF : Pair M U V F) (hs : SmoothPair M U V)
    (hA : EqOn (packed (lift A)) (packed F) (exterior M))
    {t r θ a : ℝ} (hx : (t,r,θ,a) ∈ exterior M) :
    HasDerivAt (fun s => lift A s r θ a) (Chart.T F t r θ a) t := by
  obtain ⟨u,v,hu,hv,he⟩ := hF
  obtain ⟨_,_,hu'⟩ := hu.diff hs .T
  obtain ⟨_,_,hv'⟩ := hv.diff hs .T
  have hd := combine_deriv (hu'.time _ hx) (hv'.time _ hx)
  have hF' : HasDerivAt (fun s => F s r θ a) _ t := hd.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds (show 0 < t from hx.1)] with s hts
    exact he (s,r,θ,a) ⟨hts,hx.2⟩)
  rw [Chart.T,hF'.deriv]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show 0 < t from hx.1)] with s hts
  have hy : (s,r,θ,a) ∈ exterior M := ⟨hts,hx.2⟩
  exact (hA hy).trans (he _ hy)

private theorem pair_lift_azimuth_deriv {M : ℝ} {U V : Fields} {F : Function4} {A : Field}
    (hF : Pair M U V F) (hs : SmoothPair M U V)
    (hA : EqOn (packed (lift A)) (packed F) (exterior M))
    {t r θ a : ℝ} (hx : (t,r,θ,a) ∈ exterior M) :
    HasDerivAt (fun s => lift A t r θ s) (Chart.P F t r θ a) a := by
  obtain ⟨u,v,hu,hv,he⟩ := hF
  obtain ⟨g,_,hu'⟩ := hu.gradient hs
  obtain ⟨k,_,hv'⟩ := hv.gradient hs
  have hd := combine_deriv (hu'.axial _ hx) (hv'.axial _ hx)
  have hF' : HasDerivAt (fun s => F t r θ s) _ a := hd.congr_of_eventuallyEq
    (Eventually.of_forall fun s => he (t,r,θ,s) ⟨hx.1,hx.2.1,hx.2.2.1,mem_univ _⟩)
  rw [Chart.P,hF'.deriv]
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun s =>
    have hx' : (t,r,θ,s) ∈ exterior M := ⟨hx.1,hx.2.1,hx.2.2.1,mem_univ _⟩
    (hA hx').trans (he _ hx')

private theorem azimuthPolar_time_deriv {M : ℝ} {U V : Fields} {F : Function4} {A B : Field}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hA : Joint A) (hB : Joint B)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    {c : ℂ} (heB : EqOn (packed (lift B)) (packed (fun t r θ a => c*F t r θ a+Chart.T F t r θ a)) (exterior M))
    {t r : ℝ} (ht : 0 < t) (hr : M < r) (m : ℤ) (θ : PolarInterval) (hθ : (θ:ℝ) ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s => azimuthPolar hA m (s,r) θ)
      (azimuthPolar hB m (t,r) θ-c*azimuthPolar hA m (t,r) θ) t := by
  let e := fun p : ℝ × ℝ => (p.1,r,(θ:ℝ),p.2)
  have he : Continuous e := by unfold e; fun_prop
  have hc := (packed_lift_continuous hA).comp he
  have hd := ((packed_lift_continuous hB).comp he).sub (hc.const_mul c)
  have hDiff (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) (a : ℝ) :
      HasDerivAt (fun s => lift A s r θ a) (lift B y r θ a-c*lift A y r θ a) y := by
    have hx : (y,r,(θ:ℝ),a) ∈ exterior M := ⟨hy,hr,hθ,mem_univ _⟩
    have hf : lift A y r θ a = F y r θ a := heA hx
    have hb : lift B y r θ a = c*F y r θ a+Chart.T F y r θ a := heB hx
    rw [hf,hb,add_sub_cancel_left]
    exact pair_lift_time_deriv hF hs heA hx
  have hp := chartMode_spatial_deriv m
    (u := fun s a => lift A s r θ a) (du := fun s a => lift B s r θ a-c*lift A s r θ a)
    hc hd (Ioi_mem_nhds ht) (fun y hy a _ => hDiff y hy a)
  have hEq (s : ℝ) : chartMode m (fun a => lift A s r θ a) = azimuthPolar hA m (s,r) θ :=
    chartMode_periodicLift m (A s r θ)
  have hD : chartMode m (fun a => lift B t r θ a-c*lift A t r θ a) =
      azimuthPolar hB m (t,r) θ-c*azimuthPolar hA m (t,r) θ := by
    change chartMode m (periodicLift (B t r θ-c • A t r θ)) = _
    rw [chartMode_periodicLift]
    change coeffCLM m (B t r θ-c • A t r θ) = coeffCLM m (B t r θ)-c*coeffCLM m (A t r θ)
    rw [map_sub,map_smul,smul_eq_mul]
  simpa only [hEq,hD] using hp

/-- A regular radial derivative remains a strong pointwise derivative
after taking the azimuthal coefficient on the open polar interval. -/
theorem azimuthPolar_radial_deriv {M : ℝ} {U V : Fields} {F : Function4} {A B : Field}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hA : Joint A) (hB : Joint B)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    (heB : EqOn (packed (lift B)) (packed (Chart.R F)) (exterior M))
    {t r : ℝ} (ht : 0 < t) (hr : M < r) (m : ℤ) (θ : PolarInterval) (hθ : (θ:ℝ) ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s => azimuthPolar hA m (t,s) θ) (azimuthPolar hB m (t,r) θ) r := by
  let e := fun p : ℝ × ℝ => (t,p.1,(θ:ℝ),p.2)
  have he : Continuous e := by unfold e; fun_prop
  have hc := (packed_lift_continuous hA).comp he
  have hd := (packed_lift_continuous hB).comp he
  obtain ⟨u,v,hu,hv,hEq⟩ := hF
  obtain ⟨_,_,hu'⟩ := hu.diff hs .R
  obtain ⟨_,_,hv'⟩ := hv.diff hs .R
  have hDiff (y : ℝ) (hy : y ∈ Ioi M) (a : ℝ) :
      HasDerivAt (fun s => lift A t s θ a) (lift B t y θ a) y := by
    have hx : (t,y,(θ:ℝ),a) ∈ exterior M := ⟨ht,hy,hθ,mem_univ _⟩
    have hDeriv := combine_deriv (hu'.radial _ hx) (hv'.radial _ hx)
    have hF' : HasDerivAt (fun s => F t s θ a) _ y := hDeriv.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hy] with s hys
      exact hEq (t,s,θ,a) ⟨ht,hys,hθ,mem_univ _⟩)
    have hB' : lift B t y θ a = Chart.R F t y θ a := heB hx
    rw [hB',Chart.R,hF'.deriv]
    apply hDeriv.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with s hys
    have hx' : (t,s,(θ:ℝ),a) ∈ exterior M := ⟨ht,hys,hθ,mem_univ _⟩
    exact (heA hx').trans (hEq _ hx')
  have hp := chartMode_spatial_deriv m
    (u := fun s a => lift A t s θ a) (du := fun s a => lift B t s θ a)
    hc hd (Ioi_mem_nhds hr) (fun y hy a _ => hDiff y hy a)
  have hEqA (s : ℝ) : chartMode m (fun a => lift A t s θ a) = azimuthPolar hA m (t,s) θ :=
    chartMode_periodicLift m (A t s θ)
  have hEqB : chartMode m (fun a => lift B t r θ a) = azimuthPolar hB m (t,r) θ :=
    chartMode_periodicLift m (B t r θ)
  simpa only [hEqA,hEqB] using hp

private theorem azimuthPolar_axial_difference {M : ℝ} {U V : Fields} {F : Function4} {A B : Field}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hA : Joint A) (hB : Joint B)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    (heB : EqOn (packed (lift B)) (packed (fun t r θ a => F t r θ a+Chart.P F t r θ a)) (exterior M))
    {t r : ℝ} (ht : 0 < t) (hr : M < r) (m : ℤ) :
    azimuthPolar hB m (t,r) = (1+I*(m:ℂ)) • azimuthPolar hA m (t,r) := by
  let f := azimuthPolar hB m (t,r)
  let g := (1+I*(m:ℂ)) • azimuthPolar hA m (t,r)
  let p := projIcc (0:ℝ) Real.pi Real.pi_pos.le
  have hp : Continuous p := continuous_projIcc
  have hEq : EqOn (f ∘ p) (g ∘ p) (Ioo (0:ℝ) Real.pi) := by
    intro θ hθ
    let U₀ := A t r θ
    let U₁ := B t r θ
    have hDiff (a : ℝ) : HasDerivAt (periodicLift U₀) (periodicLift (U₁-U₀) a) a := by
      have hx : (t,r,θ,a) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
      have ha : lift A t r θ a = F t r θ a := heA hx
      have hb : lift B t r θ a = F t r θ a+Chart.P F t r θ a := heB hx
      change HasDerivAt (fun s => lift A t r θ s) (lift B t r θ a-lift A t r θ a) a
      rw [ha,hb,add_sub_cancel_left]
      exact pair_lift_azimuth_deriv hF hs heA hx
    have hh := chartMode_azimuth_deriv m (fun a _ => hDiff a)
      (periodicLift_cont (U₁-U₀))
      (by simp [periodicLift,AddCircle.coe_period])
    rw [chartMode_periodicLift,chartMode_periodicLift] at hh
    change coeffCLM m (U₁-U₀) = I*(m:ℂ)*coeffCLM m U₀ at hh
    rw [map_sub] at hh
    change f (p θ) = g (p θ)
    rw [show p θ = ⟨θ,Ioo_subset_Icc_self hθ⟩ from projIcc_of_mem _ (Ioo_subset_Icc_self hθ)]
    change coeffCLM m U₁ = (1+I*(m:ℂ))*coeffCLM m U₀
    linear_combination hh
  have hClose := hEq.closure (f.continuous.comp hp) (g.continuous.comp hp)
  ext θ
  have hθ : (θ:ℝ) ∈ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact θ.property
  have h' := hClose hθ
  change f (p θ) = g (p θ) at h'
  simpa only [p,projIcc_of_mem _ θ.property,Subtype.coe_eta] using h'

private theorem sourcePolarMoment_azimuth {M : ℝ} {U V : Fields} {F : Function4} {A B : Field}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hA : Joint A) (hB : Joint B)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    (heB : EqOn (packed (lift B)) (packed (fun t r θ a => F t r θ a+Chart.P F t r θ a)) (exterior M))
    {r : ℝ} (hr : M < r) (m : ℤ) (ω : ℂ) :
    sourcePolarMoment hB m ω r = (1+I*(m:ℂ)) • sourcePolarMoment hA m ω r := by
  unfold sourcePolarMoment
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := 2)),
    ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with t ht hne
  rw [azimuthPolar_axial_difference hF hs hA hB heA heB (lt_of_le_of_ne ht.1 hne.symm) hr m,
    smul_comm]

/-- Integration by parts for the switched polar moment with a constant shift
of the time derivative. -/
theorem sourcePolarMoment_time {M R : ℝ} {U V : Fields} {F : Function4} {A B : Field}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hA : Joint A) (hB : Joint B)
    (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    {c : ℂ} (heB : EqOn (packed (lift B)) (packed (fun t r θ a => c*F t r θ a+Chart.T F t r θ a)) (exterior M))
    (hS : SourceCylinderSupport M R F)
    {r : ℝ} (hr : M < r) (m : ℤ) (ω : ℂ) :
    sourcePolarMoment hB m ω r = (c-I*ω) • sourcePolarMoment hA m ω r := by
  let p := projIcc (0:ℝ) Real.pi Real.pi_pos.le
  let a := sourcePolarMoment hA m ω r
  let b := sourcePolarMoment hB m ω r
  have hp : Continuous p := continuous_projIcc
  have hEq : EqOn (b ∘ p) (((c-I*ω) • a) ∘ p) (Ioo 0 Real.pi) := by
    intro θ hθ
    let Θ : PolarInterval := ⟨θ,Ioo_subset_Icc_self hθ⟩
    let w := fun t : ℝ => Complex.exp (I*ω*(t:ℂ))
    let f := fun t => w t * azimuthPolar hA m (t,r) Θ
    let g := fun t => w t * azimuthPolar hB m (t,r) Θ
    have fcont : Continuous f :=
      Continuous.comp (ContinuousMap.evalCLM ℂ Θ).continuous (sourcePolarIntegrand_continuous hA m ω r)
    have gcont : Continuous g :=
      Continuous.comp (ContinuousMap.evalCLM ℂ Θ).continuous (sourcePolarIntegrand_continuous hB m ω r)
    have hzero (t : ℝ) (ht : 0 < t) (hOut : t ∉ Icc (1:ℝ) 2) :
        azimuthPolar hA m (t,r) Θ = 0 := by
      have h0 : A t r θ = 0 := by
        ext1 α
        induction α using QuotientAddGroup.induction_on with
        | _ α =>
          have hx : (t,r,θ,α) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
          exact (heA hx).trans (hS ⟨hx,Or.inl hOut⟩)
      rw [azimuthPolar_apply,show (Θ:ℝ) = θ from rfl,h0]
      exact (coeffCLM m).map_zero
    have hzeroB (t : ℝ) (ht : 0 < t) (hOut : t ∉ Icc (1:ℝ) 2) :
        azimuthPolar hB m (t,r) Θ = 0 := by
      have hSB := (hS.mul_left (fun _ _ _ _ => c)).add hS.time
      have h0 : B t r θ = 0 := by
        ext1 α
        induction α using QuotientAddGroup.induction_on with
        | _ α =>
          have hx : (t,r,θ,α) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
          exact (heB hx).trans (hSB ⟨hx,Or.inl hOut⟩)
      rw [azimuthPolar_apply,show (Θ:ℝ) = θ from rfl,h0]
      exact (coeffCLM m).map_zero
    have hz₂ : azimuthPolar hA m (2,r) Θ = 0 := by
      have hz : EqOn (fun t => azimuthPolar hA m (t,r) Θ) (fun _ => 0) (Ioi (2:ℝ)) :=
        fun t ht => hzero t (by linarith [show (2:ℝ) < t from ht]) (fun he => ht.not_ge he.2)
      have hz' := hz.closure ((ContinuousMap.evalCLM ℂ Θ).continuous.comp
        ((azimuthPolar hA m).continuous.comp (continuous_id.prodMk continuous_const))) continuous_const
      exact hz' (by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl : (2:ℝ) ∈ closure (Ioi 2))
    have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t-(c-I*ω)*f t) t := by
      have hw : HasDerivAt w ((I*ω)*w t) t := by
        have he := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I*ω)).cexp
        simpa only [w,ofRealCLM_apply,ofReal_one,mul_one,mul_comm] using he
      refine (hw.mul (azimuthPolar_time_deriv hF hs hA hB heA heB ht hr m Θ hθ)).congr_deriv ?_
      dsimp only [f,g]
      ring
    have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1/2:ℝ) ≤ 2)
      fcont.continuousOn (fun t ht => hd t (by linarith [ht.1]))
      ((gcont.sub (fcont.const_mul (c-I*ω))).intervalIntegrable (1/2) 2)
    have hfL : f (1/2) = 0 := by
      dsimp only [f]
      rw [hzero _ (by norm_num) (by norm_num),mul_zero]
    have hfR : f 2 = 0 := by simp only [f,hz₂,mul_zero]
    rw [intervalIntegral.integral_sub (gcont.intervalIntegrable _ _)
      ((fcont.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      hfL,hfR,sub_zero,sub_eq_zero] at hFT
    have hCut {k : ℝ → ℂ} (hk : Continuous k) (h0 : ∀ t ∈ Ioo (0:ℝ) (1/2), k t = 0) :
        (∫ t in Icc (0:ℝ) 2, k t) = ∫ t in (1/2:ℝ)..2, k t := by
      have hz : (∫ t in (0:ℝ)..(1/2:ℝ), k t) = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
        exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono h0)
      have hJoined : (∫ t in (0:ℝ)..(1/2:ℝ), k t)+(∫ t in (1/2:ℝ)..2, k t) =
          ∫ t in (0:ℝ)..2, k t :=
        intervalIntegral.integral_add_adjacent_intervals
          (hk.intervalIntegrable (0:ℝ) (1/2:ℝ)) (hk.intervalIntegrable (1/2:ℝ) 2)
      rw [hz,zero_add,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
        ← integral_Icc_eq_integral_Ioc] at hJoined
      exact hJoined.symm
    have hf0 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) : f t = 0 := by
      change w t * azimuthPolar hA m (t,r) Θ = 0
      rw [hzero t ht.1 (fun h => by linarith [ht.2,h.1]),mul_zero]
    have hg0 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) : g t = 0 := by
      change w t * azimuthPolar hB m (t,r) Θ = 0
      rw [hzeroB t ht.1 (fun h => by linarith [ht.2,h.1]),mul_zero]
    change b (p θ) = (((c-I*ω) : ℂ) • a) (p θ)
    rw [show p θ = Θ from projIcc_of_mem _ Θ.property]
    simp only [b,a,sourcePolarMoment,ContinuousMap.smul_apply]
    rw [ContinuousMap.integral_apply ((sourcePolarIntegrand_continuous hB m ω r).integrableOn_Icc) Θ,
      ContinuousMap.integral_apply ((sourcePolarIntegrand_continuous hA m ω r).integrableOn_Icc) Θ]
    change (∫ t in Icc (0:ℝ) 2, g t) = (c-I*ω)*(∫ t in Icc (0:ℝ) 2, f t)
    rw [hCut gcont hg0,hCut fcont hf0]
    exact hFT
  have hClose := hEq.closure (b.continuous.comp hp) (((c-I*ω) • a).continuous.comp hp)
  ext θ
  have hθ : (θ:ℝ) ∈ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact θ.property
  have h' := hClose hθ
  change b (p θ) = ((c-I*ω) • a) (p θ) at h'
  simpa only [p,projIcc_of_mem _ θ.property,Subtype.coe_eta] using h'

private theorem sourcePolarMoment_bounded {M R : ℝ} {A : Field} (hA : Joint A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc M R, ∀ m (ω : ℂ), 0 ≤ ω.im → ‖sourcePolarMoment hA m ω r‖ ≤ C := by
  let K := Icc (0:ℝ) 2 ×ˢ (Icc M R ×ˢ Icc (0:ℝ) Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨2*max 0 B,by positivity,fun r hr m ω hω => ?_⟩
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
      ‖Complex.exp (I*ω*(t:ℂ)) • azimuthPolar hA m (t,r)‖ ≤ max 0 B := by
    rw [norm_smul,Complex.norm_exp]
    have he : (I*ω*(t:ℂ)).re = -ω.im*t := by simp [mul_re,mul_im]
    rw [he]
    calc
      _ ≤ 1*‖azimuthPolar hA m (t,r)‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) ht.1)) (norm_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact azimuthPolar_norm_le hA m (fun θ hθ => (hB (t,r,θ) ⟨ht,hr,hθ⟩).trans (le_max_right _ _))
  have hMaj : IntegrableOn (fun _ : ℝ => max 0 B) (Icc (0:ℝ) 2) := continuous_const.integrableOn_Icc
  have he := norm_integral_le_of_norm_le hMaj ((ae_restrict_mem measurableSet_Icc).mono hf)
  change ‖sourcePolarMoment hA m ω r‖ ≤ _
  refine he.trans_eq ?_
  simp [Real.volume_real_Icc,smul_eq_mul]

private theorem sourcePolarMoment_weighted {M R : ℝ} {U V : Fields} (hs : SmoothPair M U V)
    (p q : ℕ) {F : Function4} (hF : Pair M U V F) (hS : SourceCylinderSupport M R F)
    {A : Field} (hA : Joint A) (heA : EqOn (packed (lift A)) (packed F) (exterior M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc M R, M < r → ∀ (m : ℤ) (ω : ℂ), 0 ≤ ω.im →
      (‖1-I*ω‖^p*‖1+I*(m:ℂ)‖^q)*‖sourcePolarMoment hA m ω r‖ ≤ C := by
  induction p generalizing F A with
  | zero =>
    induction q generalizing F A with
    | zero =>
      obtain ⟨C,hC,hB⟩ := sourcePolarMoment_bounded (M := M) (R := R) hA
      exact ⟨C,hC,fun r hr _ m ω hω => by simpa only [pow_zero,one_mul] using hB r hr m ω hω⟩
    | succ q ih =>
      have hF' := hF.add (pair_axial hF hs)
      obtain ⟨B,hB,hEB⟩ := hF'.extension hs
      have heB : EqOn (packed (lift B)) (packed (fun t r θ a => F t r θ a+Chart.P F t r θ a))
          (exterior M) := fun x hx => hEB x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
      obtain ⟨C,hC,hBound⟩ := ih hF' (hS.add hS.axial) hB heB
      refine ⟨C,hC,fun r hr hrM m ω hω => ?_⟩
      have he := sourcePolarMoment_azimuth hF hs hA hB heA heB hrM m ω
      have hn := congrArg norm he
      rw [norm_smul] at hn
      calc
        _ = (‖1-I*ω‖^0*‖1+I*(m:ℂ)‖^q)*‖sourcePolarMoment hB m ω r‖ := by
          rw [hn]
          simp only [pow_succ]
          ring
        _ ≤ _ := hBound r hr hrM m ω hω
  | succ p ih =>
    have hF' := hF.add (hF.time hs)
    obtain ⟨B,hB,hEB⟩ := hF'.extension hs
    have heB : EqOn (packed (lift B)) (packed (fun t r θ a => F t r θ a+Chart.T F t r θ a))
        (exterior M) := fun x hx => hEB x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1
    obtain ⟨C,hC,hBound⟩ := ih hF' (hS.add hS.time) hB heB
    refine ⟨C,hC,fun r hr hrM m ω hω => ?_⟩
    have heB' : EqOn (packed (lift B)) (packed (fun t r θ a => (1:ℂ)*F t r θ a+Chart.T F t r θ a))
        (exterior M) := by simpa only [one_mul] using heB
    have he := sourcePolarMoment_time hF hs hA hB heA heB' hS hrM m ω
    have hn := congrArg norm he
    rw [norm_smul] at hn
    calc
      _ = (‖1-I*ω‖^p*‖1+I*(m:ℂ)‖^q)*‖sourcePolarMoment hB m ω r‖ := by
        rw [hn]
        simp only [pow_succ]
        ring
      _ ≤ _ := hBound r hr hrM m ω hω

private theorem one_add_abs_le_complex_norm (x : ℝ) :
    1+|x| ≤ 2*‖1+I*(x:ℂ)‖ := by
  have hre := Complex.abs_re_le_norm (1+I*(x:ℂ))
  have him := Complex.abs_im_le_norm (1+I*(x:ℂ))
  simp only [add_re, mul_re,one_re,Complex.I_re,ofReal_re,Complex.I_im,ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero,abs_one] at hre
  simp only [add_im,mul_im,one_im,Complex.I_re,ofReal_re,Complex.I_im,ofReal_im,zero_mul,
    one_mul,zero_add] at him
  linarith

/-- Compactly supported regular frame expressions have arbitrary joint
polynomial decay in real frequency and azimuthal index, uniformly for
nonnegative imaginary frequencies. -/
theorem Chart.Energy.Frame.Pair.sourcePolarMoment_upper_decay
    {M R : ℝ} {U V : Fields} {F : Function4}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hS : SourceCylinderSupport M R F)
    {A : Field} (hA : Joint A) (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc M R, M < r → ∀ (m : ℤ) (ζ : ℂ), 0 ≤ ζ.im →
      ((1+|ζ.re|)^p*(1+|(m:ℝ)|)^q)*‖sourcePolarMoment hA m ζ r‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := sourcePolarMoment_weighted hs p q hF hS hA heA
  refine ⟨2^p*2^q*C,by positivity,fun r hr hrM m ζ hζ => ?_⟩
  have ht : 1+|ζ.re| ≤ 2*‖1-I*ζ‖ := by
    have hr' := Complex.abs_re_le_norm (1-I*ζ)
    have hi' := Complex.abs_im_le_norm (1-I*ζ)
    rw [show (1-I*ζ).re = 1+ζ.im by simp [mul_re]] at hr'
    rw [show (1-I*ζ).im = -ζ.re by simp [mul_im],abs_neg] at hi'
    linarith only [(le_abs_self (1+ζ.im)).trans hr',hi',hζ]
  have ha := one_add_abs_le_complex_norm (m:ℝ)
  calc
    _ ≤ ((2*‖1-I*ζ‖)^p*(2*‖1+I*(m:ℂ)‖)^q)*‖sourcePolarMoment hA m ζ r‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (by positivity) ht _) (pow_le_pow_left₀ (by positivity) ha _)
          (by positivity) (by positivity)) (norm_nonneg _)
    _ = (2^p*2^q)*((‖1-I*ζ‖^p*‖1+I*(m:ℂ)‖^q)*‖sourcePolarMoment hA m ζ r‖) := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h r hr hrM m ζ hζ) (by positivity)

/-- The real-axis specialization of the compact source moment estimate. -/
theorem Chart.Energy.Frame.Pair.sourcePolarMoment_decay {M R : ℝ} {U V : Fields} {F : Function4}
    (hF : Pair M U V F) (hs : SmoothPair M U V) (hS : SourceCylinderSupport M R F)
    {A : Field} (hA : Joint A) (heA : EqOn (packed (lift A)) (packed F) (exterior M))
    (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc M R, M < r → ∀ (m : ℤ) (ω : ℝ),
      ((1+|ω|)^p*(1+|(m:ℝ)|)^q)*‖sourcePolarMoment hA m ω r‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hF.sourcePolarMoment_upper_decay hs hS hA heA p q
  exact ⟨C,hC,fun r hr hrM m ω => by
    simpa only [ofReal_re] using h r hr hrM m (ω:ℂ) (by simp)⟩

end
end ExtremalKerr
