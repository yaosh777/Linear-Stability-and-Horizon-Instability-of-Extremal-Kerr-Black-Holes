import ExtremalKerr.AmbientData

/-! The cutoff source is linear in the scalar field and uses at most three derivatives. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir Filter Topology
open scoped ContDiff
attribute [local instance] positivePeriod

private def zeroSmooth : Smooth Ambient := ⟨fun _ => 0,contDiff_const⟩

private abbrev coefficientFields : Fields := zeroSmooth.fields

private theorem coefficientPair (M : ℝ) : SmoothPair M coefficientFields coefficientFields := by
  have hz : Circular M (val coefficientFields []) := by intro x hx; rfl
  exact ⟨zeroSmooth.tower M,zeroSmooth.tower M,hz,hz⟩

/-- Linear expressions in frame derivatives of order at most \(n+1\).
Coefficients are regular functions independent of the solution. -/
private inductive LinearFrameExpression (n : ℕ) : (Fields → Fn) → Prop
| field (l : Word) (hl : l.length ≤ n+1) : LinearFrameExpression n (fun U => val U l)
| add {e f} : LinearFrameExpression n e → LinearFrameExpression n f →
    LinearFrameExpression n (fun U x => e U x+f U x)
| mul {c f} : Regular coefficientFields coefficientFields c →
    LinearFrameExpression n f → LinearFrameExpression n (fun U x => c x*f U x)

private theorem LinearFrameExpression.next {n : ℕ} {f : Fields → Fn}
    (hf : LinearFrameExpression n f) : LinearFrameExpression (n+1) f := by
  induction hf with
  | field l hl => exact .field l (Nat.le_succ_of_le hl)
  | add _ _ he hf => exact he.add hf
  | mul hc _ hf => exact .mul hc hf

private theorem LinearFrameExpression.diff {n : ℕ} {f : Fields → Fn}
    (hf : LinearFrameExpression n f) (M : ℝ) (i : Dir) :
    ∃ g, LinearFrameExpression (n+1) g ∧ ∀ U, Tower M U → Along M i (f U) (g U) := by
  induction hf with
  | field l hl => exact ⟨_,.field (i::l) (Nat.succ_le_succ hl),fun _ hu => hu.along i l⟩
  | add _ _ he hf =>
    obtain ⟨e,he,de⟩ := he
    obtain ⟨g,hg,dg⟩ := hf
    exact ⟨_,he.add hg,fun U hu => (de U hu).add (dg U hu)⟩
  | mul hc hf ih =>
    obtain ⟨c',hc',dc⟩ := hc.diff (coefficientPair M) i
    obtain ⟨g,hg,dg⟩ := ih
    exact ⟨_,LinearFrameExpression.add (LinearFrameExpression.mul hc' hf.next)
      (LinearFrameExpression.mul hc hg),fun U hu => dc.mul (dg U hu)⟩

private theorem LinearFrameExpression.gradient {n : ℕ} {f : Fields → Fn}
    (hf : LinearFrameExpression n f) (M : ℝ) :
    ∃ g : Dir → Fields → Fn, (∀ i, LinearFrameExpression (n+1) (g i)) ∧
      ∀ U, Tower M U → Gradient M (f U) (fun i => g i U) := by
  choose g hg hd using fun i => hf.diff M i
  refine ⟨g,hg,fun U hu x hx => ?_⟩
  obtain ⟨w,v,q,p,hf',_⟩ := hd .T U hu x hx
  refine ⟨w,v,q,p,hf',fun i => ?_⟩
  obtain ⟨W,A,B,C,he,hi⟩ := hd i U hu x hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hf'.unique he
  exact hi

private theorem LinearFrameExpression.sphere {n : ℕ} {f : Fields → Fn}
    (hf : LinearFrameExpression n f) (M : ℝ) :
    ∃ g, LinearFrameExpression (n+2) g ∧ ∀ U, Tower M U → AngularJet M (f U) (g U) := by
  obtain ⟨g,hg,dg⟩ := hf.gradient M
  obtain ⟨a,ha,da⟩ := (hg .X).gradient M
  obtain ⟨b,hb,db⟩ := (hg .Y).gradient M
  obtain ⟨c,hc,dc⟩ := (hg .Z).gradient M
  exact ⟨_,((ha .X).add (hb .Y)).add (hc .Z),fun U hu =>
    (dg U hu).spherical_jet (da U hu) (db U hu) (dc U hu)⟩

private def evaluateComplex (f : Fields → Fn) (U V : Fields) (x : Event) : ℂ :=
  combine (f U x) (f V x)

private theorem evaluate_time {M : ℝ} {U V : Fields} {F : Function4} {f g : Fields → Fn}
    (hf : EqOn (packed F) (evaluateComplex f U V) (exterior M))
    (hu : Along M .T (f U) (g U)) (hv : Along M .T (f V) (g V)) :
    EqOn (packed (Chart.T F)) (evaluateComplex g U V) (exterior M) := by
  intro x hx
  apply HasDerivAt.deriv
  apply (combine_deriv (hu.time x hx) (hv.time x hx)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show 0 < x.1 from hx.1)] with t ht
  exact hf (show (t,x.2) ∈ exterior M from ⟨ht,hx.2⟩)

private theorem evaluate_radial {M : ℝ} {U V : Fields} {F : Function4} {f g : Fields → Fn}
    (hf : EqOn (packed F) (evaluateComplex f U V) (exterior M))
    (hu : Along M .R (f U) (g U)) (hv : Along M .R (f V) (g V)) :
    EqOn (packed (Chart.R F)) (evaluateComplex g U V) (exterior M) := by
  intro x hx
  apply HasDerivAt.deriv
  apply (combine_deriv (hu.radial x hx) (hv.radial x hx)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show M < x.2.1 from hx.2.1)] with r hr
  exact hf (show (x.1,r,x.2.2) ∈ exterior M from ⟨hx.1,hr,hx.2.2⟩)

private theorem evaluate_spherical {M : ℝ} {U V : Fields} {F : Function4} {f g : Fields → Fn}
    (hf : EqOn (packed F) (evaluateComplex f U V) (exterior M))
    (hu : AngularJet M (f U) (g U)) (hv : AngularJet M (f V) (g V)) :
    EqOn (packed (Chart.spherical F)) (evaluateComplex g U V) (exterior M) := by
  obtain ⟨q,p,w,v,hq,hp,hw,hva,el⟩ := hu
  obtain ⟨Q,P',W,V',hQ,hP,hW,hV,ek⟩ := hv
  have h₁ := polar_pair hf hq hQ
  have h₂ := polar_pair h₁ hw hW
  have h₃ := axial_pair (axial_pair hf hp hP) hva hV
  intro x hx
  change packed (D (D F)) x + ((cos x.2.2.1/sin x.2.2.1 : ℝ) : ℂ)*packed (D F) x +
    packed (P (P F)) x/(sin x.2.2.1 : ℂ)^2 = combine (g U x) (g V x)
  rw [h₁ x hx,h₂ x hx,h₃ x hx,el x hx,ek x hx]
  unfold combine
  push_cast
  ring

private theorem smooth_ramp : ContDiff ℝ ∞ ramp := by unfold ramp; fun_prop

private theorem cutoff_first_eq (t : ℝ) : deriv timeCutoff t = ((deriv ramp t : ℝ) : ℂ) :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((smooth_ramp.differentiable (by simp) t).hasDerivAt)).deriv

private theorem cutoff_second_eq (t : ℝ) : deriv (deriv timeCutoff) t = ((deriv (deriv ramp) t : ℝ) : ℂ) := by
  rw [show deriv timeCutoff = fun s => ((deriv ramp s : ℝ) : ℂ) from funext cutoff_first_eq]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (((contDiff_infty_iff_deriv.mp smooth_ramp).2.differentiable (by simp) t).hasDerivAt)).deriv

private def cutoffValue (M : ℝ) (x : Event) : ℝ :=
  -timeCoeff M x.2.1 x.2.2.1*deriv (deriv ramp) x.1+2*M*deriv ramp x.1

private def cutoffTime (M : ℝ) (x : Event) : ℝ :=
  -2*timeCoeff M x.2.1 x.2.2.1*deriv ramp x.1

private def cutoffRadial (M : ℝ) (x : Event) : ℝ :=
  4*M*radius x*deriv ramp x.1

private def cutoffExpression (M : ℝ) (U : Fields) (x : Event) : ℝ :=
  cutoffValue M x*val U [] x+cutoffTime M x*val U [.T] x+cutoffRadial M x*val U [.R] x

private theorem cutoffExpression_order (M : ℝ) : LinearFrameExpression 0 (cutoffExpression M) := by
  have h₁ := (contDiff_infty_iff_deriv.mp smooth_ramp).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have hT : Regular coefficientFields coefficientFields (fun x => deriv ramp x.1) := .time h₁
  have hTT : Regular coefficientFields coefficientFields (fun x => deriv (deriv ramp) x.1) := .time h₂
  have hA : Regular coefficientFields coefficientFields (fun x => timeCoeff M x.2.1 x.2.2.1) := by
    simp only [timeCoeff,rho2,sq]
    exact .add (.add (.mul .r .r) (.mul (.const _) (.mul (.sphere .z) (.sphere .z))))
      (.mul (.const _) .r)
  have hv : Regular coefficientFields coefficientFields (cutoffValue M) :=
    .add (.mul hA.neg hTT) (.mul (.const (2*M)) hT)
  have ht : Regular coefficientFields coefficientFields (cutoffTime M) :=
    .mul (.mul (.const (-2)) hA) hT
  have hr : Regular coefficientFields coefficientFields (cutoffRadial M) :=
    .mul (.mul (.const (4*M)) .r) hT
  exact .add (.add (.mul hv (.field [] (by simp))) (.mul ht (.field [.T] (by simp))))
    (.mul hr (.field [.R] (by simp)))

private theorem cutoffExpression_eval {M : ℝ} {U V : Fields} {F : Field}
    (hF : Classical M F (U []) (V [])) (hu : Tower M U) (hv : Tower M V) :
    EqOn (packed (Chart.source M timeCutoff (lift F)))
      (evaluateComplex (cutoffExpression M) U V) (exterior M) := by
  have hf : EqOn (packed (lift F)) (evaluateComplex (fun U => val U []) U V) (exterior M) :=
    fun x hx => hF.values x.1 hx.1.le x.2.1 hx.2.1.le x.2.2.1 (Ioo_subset_Icc_self hx.2.2.1) x.2.2.2
  have ht := evaluate_time (g := fun W => val W [.T]) hf (hu.along .T []) (hv.along .T [])
  have hr := evaluate_radial (g := fun W => val W [.R]) hf (hu.along .R []) (hv.along .R [])
  intro x hx
  change -(timeCoeff M x.2.1 x.2.2.1 : ℂ)*
      (deriv (deriv timeCutoff) x.1*packed (lift F) x+
        2*deriv timeCutoff x.1*packed (Chart.T (lift F)) x)+
      4*M*x.2.1*deriv timeCutoff x.1*packed (Chart.R (lift F)) x+
      2*M*deriv timeCutoff x.1*packed (lift F) x = _
  rw [hf hx,ht hx,hr hx,cutoff_first_eq,cutoff_second_eq]
  unfold evaluateComplex cutoffExpression cutoffValue cutoffTime cutoffRadial radius combine
  push_cast
  ring

private theorem sourceComponents_expression (M : ℝ) (i : Fin 7) :
    ∃ e, LinearFrameExpression 2 e ∧
      ∀ {F : Field} U V, Classical M F (U []) (V []) → Tower M U → Tower M V →
        EqOn (packed (Chart.components (Chart.source M timeCutoff (lift F)) i))
          (evaluateComplex e U V) (exterior M) := by
  have h₀ := cutoffExpression_order M
  obtain ⟨a,ha,da⟩ := h₀.diff M .T
  obtain ⟨b,hb,db⟩ := h₀.diff M .R
  obtain ⟨c,hc,dc⟩ := ha.diff M .T
  obtain ⟨d,hd,dd⟩ := hb.diff M .T
  obtain ⟨e,he,de⟩ := hb.diff M .R
  obtain ⟨g,hg,dg⟩ := h₀.sphere M
  fin_cases i
  · exact ⟨_,h₀.next.next,fun _ _ hF hu hv => cutoffExpression_eval hF hu hv⟩
  · exact ⟨_,ha.next,fun U V hF hu hv =>
      evaluate_time (cutoffExpression_eval hF hu hv) (da U hu) (da V hv)⟩
  · exact ⟨_,hb.next,fun U V hF hu hv =>
      evaluate_radial (cutoffExpression_eval hF hu hv) (db U hu) (db V hv)⟩
  · exact ⟨_,hc,fun U V hF hu hv =>
      evaluate_time (evaluate_time (cutoffExpression_eval hF hu hv) (da U hu) (da V hv))
        (dc U hu) (dc V hv)⟩
  · exact ⟨_,hd,fun U V hF hu hv =>
      evaluate_time (evaluate_radial (cutoffExpression_eval hF hu hv) (db U hu) (db V hv))
        (dd U hu) (dd V hv)⟩
  · exact ⟨_,he,fun U V hF hu hv =>
      evaluate_radial (evaluate_radial (cutoffExpression_eval hF hu hv) (db U hu) (db V hv))
        (de U hu) (de V hv)⟩
  · exact ⟨_,hg,fun U V hF hu hv =>
      evaluate_spherical (cutoffExpression_eval hF hu hv) (dg U hu) (dg V hv)⟩

/-- The source cylinder in regular ingoing coordinates, with one azimuthal period. -/
def switchCylinder (M L : ℝ) : Set Event :=
  Icc 0 2 ×ˢ Icc M L ×ˢ Icc 0 π ×ˢ Icc 0 (2*π)

private theorem LinearFrameExpression.control {n : ℕ} {f : Fields → Fn}
    (hf : LinearFrameExpression n f) {M : ℝ} (hM : 0 < M) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U, Tower M U → ∀ x ∈ exterior M ∩ switchCylinder M L,
      |f U x| ≤ C*(|val U [] x|+total U n x) := by
  induction hf with
  | field l hl =>
    cases l with
    | nil =>
      exact ⟨1,zero_le_one,fun U _ x _ => by simpa only [one_mul] using
        (le_add_of_nonneg_right (total_nonneg U n x) : |val U [] x| ≤ _ )⟩
    | cons i l =>
      have hlen : l.length ≤ n := Nat.le_of_succ_le_succ hl
      refine ⟨1/M+2,by positivity,fun U hu x hx => (hu.bound hM i l hlen hx.1).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
  | add _ _ he hf =>
    obtain ⟨C,hC,he⟩ := he
    obtain ⟨D,hD,hf⟩ := hf
    refine ⟨C+D,add_nonneg hC hD,fun U hu x hx => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (he U hu x hx) (hf U hu x hx))
  | @mul c f hc hf ih =>
    have hs : IsCompact (switchCylinder M L) :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn hc.cont.continuousOn
    obtain ⟨C,hC,hf⟩ := ih
    refine ⟨max 0 D*C,by positivity,fun U hu x hx => ?_⟩
    rw [abs_mul,mul_assoc]
    exact mul_le_mul ((hD x hx.2).trans (le_max_right 0 D)) (hf U hu x hx)
      (abs_nonneg _) (le_max_left _ _)

set_option maxHeartbeats 900000 in
/-- Each component of the actual cutoff source is controlled by the
second commuted energy density and the undifferentiated field. -/
theorem sourceComponents_control (hM : 0 < M) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {F : Field} {J : Fin 7 → Field} U V,
        Classical M F (U []) (V []) → Tower M U → Tower M V →
        SourceComponents M timeCutoff F J → ∀ i x, x ∈ exterior M ∩ switchCylinder M L →
        ‖packed (lift (J i)) x‖^2 ≤ C*((val U [] x)^2+total U 2 x^2+
          ((val V [] x)^2+total V 2 x^2)) := by
  choose e he ev using sourceComponents_expression M
  choose K hK hb using fun i => (he i).control hM L
  let C := 2*∑ i, K i^2
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro F J U V hF hu hv hJ i x hx
  have heq := hJ.values i x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1.1 hx.1.2.1 hx.1.2.2.1
  change packed (lift (J i)) x = packed (Chart.components (Chart.source M timeCutoff (lift F)) i) x at heq
  rw [heq,ev i U V hF hu hv hx.1]
  have hKle : K i^2 ≤ ∑ j, K j^2 := Finset.single_le_sum (fun j _ => sq_nonneg (K j)) (Finset.mem_univ i)
  have hControl (W : Fields) (hw : Tower M W) :
      (e i W x)^2 ≤ C*((val W [] x)^2+total W 2 x^2) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hb i W hw x hx) 2
    rw [sq_abs,mul_pow] at hs
    calc
      _ ≤ K i^2*(|val W [] x|+total W 2 x)^2 := hs
      _ ≤ K i^2*(2*((val W [] x)^2+total W 2 x^2)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith only [sq_nonneg (|val W [] x|-total W 2 x),sq_abs (val W [] x)]
      _ ≤ _ := by
        dsimp only [C]
        linarith only [mul_le_mul_of_nonneg_right hKle
          (by positivity : 0 ≤ 2*((val W [] x)^2+total W 2 x^2))]
  rw [← Complex.normSq_eq_norm_sq]
  simp only [evaluateComplex,combine,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  nlinarith only [hControl U hu,hControl V hv]

end
end ExtremalKerr.Chart.Energy.Frame