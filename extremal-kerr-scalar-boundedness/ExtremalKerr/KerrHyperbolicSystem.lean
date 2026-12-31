import ExtremalKerr.KerrWaveCoefficients
import ExtremalKerr.RadialConstraintTransport

/-! Exact first-order symmetric hyperbolic reduction of the scalar Kerr
operator using the ambient rotation frame. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set
open scoped ContDiff Topology

private def kerrSecond (u : Smooth Ambient) (y : Ambient) (i j : Fin 4) : ℝ :=
  ((u.act (kerrSpatialDir j)).act (kerrSpatialDir i)).val y

/-- Smooth ambient extension of the scalar wave operator multiplied by
the usual factor `ρ²`. -/
def kerrAmbientWave (M : ℝ) (u : Smooth Ambient) (y : Ambient) : ℝ :=
  let p := kerrWavePrincipal M y
  (-p.timeWeight)*((u.act .T).act .T).val y+
    2*p.timeWeight*p.drift*((u.act .T).act .R).val y+
    2*M*(u.act .T).val y+
    (∑ i, p.gradientAction (kerrSecond u y i) i)-
    p.timeWeight*p.drift^2*((u.act .R).act .R).val y+
    2*(kerrEffectiveRadius M y-M)*(u.act .R).val y

theorem kerrAmbientWave_eq_operator {M : ℝ} (hM : 0 < M) (u : Smooth Ambient)
    {x : Event} (hx : M/2 ≤ x.2.1) :
    kerrAmbientWave M u (embed x) = op M u.fields [] x := by
  let y := embed x
  let p := kerrWavePrincipal M y
  have hmix (j : Fin 3) : kerrSecond u y j.succ 0 = kerrSecond u y 0 j.succ := by
    simp only [kerrSecond,kerrSpatialDir_zero,kerrSpatialDir_succ]
    rw [u.act_commute_radial]
  have hZ : (∑ j, p.angularShift j*kerrSecond u y 0 j.succ) =
      M*((u.act .Z).act .R).val y := by
    simp only [kerrSecond,kerrSpatialDir_zero,kerrSpatialDir_succ]
    have he : (fun j : Fin 3 => ((u.act (kerrRotationDir j)).act .R).val y) =
        fun j => ((u.act .R).act (kerrRotationDir j)).val y :=
      funext fun j => congrArg (fun f : Smooth Ambient => f.val y) (u.act_commute_radial _)
    change (∑ j, p.angularShift j*(fun j : Fin 3 => ((u.act (kerrRotationDir j)).act .R).val y) j) = _
    rw [he,shifted_rotation,← u.act_commute_radial .Z]
  have hRR := kerrPrincipal_rr_embed hM hx
  have hA := kerrTimeWeight_embed hM hx
  have hc : 2*p.timeWeight*p.drift = 4*M*x.2.1 := by
    change 2*kerrTimeWeight M (embed x)*kerrShiftSpeed M (embed x) = _
    unfold kerrShiftSpeed
    rw [kerrEffectiveRadius_embed hM hx]
    have he : kerrTimeWeight M (embed x) ≠ 0 := (kerrTimeWeight_pos hM _).ne'
    field_simp [he]
    ring
  change -p.timeWeight*((u.act .T).act .T).val y+
    2*p.timeWeight*p.drift*((u.act .T).act .R).val y+
    2*M*(u.act .T).val y+(∑ i, p.gradientAction (kerrSecond u y i) i)-
    p.timeWeight*p.drift^2*((u.act .R).act .R).val y+
    2*(kerrEffectiveRadius M (embed x)-M)*(u.act .R).val y = _
  rw [p.gradientAction_second (kerrSecond u y) hmix,hZ,hc,kerrEffectiveRadius_embed hM hx]
  have hrad : p.radialWeight+∑ j, (p.angularShift j)^2 =
      delta M x.2.1+p.timeWeight*p.drift^2 := sub_eq_iff_eq_add.mp hRR
  rw [hrad]
  change p.timeWeight = timeCoeff M x.2.1 x.2.2.1 at hA
  rw [hA]
  simp only [op,lap,val,Smooth.fields,Smooth.iterate,Smooth.profile,Smooth.pack,Smooth.pull,Smooth.cm,
    kerrSecond,kerrSpatialDir_zero,kerrSpatialDir_succ,Fin.sum_univ_three,ContinuousMap.coe_mk,y,
    show kerrRotationDir 0 = .X from rfl,show kerrRotationDir 1 = .Y from rfl,
    show kerrRotationDir 2 = .Z from rfl]
  ring

/-- A pair of smooth ambient fields is mapped to the complex ingoing
Klein–Gordon operator on the open exterior. -/
theorem kerrAmbientWave_eq_chart {M : ℝ} (hM : 0 < M) (u v : Smooth Ambient)
    {x : Event} (hx : x ∈ exterior M) :
    combine (kerrAmbientWave M u (embed x)) (kerrAmbientWave M v (embed x)) =
      wave M (lift (Smooth.field u v)) x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hr : M/2 ≤ x.2.1 := le_trans (by linarith) hx.2.1.le
  rw [kerrAmbientWave_eq_operator hM u hr,kerrAmbientWave_eq_operator hM v hr,
    (u.tower M).operator [] hx,(v.tower M).operator [] hx]
  exact ((Smooth.classical_field u v M).wave_eq
    (fun t r θ a => (Smooth.dt u v t r θ a).differentiableAt) hx.1 hx.2.1 hx.2.2.1 x.2.2.2).symm

/-- Smooth ambient fields for the displacement, momentum and gradient rows. -/
abbrev SmoothWaveState := Smooth Ambient × Smooth Ambient × (Fin 4 → Smooth Ambient)

def waveStateAt (s : SmoothWaveState) (y : Ambient) : WaveState :=
  (s.1.val y,s.2.1.val y,fun i => (s.2.2 i).val y)

def waveStateDerivative (s : SmoothWaveState) (i : Dir) (y : Ambient) : WaveState :=
  ((s.1.act i).val y,(s.2.1.act i).val y,fun j => ((s.2.2 j).act i).val y)

private def shiftField (M : ℝ) (hM : 0 < M) : Smooth Ambient :=
  ⟨kerrShiftSpeed M,kerrShiftSpeed_smooth hM⟩

private theorem shiftField_act_time (M : ℝ) (hM : 0 < M) (y : Ambient) :
    ((shiftField M hM).act .T).val y = 0 :=
  (shiftField M hM).act_time_stationary (by intros; rfl) y

private def smoothSub (u v : Smooth Ambient) : Smooth Ambient :=
  ⟨fun y => u.val y-v.val y,u.property.sub v.property⟩

private theorem act_sub_value (u v : Smooth Ambient) (i : Dir) (y : Ambient) :
    ((smoothSub u v).act i).val y = (u.act i).val y-(v.act i).val y := by
  change (fderiv ℝ (u.val-v.val) y) (vector i y) =
    (fderiv ℝ u.val y) (vector i y)-(fderiv ℝ v.val y) (vector i y)
  rw [((u.gradient y).sub (v.gradient y)).fderiv]
  rfl

/-- Momentum is the derivative in the stationary transport direction. -/
def kerrMomentum (M : ℝ) (hM : 0 < M) (u : Smooth Ambient) : Smooth Ambient :=
  smoothSub (u.act .T) (smoothMul (shiftField M hM) (u.act .R))

private theorem momentum_act (M : ℝ) (hM : 0 < M) (u : Smooth Ambient) (i : Dir) (y : Ambient) :
    ((kerrMomentum M hM u).act i).val y =
      ((u.act .T).act i).val y-
        (((shiftField M hM).act i).val y*(u.act .R).val y+
          kerrShiftSpeed M y*((u.act .R).act i).val y) := by
  rw [kerrMomentum,act_sub_value,act_mul]
  rfl

/-- First-order state with the momentum and gradient constrained to be
derivatives of the displacement. -/
def kerrWaveJet (M : ℝ) (hM : 0 < M) (u : Smooth Ambient) : SmoothWaveState :=
  (u,kerrMomentum M hM u,fun i => u.act (kerrSpatialDir i))

/-- The lower-order rows as functions of the value of the state. -/
def kerrLowerValues (M : ℝ) (hM : 0 < M) (y : Ambient) (u : WaveState) : WaveState :=
  let c := kerrShiftSpeed M y
  let b := u.2.2 0
  (u.2.1, 2*M*(u.2.1+c*b)+
    (2*(kerrEffectiveRadius M y-M)+kerrTimeWeight M y*c*((shiftField M hM).act .R).val y)*b,
    fun i => ((shiftField M hM).act (kerrSpatialDir i)).val y*b)

def kerrLowerRows (M : ℝ) (hM : 0 < M) (s : SmoothWaveState) (y : Ambient) : WaveState :=
  kerrLowerValues M hM y (waveStateAt s y)

theorem kerrLowerValues_smooth {M : ℝ} (hM : 0 < M) (u : WaveState) :
    ContDiff ℝ ∞ (fun y => kerrLowerValues M hM y u) := by
  have hc := kerrShiftSpeed_smooth hM
  have hA := kerrTimeWeight_smooth M
  have hr := kerrEffectiveRadius_smooth M
  have hd (i : Dir) : ContDiff ℝ ∞ (fun y => ((shiftField M hM).act i).val y) :=
    ((shiftField M hM).act i).property
  unfold kerrLowerValues
  refine contDiff_const.prodMk (ContDiff.prodMk ?_ ?_)
  · fun_prop
  · apply contDiff_pi.mpr
    intro i
    exact (hd _).mul contDiff_const

/-- Symmetric principal form of the first-order Cauchy system. The test
state tests the displacement, momentum and each spatial gradient row. -/
def KerrFirstOrder (M : ℝ) (hM : 0 < M) (s : SmoothWaveState) : Prop :=
  ∀ y w, let p := kerrWavePrincipal M y
    p.timeForm (waveStateDerivative s .T y) w +
      (∑ i, p.spatialForm i (waveStateDerivative s (kerrSpatialDir i) y) w) =
        p.pairRows (kerrLowerRows M hM s y) w

theorem kerrFirstOrder_iff_rows (M : ℝ) (hM : 0 < M) (s : SmoothWaveState) :
    KerrFirstOrder M hM s ↔
      ∀ y, (kerrWavePrincipal M y).principalRows (waveStateDerivative s .T y)
          (fun i => waveStateDerivative s (kerrSpatialDir i) y) = kerrLowerRows M hM s y := by
  unfold KerrFirstOrder
  simp only [WavePrincipal.principalForms_eq_rows]
  exact forall_congr' fun y =>
    (kerrWavePrincipal M y).pairRows_eq_iff (kerrWavePrincipal_radial_pos hM y) _ _

/-- The first-order rows of the displacement jet differ from the prescribed
rows by the scalar wave residual in the momentum row. -/
theorem kerrWaveJet_rows (M : ℝ) (hM : 0 < M) (u : Smooth Ambient) (y : Ambient) :
    let s := kerrWaveJet M hM u
    let l := kerrLowerRows M hM s y
    (kerrWavePrincipal M y).principalRows (waveStateDerivative s .T y)
        (fun i => waveStateDerivative s (kerrSpatialDir i) y) =
      (l.1,l.2.1-kerrAmbientWave M u y,l.2.2) := by
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · let p := kerrWavePrincipal M y
    change p.timeWeight*(((kerrMomentum M hM u).act .T).val y-
        p.drift*((kerrMomentum M hM u).act .R).val y)-
        (∑ i, p.gradientAction (kerrSecond u y i) i) =
      2*M*((kerrMomentum M hM u).val y+p.drift*(u.act .R).val y)+
        (2*(kerrEffectiveRadius M y-M)+p.timeWeight*p.drift*((shiftField M hM).act .R).val y)*
          (u.act .R).val y - kerrAmbientWave M u y
    rw [momentum_act,momentum_act,shiftField_act_time,u.act_commute_time .R]
    unfold kerrAmbientWave
    change p.timeWeight*(((u.act .T).act .T).val y-
        (0*(u.act .R).val y+p.drift*((u.act .T).act .R).val y)-
        p.drift*(((u.act .T).act .R).val y-
          (((shiftField M hM).act .R).val y*(u.act .R).val y+
            p.drift*((u.act .R).act .R).val y)))-
        (∑ i, p.gradientAction (kerrSecond u y i) i) =
      2*M*((u.act .T).val y-p.drift*(u.act .R).val y+p.drift*(u.act .R).val y)+
        (2*(kerrEffectiveRadius M y-M)+p.timeWeight*p.drift*((shiftField M hM).act .R).val y)*
          (u.act .R).val y -
        (-p.timeWeight*((u.act .T).act .T).val y+
          2*p.timeWeight*p.drift*((u.act .T).act .R).val y+2*M*(u.act .T).val y+
          (∑ i, p.gradientAction (kerrSecond u y i) i)-
          p.timeWeight*p.drift^2*((u.act .R).act .R).val y+
          2*(kerrEffectiveRadius M y-M)*(u.act .R).val y)
    ring
  · funext i
    let d := kerrSpatialDir i
    change ((u.act d).act .T).val y-kerrShiftSpeed M y*((u.act d).act .R).val y-
      ((kerrMomentum M hM u).act d).val y = ((shiftField M hM).act d).val y*(u.act .R).val y
    rw [momentum_act,u.act_commute_time d,u.act_commute_radial d]
    ring

/-- For a state coming from a smooth displacement, the symmetric
hyperbolic system is equivalent to the ambient scalar wave equation. -/
theorem kerrFirstOrder_waveJet_iff (M : ℝ) (hM : 0 < M) (u : Smooth Ambient) :
    KerrFirstOrder M hM (kerrWaveJet M hM u) ↔ ∀ y, kerrAmbientWave M u y = 0 := by
  rw [kerrFirstOrder_iff_rows]
  constructor
  · intro h y
    have he := congrArg (fun v : WaveState => v.2.1) ((kerrWaveJet_rows M hM u y).symm.trans (h y))
    simp only at he
    linarith only [he]
  · intro h y
    rw [kerrWaveJet_rows,h y,sub_zero]

/-- An ambient wave solution restricts to a homogeneous scalar field in
the exterior chart. -/
theorem kerrAmbientWave_homogeneous {M : ℝ} (hM : 0 < M) (u v : Smooth Ambient)
    (hu : ∀ y, kerrAmbientWave M u y = 0) (hv : ∀ y, kerrAmbientWave M v y = 0) :
    Homogeneous M (Smooth.field u v) := by
  apply Smooth.homogeneous
  intro t r θ a ht hr hθ
  let x : Event := (t,r,θ,a)
  change wave M (lift (Smooth.field u v)) x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
  rw [← kerrAmbientWave_eq_chart hM u v (x := x) ⟨ht,hr,hθ,mem_univ _⟩,hu,hv,combine]
  simp

/-- The displacement equation and the gradient constraints of a
first-order solution. The propagated constraints obey a triangular
transport system. -/
theorem KerrFirstOrder.gradient_constraints {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    (h : KerrFirstOrder M hM s) :
    s.2.1 = kerrMomentum M hM s.1 ∧
    ∀ i y, let e := fun j => smoothSub (s.2.2 j) (s.1.act (kerrSpatialDir j))
      ((e i).act .T).val y-kerrShiftSpeed M y*((e i).act .R).val y =
        ((shiftField M hM).act (kerrSpatialDir i)).val y*(e 0).val y := by
  have hrows := (kerrFirstOrder_iff_rows M hM s).mp h
  have hp : s.2.1 = kerrMomentum M hM s.1 := by
    apply Subtype.ext
    funext y
    exact (congrArg (fun v : WaveState => v.1) (hrows y)).symm
  refine ⟨hp,?_⟩
  intro i y
  have he := congrArg (fun v : WaveState => v.2.2 i) (hrows y)
  let d := kerrSpatialDir i
  change ((s.2.2 i).act .T).val y-kerrShiftSpeed M y*((s.2.2 i).act .R).val y-
      (s.2.1.act d).val y =
    ((shiftField M hM).act d).val y*(s.2.2 0).val y at he
  rw [hp,momentum_act] at he
  dsimp only
  rw [act_sub_value,act_sub_value,s.1.act_commute_time d,s.1.act_commute_radial d]
  change _ = ((shiftField M hM).act d).val y*((s.2.2 0).val y-(s.1.act .R).val y)
  linarith only [he]

/-- Compatibility of the gradient data on the initial slice propagates
through the first-order system. -/
theorem KerrFirstOrder.eq_waveJet {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    (h : KerrFirstOrder M hM s)
    (hinit : ∀ i (r : ℝ) (z : ℝ × ℝ × ℝ),
      (s.2.2 i).val (0,r,z) = ((s.1).act (kerrSpatialDir i)).val (0,r,z)) :
    s = kerrWaveJet M hM s.1 := by
  obtain ⟨hp,he⟩ := h.gradient_constraints
  let e (i : Fin 4) := smoothSub (s.2.2 i) ((s.1).act (kerrSpatialDir i))
  have hz := stationaryRadial_constraints_zero (shiftField M hM) e
    (fun i y => ((shiftField M hM).act (kerrSpatialDir i)).val y)
    (by intros; rfl) (kerrShiftSpeed_pos hM) (kerrShiftSpeed_lt_one hM)
    (by intros; rfl) he
    (fun i r z => sub_eq_zero.mpr (hinit i r z))
  exact Prod.ext rfl (Prod.ext hp (funext fun i => Subtype.ext
    (funext fun y => sub_eq_zero.mp (hz i y))))

/-- A solution of the first-order system with compatible initial gradients
solves the ambient scalar wave equation. -/
theorem KerrFirstOrder.ambient_wave {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    (h : KerrFirstOrder M hM s)
    (hinit : ∀ i (r : ℝ) (z : ℝ × ℝ × ℝ),
      (s.2.2 i).val (0,r,z) = ((s.1).act (kerrSpatialDir i)).val (0,r,z)) :
    ∀ y, kerrAmbientWave M s.1 y = 0 :=
  (kerrFirstOrder_waveJet_iff M hM s.1).mp ((h.eq_waveJet hinit) ▸ h)

/-- An open angular box containing the unit sphere. -/
def kerrAngularNeighborhood : Set Ambient :=
  {y | |y.2.2.1| < 3/2 ∧ |y.2.2.2.1| < 3/2 ∧ |y.2.2.2.2| < 3/2}

theorem isOpen_kerrAngularNeighborhood : IsOpen kerrAngularNeighborhood := by
  unfold kerrAngularNeighborhood
  exact (isOpen_lt continuous_snd.snd.fst.abs continuous_const).inter
    ((isOpen_lt continuous_snd.snd.snd.fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.snd.snd.snd.abs continuous_const))

theorem embed_mem_kerrAngularNeighborhood (x : Event) : embed x ∈ kerrAngularNeighborhood := by
  change |sin x.2.2.1*cos x.2.2.2| < 3/2 ∧
    |sin x.2.2.1*sin x.2.2.2| < 3/2 ∧ |cos x.2.2.1| < 3/2
  refine ⟨?_,?_,(abs_cos_le_one _).trans_lt (by norm_num)⟩
  · rw [abs_mul]
    exact (mul_le_mul (abs_sin_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_lt (by norm_num)
  · rw [abs_mul]
    exact (mul_le_mul (abs_sin_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_lt (by norm_num)

/-- The first-order row equation on the future angular neighborhood of the
physical sphere. -/
def KerrFutureRows (M : ℝ) (hM : 0 < M) (s : SmoothWaveState) : Prop :=
  ∀ y ∈ kerrAngularNeighborhood, 0 ≤ y.1 →
    (kerrWavePrincipal M y).principalRows (waveStateDerivative s .T y)
      (fun i => waveStateDerivative s (kerrSpatialDir i) y) = kerrLowerRows M hM s y

theorem KerrFutureRows.momentum_at {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    (h : KerrFutureRows M hM s) {y : Ambient} (hy : y ∈ kerrAngularNeighborhood) (ht : 0 ≤ y.1) :
    s.2.1.val y = (kerrMomentum M hM s.1).val y :=
  (congrArg (fun v : WaveState => v.1) (h y hy ht)).symm

private theorem eventually_futureInterior {y : Ambient}
    (hy : y ∈ kerrAngularNeighborhood) (ht : 0 < y.1) :
    ∀ᶠ w in 𝓝 y, w ∈ kerrAngularNeighborhood ∧ 0 < w.1 :=
  (isOpen_kerrAngularNeighborhood.inter (isOpen_lt continuous_const continuous_fst)).mem_nhds ⟨hy,ht⟩

private theorem act_eq_of_eventuallyEq {u v : Smooth Ambient} {y : Ambient}
    (h : u.val =ᶠ[𝓝 y] v.val) (d : Dir) : (u.act d).val y = (v.act d).val y :=
  congrArg (fun L : Ambient →L[ℝ] ℝ => L (vector d y)) h.fderiv_eq

/-- The gradient defect satisfies the triangular radial transport system
in the interior of the future angular neighborhood. -/
theorem KerrFutureRows.gradient_transport {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    (h : KerrFutureRows M hM s) (i : Fin 4) {y : Ambient}
    (hy : y ∈ kerrAngularNeighborhood) (ht : 0 < y.1) :
    let e := fun j => smoothSub (s.2.2 j) (s.1.act (kerrSpatialDir j))
    ((e i).act .T).val y-kerrShiftSpeed M y*((e i).act .R).val y =
      ((shiftField M hM).act (kerrSpatialDir i)).val y*(e 0).val y := by
  have hMom : s.2.1.val =ᶠ[𝓝 y] (kerrMomentum M hM s.1).val :=
    (eventually_futureInterior hy ht).mono fun z hz => h.momentum_at hz.1 hz.2.le
  have he := congrArg (fun v : WaveState => v.2.2 i) (h y hy ht.le)
  let d := kerrSpatialDir i
  change ((s.2.2 i).act .T).val y-kerrShiftSpeed M y*((s.2.2 i).act .R).val y-
      (s.2.1.act d).val y =
    ((shiftField M hM).act d).val y*(s.2.2 0).val y at he
  rw [act_eq_of_eventuallyEq hMom d,momentum_act] at he
  dsimp only
  rw [act_sub_value,act_sub_value,s.1.act_commute_time d,s.1.act_commute_radial d]
  change _ = ((shiftField M hM).act d).val y*((s.2.2 0).val y-(s.1.act .R).val y)
  linarith only [he]

/-- The locally solved first-order state agrees with the displacement jet
throughout the future angular neighborhood if the initial gradient is compatible. -/
theorem KerrFutureRows.eq_waveJet_at {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    (h : KerrFutureRows M hM s)
    (hinit : ∀ i (r : ℝ) (z : ℝ × ℝ × ℝ),
      (s.2.2 i).val (0,r,z) = ((s.1).act (kerrSpatialDir i)).val (0,r,z))
    {y : Ambient} (hy : y ∈ kerrAngularNeighborhood) (ht : 0 ≤ y.1) :
    waveStateAt s y = waveStateAt (kerrWaveJet M hM s.1) y := by
  let e (i : Fin 4) := smoothSub (s.2.2 i) ((s.1).act (kerrSpatialDir i))
  have hz := stationaryRadial_constraints_zero_future (shiftField M hM) e
    (fun i y => ((shiftField M hM).act (kerrSpatialDir i)).val y) y.2.2
    (by intros; rfl) (kerrShiftSpeed_pos hM) (kerrShiftSpeed_lt_one hM)
    (by intros; rfl)
    (fun i t r hpos => h.gradient_transport i
      (y := (t,r,y.2.2)) (by exact hy) hpos)
    (fun i r => sub_eq_zero.mpr (hinit i r y.2.2))
  refine Prod.ext rfl (Prod.ext (h.momentum_at hy ht) (funext fun i => ?_))
  exact sub_eq_zero.mp (hz i y.1 y.2.1 ht)

/-- On the positive-time angular neighborhood, the displacement of the
compatible first-order state satisfies the ambient scalar wave equation. -/
theorem KerrFutureRows.ambient_wave {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    (h : KerrFutureRows M hM s)
    (hinit : ∀ i (r : ℝ) (z : ℝ × ℝ × ℝ),
      (s.2.2 i).val (0,r,z) = ((s.1).act (kerrSpatialDir i)).val (0,r,z))
    {y : Ambient} (hy : y ∈ kerrAngularNeighborhood) (ht : 0 < y.1) :
    kerrAmbientWave M s.1 y = 0 := by
  let jet := kerrWaveJet M hM s.1
  have hLoc : waveStateAt s =ᶠ[𝓝 y] waveStateAt jet :=
    (eventually_futureInterior hy ht).mono fun w hw => h.eq_waveJet_at hinit hw.1 hw.2.le
  have hV : waveStateAt s y = waveStateAt jet y := hLoc.eq_of_nhds
  have hD (d : Dir) : waveStateDerivative s d y = waveStateDerivative jet d y := by
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => ?_))
    · exact act_eq_of_eventuallyEq (hLoc.mono fun w hw => congrArg (fun v : WaveState => v.2.1) hw) d
    · exact act_eq_of_eventuallyEq (hLoc.mono fun w hw => congrArg (fun v : WaveState => v.2.2 i) hw) d
  have hLower : kerrLowerRows M hM s y = kerrLowerRows M hM jet y :=
    congrArg (kerrLowerValues M hM y) hV
  have hRows := h y hy ht.le
  rw [hD .T,funext (fun i => hD (kerrSpatialDir i)),hLower] at hRows
  have he := congrArg (fun v : WaveState => v.2.1) ((kerrWaveJet_rows M hM s.1 y).symm.trans hRows)
  simp only at he
  linarith only [he]

end
end ExtremalKerr.Chart.Energy.Frame
