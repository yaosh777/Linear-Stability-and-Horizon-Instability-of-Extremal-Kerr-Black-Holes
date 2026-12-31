import ExtremalKerr.GeometricReduction
import ExtremalKerr.CanonicalSwitch
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Recovering the time jets of a Kerr Cauchy solution from spatial derivatives of its data. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
attribute [local instance] positivePeriod

/-- The regular spatial frame on an ingoing time slice. -/
abbrev SpatialDir := {i : Dir // i ≠ .T}

abbrev SpatialWord := List SpatialDir

def sliceInterior (M : ℝ) : Set Point := Ioi M ×ˢ Ioo 0 π ×ˢ univ

/-- A radial or rotational derivative of a real function on the initial slice. -/
def spatialDerivative (i : SpatialDir) (f : Point → ℝ) (p : Point) : ℝ :=
  action i.val p.2.1 p.2.2 0
    (deriv (fun r => f (r,p.2)) p.1)
    (deriv (fun θ => f (p.1,θ,p.2.2)) p.2.1)
    (deriv (fun a => f (p.1,p.2.1,a)) p.2.2)

def spatialIterate (f : Point → ℝ) : SpatialWord → Point → ℝ
  | [] => f
  | i::l => spatialDerivative i (spatialIterate f l)

theorem spatialDerivative_congr {M : ℝ} {f g : Point → ℝ}
    (h : EqOn f g (sliceInterior M)) (i : SpatialDir) :
    EqOn (spatialDerivative i f) (spatialDerivative i g) (sliceInterior M) := by
  intro p hp
  have hr : (fun r => f (r,p.2)) =ᶠ[𝓝 p.1] (fun r => g (r,p.2)) := by
    filter_upwards [Ioi_mem_nhds (show M < p.1 from hp.1)] with r hr using h ⟨hr,hp.2⟩
  have hθ : (fun θ => f (p.1,θ,p.2.2)) =ᶠ[𝓝 p.2.1] (fun θ => g (p.1,θ,p.2.2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p.2.1 ∈ Ioo 0 π from hp.2.1)] with θ hθ using
      h ⟨hp.1,hθ,mem_univ _⟩
  have ha : (fun a => f (p.1,p.2.1,a)) =ᶠ[𝓝 p.2.2] (fun a => g (p.1,p.2.1,a)) :=
    Eventually.of_forall fun _ => h ⟨hp.1,hp.2.1,mem_univ _⟩
  simp only [spatialDerivative,hr.deriv_eq,hθ.deriv_eq,ha.deriv_eq]

theorem spatialIterate_congr {M : ℝ} {f g : Point → ℝ}
    (h : EqOn f g (sliceInterior M)) (l : SpatialWord) :
    EqOn (spatialIterate f l) (spatialIterate g l) (sliceInterior M) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact spatialDerivative_congr ih i

/-- Restrict a continuous identity in positive time to the initial slice. -/
theorem time_zero_eq {M : ℝ} {f g : Fn} (h : EqOn f g (exterior M))
    {p : Point} (hp : p ∈ sliceInterior M)
    (hf : Continuous (fun t => f (t,p))) (hg : Continuous (fun t => g (t,p))) :
    f (0,p) = g (0,p) := by
  have h' : EqOn (fun t => f (t,p)) (fun t => g (t,p)) (Ioi (0:ℝ)) :=
    fun t ht => h ⟨ht,hp⟩
  exact h'.closure hf hg (by simp [closure_Ioi])

private theorem continuous_frozen_val (U : Fields) (l : Word) (p : Point) :
    Continuous (fun t => val U l (t,p)) :=
  (U l).u.continuous.comp (continuous_id.prodMk continuous_const)

private theorem continuous_frozen_applied (S : Scalar) (i : Dir) (p : Point) :
    Continuous (fun t => applied i S (t,p)) := by
  have hw : Continuous (fun t => S.w (t,p)) := S.w.continuous.comp (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun t => S.v (t,p)) := S.v.continuous.comp (continuous_id.prodMk continuous_const)
  have hq : Continuous (fun t => S.q (t,p)) := S.q.continuous.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous (fun t => S.p (t,p)) := S.p.continuous.comp (continuous_id.prodMk continuous_const)
  cases i
  · exact hw
  · exact hv
  · exact (hq.const_mul (cos p.2.2)).sub (hp.const_mul (sin p.2.2*(cos p.2.1/sin p.2.1)))
  · exact (hq.const_mul (sin p.2.2)).add (hp.const_mul (cos p.2.2*(cos p.2.1/sin p.2.1)))
  · exact hp

theorem Tower.derivative_at_zero {M : ℝ} {U : Fields} (h : Tower M U)
    (i : Dir) (l : Word) {p : Point} (hp : p ∈ sliceInterior M) :
    val U (i::l) (0,p) = applied i (U l) (0,p) :=
  time_zero_eq (h.derivative i l) hp (continuous_frozen_val U _ _) (continuous_frozen_applied _ _ _)

theorem Tower.spatialDerivative_at_zero {M : ℝ} {U : Fields} (h : Tower M U)
    (i : SpatialDir) (l : Word) :
    EqOn (spatialDerivative i (fun p => val U l (0,p))) (fun p => val U (i.val::l) (0,p))
      (sliceInterior M) := by
  intro p hp
  have hj := h.jet l 0 le_rfl p.1 hp.1 p.2.1 hp.2.1 p.2.2
  change spatialDerivative i (fun y => val U l (0,y)) p = val U (i.val::l) (0,p)
  rw [h.derivative_at_zero i.val l hp]
  unfold spatialDerivative applied val
  simp only [hj.ur.deriv,hj.uθ.deriv,hj.ua.deriv]
  obtain ⟨j,hj⟩ := i
  cases j with
  | T => exact (hj rfl).elim
  | R | X | Y | Z => rfl

theorem Tower.spatialIterate_at_zero {M : ℝ} {U : Fields} (h : Tower M U)
    (s : SpatialWord) (l : Word) :
    EqOn (spatialIterate (fun p => val U l (0,p)) s)
      (fun p => val U (s.map Subtype.val ++ l) (0,p)) (sliceInterior M) := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons i s ih =>
    exact (spatialDerivative_congr ih i).trans (h.spatialDerivative_at_zero i (s.map Subtype.val ++ l))

theorem Tower.prefix_congr {M : ℝ} {U : Fields} (h : Tower M U)
    {l j : Word} (he : EqOn (val U l) (val U j) (exterior M)) (i : Dir) :
    EqOn (val U (i::l)) (val U (i::j)) (exterior M) :=
  (h.along i l).unique ((h.along i j).congr he (fun _ _ => rfl))

private theorem Tower.time_through_spatial {M : ℝ} {U : Fields} (h : Tower M U)
    (s : SpatialWord) (l : Word) :
    EqOn (val U (.T :: (s.map Subtype.val ++ l))) (val U (s.map Subtype.val ++ .T::l))
      (exterior M) := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons i s ih =>
    have he : EqOn (val U (.T::i.val::(s.map Subtype.val ++ l)))
        (val U (i.val::.T::(s.map Subtype.val ++ l))) (exterior M) :=
      fun x hx => (h.central i.val _ hx).1.symm
    exact he.trans (h.prefix_congr ih i.val)

/-- Each word can be ordered with all time derivatives applied first.
The reordered word depends only on the original list of directions. -/
theorem spatial_time_word (l : Word) :
    ∃ (s : SpatialWord) (k : ℕ), s.length+k = l.length ∧
      ∀ {M : ℝ} {U : Fields}, Tower M U →
        EqOn (val U l) (val U (s.map Subtype.val ++ List.replicate k .T)) (exterior M) := by
  induction l with
  | nil => exact ⟨[],0,rfl,fun _ _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨s,k,hlen,he⟩ := ih
    by_cases hi : i = .T
    · subst i
      refine ⟨s,k+1,by simp only [List.length_cons]; omega,fun h => ?_⟩
      exact (h.prefix_congr (he h) .T).trans (h.time_through_spatial s (List.replicate k .T))
    · refine ⟨⟨i,hi⟩::s,k,by simp only [List.length_cons]; omega,fun h => ?_⟩
      exact h.prefix_congr (he h) i

theorem Tower.time_word_operator_zero {M : ℝ} {U : Fields} (h : Tower M U)
    (hw : ∀ x ∈ exterior M, (U []).L M x = 0) (k : ℕ) :
    EqOn (op M U (List.replicate k .T)) (fun _ => 0) (exterior M) := by
  induction k with
  | zero => exact fun x hx => (h.operator [] hx).trans (hw x hx)
  | succ k ih =>
    rw [List.replicate_succ]
    exact (h.symmetry (List.replicate k .T)).1.unique
      ((along_const M .T 0).congr ih (fun _ _ => rfl))

private theorem continuous_frozen_op (M : ℝ) (U : Fields) (l : Word) (p : Point) :
    Continuous (fun t => op M U l (t,p)) := by
  let c := fun j : Word => continuous_frozen_val U j p
  have h₁ := ((c (.T::.T::l)).const_mul (-timeCoeff M p.1 p.2.1)).add
    ((c (.R::.T::l)).const_mul (4*M*p.1))
  have h₂ := (h₁.add ((c (.T::l)).const_mul (2*M))).add
    ((c (.R::.R::l)).const_mul (delta M p.1))
  have h₃ := (h₂.add ((c (.R::l)).const_mul (2*(p.1-M)))).add
    ((c (.R::.Z::l)).const_mul (2*M))
  exact h₃.add (((c (.X::.X::l)).add (c (.Y::.Y::l))).add (c (.Z::.Z::l)))

def sliceTrace (u : Smooth Ambient) (p : Point) : ℝ := u.val (embed (0,p))

/-- Spatial differentiation of a trace is independent of the ambient extension. -/
theorem spatialDerivative_trace (M : ℝ) (u : Smooth Ambient) (i : SpatialDir) :
    EqOn (spatialDerivative i (sliceTrace u)) (sliceTrace (u.act i.val)) (sliceInterior M) :=
  (u.tower M).spatialDerivative_at_zero i []

theorem spatialIterate_trace (M : ℝ) (u : Smooth Ambient) (s : SpatialWord) :
    EqOn (spatialIterate (sliceTrace u) s)
      (sliceTrace (u.iterate (s.map Subtype.val))) (sliceInterior M) := by
  change EqOn (spatialIterate (fun p => val u.fields [] (0,p)) s)
    (fun p => val u.fields (s.map Subtype.val) (0,p)) (sliceInterior M)
  simpa only [List.append_nil] using (u.tower M).spatialIterate_at_zero s []

private theorem Tower.slice_action_eq {M : ℝ} {U : Fields} (h : Tower M U)
    (i : SpatialDir) {l : Word} {v : Smooth Ambient}
    (hv : EqOn (fun p => val U l (0,p)) (sliceTrace v) (sliceInterior M)) :
    EqOn (fun p => val U (i.val::l) (0,p)) (sliceTrace (v.act i.val)) (sliceInterior M) :=
  ((h.spatialDerivative_at_zero i l).symm.trans (spatialDerivative_congr hv i)).trans
    (spatialDerivative_trace M v i)

private def radialDir : SpatialDir := ⟨.R,by decide⟩
private def xDir : SpatialDir := ⟨.X,by decide⟩
private def yDir : SpatialDir := ⟨.Y,by decide⟩
private def zDir : SpatialDir := ⟨.Z,by decide⟩

def smoothAdd (a b : Smooth Ambient) : Smooth Ambient :=
  ⟨fun y => a.val y+b.val y,a.property.add b.property⟩

def smoothMul (a b : Smooth Ambient) : Smooth Ambient :=
  ⟨fun y => a.val y*b.val y,a.property.mul b.property⟩

private def smoothConst (c : ℝ) : Smooth Ambient := ⟨fun _ => c,contDiff_const⟩

private def smoothRadius : Smooth Ambient := ⟨fun y => y.2.1,by fun_prop⟩

private def smoothDelta (M : ℝ) : Smooth Ambient := ⟨fun y => delta M y.2.1,by unfold delta; fun_prop⟩

/-- A global extension of the radial coefficient, bounded away from zero
and agreeing with the original radius on the full exterior. -/
def safeRadius (M r : ℝ) : ℝ := M/2+(r-M/2)*ramp (2*r/M)

theorem safeRadius_pos {M : ℝ} (hM : 0 < M) (r : ℝ) : 0 < safeRadius M r := by
  by_cases hr : r ≤ M/2
  · have h := ramp_off ((div_le_iff₀ hM).2 (by linarith : 2*r ≤ 1*M))
    rw [safeRadius,h,mul_zero,add_zero]
    positivity
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by linarith)
      (smoothTransition.nonneg _))

theorem safeRadius_eq {M r : ℝ} (hM : 0 < M) (hr : M ≤ r) : safeRadius M r = r := by
  rw [safeRadius,ramp_on ((le_div_iff₀ hM).2 (by linarith : 2*M ≤ 2*r)),mul_one]
  ring

theorem safeRadius_smooth (M : ℝ) : ContDiff ℝ ∞ (safeRadius M) := by
  unfold safeRadius ramp
  fun_prop

private def rhoAmbient (M : ℝ) (y : Ambient) : ℝ := safeRadius M y.2.1^2+M^2*y.2.2.2.2^2

private def timeAmbient (M : ℝ) (y : Ambient) : ℝ := rhoAmbient M y+2*M*safeRadius M y.2.1

private theorem rhoAmbient_smooth (M : ℝ) : ContDiff ℝ ∞ (rhoAmbient M) := by
  unfold rhoAmbient safeRadius ramp
  fun_prop

private theorem timeAmbient_smooth (M : ℝ) : ContDiff ℝ ∞ (timeAmbient M) := by
  unfold timeAmbient rhoAmbient safeRadius ramp
  fun_prop

private theorem rhoAmbient_pos {M : ℝ} (hM : 0 < M) (y : Ambient) : 0 < rhoAmbient M y :=
  add_pos_of_pos_of_nonneg (pow_pos (safeRadius_pos hM _) _) (by positivity)

private theorem timeAmbient_pos {M : ℝ} (hM : 0 < M) (y : Ambient) :
    0 < timeAmbient M y :=
  add_pos (rhoAmbient_pos hM y) (mul_pos (mul_pos two_pos hM) (safeRadius_pos hM _))

private theorem rhoAmbient_trace {M : ℝ} (hM : 0 < M) {p : Point} (hp : M ≤ p.1) :
    rhoAmbient M (embed (0,p)) = rho2 M p.1 p.2.1 := by
  change safeRadius M p.1^2+M^2*cos p.2.1^2 = _
  rw [safeRadius_eq hM hp,rho2]

private theorem timeAmbient_trace {M : ℝ} (hM : 0 < M) {p : Point} (hp : M ≤ p.1) :
    timeAmbient M (embed (0,p)) = timeCoeff M p.1 p.2.1 := by
  change rhoAmbient M (embed (0,p))+2*M*safeRadius M p.1 = _
  rw [rhoAmbient_trace hM hp,safeRadius_eq hM hp,timeCoeff]

private def inverseTime (M : ℝ) (hM : 0 < M) : Smooth Ambient :=
  ⟨fun y => (timeAmbient M y)⁻¹,(timeAmbient_smooth M).inv (fun y => (timeAmbient_pos hM y).ne')⟩

private def normalScale (M : ℝ) (hM : 0 < M) : Smooth Ambient :=
  ⟨fun y => √(rhoAmbient M y*timeAmbient M y),
    ((rhoAmbient_smooth M).mul (timeAmbient_smooth M)).sqrt
      (fun y => (mul_pos (rhoAmbient_pos hM y) (timeAmbient_pos hM y)).ne')⟩

/-- Real normal datum represented on the initial slice by a smooth extension. -/
def normalExtension (M : ℝ) (hM : 0 < M) (u : Smooth Ambient) : Smooth Ambient :=
  ⟨fun y => (timeAmbient M y*(u.act .T).val y-2*M*y.2.1*(u.act .R).val y)/(normalScale M hM).val y,
    (((timeAmbient_smooth M).mul (u.act .T).property).sub
      (((contDiff_const : ContDiff ℝ ∞ (fun _ : Ambient => 2*M)).mul smoothRadius.property).mul
        (u.act .R).property)).div (normalScale M hM).property
      (fun y => (Real.sqrt_pos.mpr (mul_pos (rhoAmbient_pos hM y) (timeAmbient_pos hM y))).ne')⟩

private def initialTime (M : ℝ) (hM : 0 < M) (f g : Smooth Ambient) : Smooth Ambient :=
  smoothMul (inverseTime M hM)
    (smoothAdd (smoothMul (normalScale M hM) g)
      (smoothMul (smoothMul (smoothConst (2*M)) smoothRadius) (f.act .R)))

private def nextTime (M : ℝ) (hM : 0 < M) (p q : Smooth Ambient) : Smooth Ambient :=
  smoothMul (inverseTime M hM)
    (smoothAdd
      (smoothAdd (smoothMul (smoothMul (smoothConst (4*M)) smoothRadius) (q.act .R))
        (smoothMul (smoothConst (2*M)) q))
      (smoothAdd
        (smoothAdd
          (smoothAdd (smoothMul (smoothDelta M) ((p.act .R).act .R))
            (smoothMul ⟨fun y => 2*(y.2.1-M),by fun_prop⟩ (p.act .R)))
          (smoothMul (smoothConst (2*M)) ((p.act .Z).act .R)))
        (smoothAdd (smoothAdd ((p.act .X).act .X) ((p.act .Y).act .Y)) ((p.act .Z).act .Z))))

/-- Recursive recovery of the time derivatives of the displacement from the Cauchy data. -/
def timeData (M : ℝ) (hM : 0 < M) (f g : Smooth Ambient) : ℕ → Smooth Ambient
  | 0 => f
  | 1 => initialTime M hM f g
  | k+2 => nextTime M hM (timeData M hM f g k) (timeData M hM f g (k+1))

private theorem initialTime_normalExtension {M : ℝ} (hM : 0 < M) (u : Smooth Ambient)
    {p : Point} :
    sliceTrace (initialTime M hM u (normalExtension M hM u)) p = sliceTrace (u.act .T) p := by
  let y := embed (0,p)
  have hA := timeAmbient_pos hM y
  have hn : (normalScale M hM).val y ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (rhoAmbient_pos hM y) hA)).ne'
  change (timeAmbient M y)⁻¹*((normalScale M hM).val y*
      ((timeAmbient M y*(u.act .T).val y-2*M*y.2.1*(u.act .R).val y)/(normalScale M hM).val y)+
    2*M*y.2.1*(u.act .R).val y) = (u.act .T).val y
  field_simp [hA.ne',hn]
  ring

private theorem Tower.nextTime_trace {M : ℝ} {U : Fields} (h : Tower M U) (hM : 0 < M)
    (hw : ∀ x ∈ exterior M, (U []).L M x = 0) {k : ℕ} {a b : Smooth Ambient}
    (ha : EqOn (fun p => val U (List.replicate k .T) (0,p)) (sliceTrace a) (sliceInterior M))
    (hb : EqOn (fun p => val U (List.replicate (k+1) .T) (0,p)) (sliceTrace b) (sliceInterior M)) :
    EqOn (fun p => val U (List.replicate (k+2) .T) (0,p))
      (sliceTrace (nextTime M hM a b)) (sliceInterior M) := by
  have hRT := h.slice_action_eq radialDir hb
  have hR := h.slice_action_eq radialDir ha
  have hRR := h.slice_action_eq radialDir hR
  have hRZ := h.slice_action_eq radialDir (h.slice_action_eq zDir ha)
  have hXX := h.slice_action_eq xDir (h.slice_action_eq xDir ha)
  have hYY := h.slice_action_eq yDir (h.slice_action_eq yDir ha)
  have hZZ := h.slice_action_eq zDir (h.slice_action_eq zDir ha)
  intro p hp
  have hOp := time_zero_eq (h.time_word_operator_zero hw k) hp
    (continuous_frozen_op M U _ p) continuous_const
  have hA := Chart.timeCoeff_pos hM hp.1.le p.2.1
  have hEq : val U (List.replicate (k+2) .T) (0,p) =
      (timeCoeff M p.1 p.2.1)⁻¹*
      ((4*M*p.1*sliceTrace (b.act .R) p+2*M*sliceTrace b p)+
        (((delta M p.1*sliceTrace ((a.act .R).act .R) p+
          2*(p.1-M)*sliceTrace (a.act .R) p)+2*M*sliceTrace ((a.act .Z).act .R) p)+
          (sliceTrace ((a.act .X).act .X) p+sliceTrace ((a.act .Y).act .Y) p+
            sliceTrace ((a.act .Z).act .Z) p))) := by
    have hEqOp : -(timeCoeff M p.1 p.2.1)*val U (List.replicate (k+2) .T) (0,p)+
        4*M*p.1*sliceTrace (b.act .R) p+2*M*sliceTrace b p+
        delta M p.1*sliceTrace ((a.act .R).act .R) p+2*(p.1-M)*sliceTrace (a.act .R) p+
        2*M*sliceTrace ((a.act .Z).act .R) p+
        (sliceTrace ((a.act .X).act .X) p+sliceTrace ((a.act .Y).act .Y) p+
          sliceTrace ((a.act .Z).act .Z) p) = 0 := by
      change op M U (List.replicate k .T) (0,p) = 0 at hOp
      simp only [op,lap] at hOp
      rw [List.replicate_succ] at hRT hb
      have h1 : val U (.R::.T::List.replicate k .T) (0,p) = sliceTrace (b.act .R) p := hRT hp
      have h2 : val U (.T::List.replicate k .T) (0,p) = sliceTrace b p := hb hp
      have h3 : val U (.R::.R::List.replicate k .T) (0,p) = sliceTrace ((a.act .R).act .R) p := hRR hp
      have h4 : val U (.R::List.replicate k .T) (0,p) = sliceTrace (a.act .R) p := hR hp
      have h5 : val U (.R::.Z::List.replicate k .T) (0,p) = sliceTrace ((a.act .Z).act .R) p := hRZ hp
      have h6 : val U (.X::.X::List.replicate k .T) (0,p) = sliceTrace ((a.act .X).act .X) p := hXX hp
      have h7 : val U (.Y::.Y::List.replicate k .T) (0,p) = sliceTrace ((a.act .Y).act .Y) p := hYY hp
      have h8 : val U (.Z::.Z::List.replicate k .T) (0,p) = sliceTrace ((a.act .Z).act .Z) p := hZZ hp
      rw [h1,h2,h3,h4,h5,h6,h7,h8] at hOp
      simpa only [List.replicate_succ] using hOp
    rw [mul_comm ((timeCoeff M p.1 p.2.1)⁻¹),← div_eq_mul_inv,eq_div_iff hA.ne']
    linarith only [hEqOp]
  change val U (List.replicate (k+2) .T) (0,p) = (timeAmbient M (embed (0,p)))⁻¹*_
  rw [hEq]
  rw [timeAmbient_trace hM hp.1.le]
  rfl

/-- The equation determines every pure time derivative on the initial slice. -/
theorem Smooth.timeData_trace (M : ℝ) (hM : 0 < M) (u : Smooth Ambient)
    (hw : ∀ x ∈ exterior M, (u.fields []).L M x = 0) (k : ℕ) :
    EqOn (fun p => val u.fields (List.replicate k .T) (0,p))
      (sliceTrace (timeData M hM u (normalExtension M hM u) k)) (sliceInterior M) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · exact fun _ _ => rfl
    · intro p _
      exact (initialTime_normalExtension hM u (p := p)).symm
    · exact (u.tower M).nextTime_trace hM hw (ih k (by omega)) (ih (k+1) (by omega))

/-- The mixed derivatives are generated by the spatial frame from the time jet. -/
theorem Smooth.mixedTimeData_trace (M : ℝ) (hM : 0 < M) (u : Smooth Ambient)
    (hw : ∀ x ∈ exterior M, (u.fields []).L M x = 0) (s : SpatialWord) (k : ℕ) :
    EqOn (fun p => val u.fields (s.map Subtype.val ++ List.replicate k .T) (0,p))
      (spatialIterate (sliceTrace (timeData M hM u (normalExtension M hM u) k)) s)
      (sliceInterior M) :=
  ((u.tower M).spatialIterate_at_zero s _).symm.trans
    (spatialIterate_congr (u.timeData_trace M hM hw k) s)



private theorem act_add (a b : Smooth Ambient) (i : Dir) :
    (smoothAdd a b).act i = smoothAdd (a.act i) (b.act i) := by
  apply Subtype.ext
  funext y
  change fderiv ℝ (a.val+b.val) y (vector i y) =
    fderiv ℝ a.val y (vector i y)+fderiv ℝ b.val y (vector i y)
  rw [((a.gradient y).add (b.gradient y)).fderiv]
  rfl

theorem act_mul (a b : Smooth Ambient) (i : Dir) :
    (smoothMul a b).act i = smoothAdd (smoothMul (a.act i) b) (smoothMul a (b.act i)) := by
  apply Subtype.ext
  funext y
  change fderiv ℝ (a.val*b.val) y (vector i y) =
    fderiv ℝ a.val y (vector i y)*b.val y+a.val y*fderiv ℝ b.val y (vector i y)
  rw [((a.gradient y).mul (b.gradient y)).fderiv]
  change a.val y*fderiv ℝ b.val y (vector i y)+b.val y*fderiv ℝ a.val y (vector i y) = _
  ring

/-- An operator of Cauchy order `n` can use `n` spatial derivatives of
the displacement and `n-1` spatial derivatives of the normal datum. -/
private inductive InitialOperator (n : ℕ) : (Smooth Ambient → Smooth Ambient → Smooth Ambient) → Prop
  | displacement (s : SpatialWord) (hs : s.length ≤ n) :
      InitialOperator n (fun f _ => f.iterate (s.map Subtype.val))
  | normal (s : SpatialWord) (hs : s.length+1 ≤ n) :
      InitialOperator n (fun _ g => g.iterate (s.map Subtype.val))
  | add {e d : Smooth Ambient → Smooth Ambient → Smooth Ambient} :
      InitialOperator n e → InitialOperator n d → InitialOperator n (fun f g => smoothAdd (e f g) (d f g))
  | coeff {e : Smooth Ambient → Smooth Ambient → Smooth Ambient} (a : Smooth Ambient) :
      InitialOperator n e → InitialOperator n (fun f g => smoothMul a (e f g))

private theorem InitialOperator.mono {m n : ℕ} {e : Smooth Ambient → Smooth Ambient → Smooth Ambient}
    (h : InitialOperator m e) (hmn : m ≤ n) : InitialOperator n e := by
  induction h with
  | displacement s hs => exact .displacement s (hs.trans hmn)
  | normal s hs => exact .normal s (hs.trans hmn)
  | add _ _ he hd => exact .add he hd
  | coeff a _ he => exact .coeff a he

private theorem InitialOperator.act {n : ℕ} {e : Smooth Ambient → Smooth Ambient → Smooth Ambient}
    (h : InitialOperator n e) (i : SpatialDir) :
    InitialOperator (n+1) (fun f g => (e f g).act i.val) := by
  induction h with
  | displacement s hs => exact .displacement (i::s) (Nat.succ_le_succ hs)
  | normal s hs => exact .normal (i::s) (by simpa only [List.length_cons] using Nat.succ_le_succ hs)
  | add _ _ he hd =>
    simp only [act_add]
    exact .add he hd
  | coeff a h he =>
    simp only [act_mul]
    exact .add (.coeff (a.act i.val) (h.mono (Nat.le_succ _))) (.coeff a he)

private theorem InitialOperator.iterate {n : ℕ} {e : Smooth Ambient → Smooth Ambient → Smooth Ambient}
    (h : InitialOperator n e) (s : SpatialWord) :
    InitialOperator (n+s.length) (fun f g => (e f g).iterate (s.map Subtype.val)) := by
  induction s with
  | nil => exact h
  | cons i s ih => exact ih.act i

private theorem timeData_order (M : ℝ) (hM : 0 < M) (k : ℕ) :
    InitialOperator k (fun f g => timeData M hM f g k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · exact .displacement [] (by simp)
    · exact .coeff _ (.add (.coeff _ (.normal [] (by simp)))
        (.coeff _ (.displacement [radialDir] (by simp))))
    · have hp := ih k (by omega)
      have hq := ih (k+1) (by omega)
      have hr := hp.act radialDir
      unfold timeData nextTime
      exact .coeff _ (.add
        (.add (.coeff _ (hq.act radialDir)) (.coeff _ (hq.mono (Nat.le_succ _))))
        (.add
          (.add
            (.add (.coeff _ (hr.act radialDir)) (.coeff _ (hr.mono (Nat.le_succ _))))
            (.coeff _ ((hp.act zDir).act radialDir)))
          (.add (.add (hp.act xDir |>.act xDir) (hp.act yDir |>.act yDir)) (hp.act zDir |>.act zDir))))

private def sliceBox (M R : ℝ) : Set Point := Icc M R ×ˢ Icc 0 π ×ˢ Icc 0 (2*π)

private theorem InitialOperator.control {n : ℕ} {e : Smooth Ambient → Smooth Ambient → Smooth Ambient}
    (h : InitialOperator n e) (M R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ (f g : Smooth Ambient) (p : Point), p ∈ sliceInterior M → p ∈ sliceBox M R →
      ∀ d ≥ (0:ℝ),
      (∀ s : SpatialWord, s.length ≤ n → |spatialIterate (sliceTrace f) s p| ≤ d) →
      (∀ s : SpatialWord, s.length+1 ≤ n → |spatialIterate (sliceTrace g) s p| ≤ d) →
      |sliceTrace (e f g) p| ≤ C*d := by
  induction h with
  | displacement s hs =>
    refine ⟨1,zero_le_one,fun f g p hp _ d _ hf _ => ?_⟩
    simpa only [one_mul,← spatialIterate_trace M f s hp] using hf s hs
  | normal s hs =>
    refine ⟨1,zero_le_one,fun f g p hp _ d _ _ hg => ?_⟩
    simpa only [one_mul,← spatialIterate_trace M g s hp] using hg s hs
  | add _ _ he hf =>
    obtain ⟨A,hA,hA'⟩ := he
    obtain ⟨B,hB,hB'⟩ := hf
    refine ⟨A+B,add_nonneg hA hB,fun f g p hp hc d hd hf hg => ?_⟩
    change |sliceTrace _ p+sliceTrace _ p| ≤ _
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hA' f g p hp hc d hd hf hg) (hB' f g p hp hc d hd hf hg))
  | coeff a _ ih =>
    obtain ⟨B,hB,hB'⟩ := ih
    have hcompact : IsCompact (sliceBox M R) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hac : Continuous (sliceTrace a) :=
      a.property.continuous.comp (embed_smooth.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨A,hA⟩ := hcompact.exists_bound_of_continuousOn hac.continuousOn
    refine ⟨max A 0*B,mul_nonneg (le_max_right _ _) hB,fun f g p hp hc d hd hf hg => ?_⟩
    change |sliceTrace a p*sliceTrace _ p| ≤ _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul ((Real.norm_eq_abs _ ▸ hA p hc).trans (le_max_left _ _))
      (hB' f g p hp hc d hd hf hg) (abs_nonneg _) (le_max_right _ _)

/-- An initial derivative of a given word is controlled by spatial Cauchy derivatives
with at most the order of the word on the displacement and one fewer on the normal datum. -/
theorem initial_word_control (M R : ℝ) (hM : 0 < M) (l : Word) :
    ∃ C ≥ (0:ℝ), ∀ u : Smooth Ambient, (∀ x ∈ exterior M, (u.fields []).L M x = 0) →
      ∀ p : Point, p ∈ sliceInterior M → p ∈ Icc M R ×ˢ Icc 0 π ×ˢ Icc 0 (2*π) →
      ∀ d ≥ (0:ℝ),
      (∀ s : SpatialWord, s.length ≤ l.length → |spatialIterate (sliceTrace u) s p| ≤ d) →
      (∀ s : SpatialWord, s.length+1 ≤ l.length →
        |spatialIterate (sliceTrace (normalExtension M hM u)) s p| ≤ d) →
      |val u.fields l (0,p)| ≤ C*d := by
  obtain ⟨s,k,hlen,hs⟩ := spatial_time_word l
  have hE := (timeData_order M hM k).iterate s
  have hlen' : k+s.length = l.length := (Nat.add_comm _ _).trans hlen
  rw [hlen'] at hE
  obtain ⟨C,hC,hC'⟩ := hE.control M R
  refine ⟨C,hC,fun u hw p hp hc d hd hf hg => ?_⟩
  have he := time_zero_eq (hs (u.tower M)) hp
    (continuous_frozen_val u.fields l p) (continuous_frozen_val u.fields _ p)
  have hm : val u.fields (s.map Subtype.val ++ List.replicate k .T) (0,p) =
      spatialIterate (sliceTrace (timeData M hM u (normalExtension M hM u) k)) s p :=
    u.mixedTimeData_trace M hM hw s k hp
  rw [he, hm, spatialIterate_trace M _ s hp]
  exact hC' u (normalExtension M hM u) p hp hc d hd hf hg

theorem normalExtension_pair {M : ℝ} (hM : 0 < M) (u v : Smooth Ambient)
    {p : Point} (hp : M ≤ p.1) :
    combine (sliceTrace (normalExtension M hM u) p) (sliceTrace (normalExtension M hM v) p) =
      Chart.normal M (Chart.lift (Smooth.field u v)) 0 p.1 p.2.1 p.2.2 := by
  have ht := (Smooth.dt u v 0 p.1 p.2.1 p.2.2).deriv
  have hr := (Smooth.drad u v 0 p.1 p.2.1 p.2.2).deriv
  change Chart.T (Chart.lift (Smooth.field u v)) 0 p.1 p.2.1 p.2.2 = _ at ht
  change Chart.R (Chart.lift (Smooth.field u v)) 0 p.1 p.2.1 p.2.2 = _ at hr
  rw [Chart.normal,ht,hr]
  change _ = ((_ : ℂ) * combine ((u.pull.atVec Smooth.eT).val (0,p)) ((v.pull.atVec Smooth.eT).val (0,p)) -
    2*M*p.1*combine ((u.pull.atVec Smooth.eR).val (0,p)) ((v.pull.atVec Smooth.eR).val (0,p))) / _
  rw [(u.tangents (0,p)).1,(v.tangents (0,p)).1,(u.tangents (0,p)).2.1,(v.tangents (0,p)).2.1]
  simp only [sliceTrace,normalExtension,normalScale]
  rw [rhoAmbient_trace hM hp,timeAmbient_trace hM hp]
  rw [show (embed (0,p)).2.1 = p.1 from rfl]
  simp only [Smooth.act,Chart.combine,div_eq_mul_inv,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_ofNat]
  ring

end
end ExtremalKerr.Chart.Energy.Frame

namespace ExtremalKerr
noncomputable section
open Set Chart.Energy.Frame
attribute [local instance] positivePeriod

/-- The two real components of the restriction of a geometric datum to the polar chart. -/
def datumRe (f : Datum) (p : Chart.Energy.Point) : ℝ := (f p.1 p.2.1 (p.2.2 : Azimuth)).re

def datumIm (f : Datum) (p : Chart.Energy.Point) : ℝ := (f p.1 p.2.1 (p.2.2 : Azimuth)).im

theorem Solves.positionTrace {M : ℝ} {f g : Datum} {u v : Smooth Ambient} (h : Solves M f g u v) :
    EqOn (sliceTrace u) (datumRe f) (sliceInterior M) ∧
    EqOn (sliceTrace v) (datumIm f) (sliceInterior M) := by
  constructor <;> intro p hp
  · have he := congrArg Complex.re ((h.initial p.1 hp.1 p.2.1 hp.2.1 p.2.2).1)
    simpa only [Smooth.values,Chart.combine_re,sliceTrace,datumRe] using he
  · have he := congrArg Complex.im ((h.initial p.1 hp.1 p.2.1 hp.2.1 p.2.2).1)
    simpa only [Smooth.values,Chart.combine_im,sliceTrace,datumIm] using he

theorem Solves.normalTrace {M : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (hM : 0 < M) :
    EqOn (sliceTrace (normalExtension M hM u)) (datumRe g) (sliceInterior M) ∧
    EqOn (sliceTrace (normalExtension M hM v)) (datumIm g) (sliceInterior M) := by
  have hpair : ∀ p ∈ sliceInterior M,
      Chart.combine (sliceTrace (normalExtension M hM u) p) (sliceTrace (normalExtension M hM v) p) =
        g p.1 p.2.1 (p.2.2 : Azimuth) := fun p hp =>
    (normalExtension_pair hM u v hp.1.le).trans (h.initial p.1 hp.1 p.2.1 hp.2.1 p.2.2).2
  constructor <;> intro p hp
  · simpa only [Chart.combine_re,datumRe] using congrArg Complex.re (hpair p hp)
  · simpa only [Chart.combine_im,datumIm] using congrArg Complex.im (hpair p hp)

/-- The initial frame derivatives of the real and imaginary parts are bounded
by the corresponding spatial derivatives of the geometric Cauchy data. -/
theorem initial_cauchy_word_control (M R : ℝ) (hM : 0 < M) (l : Word) :
    ∃ C ≥ (0:ℝ), ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      ∀ p : Chart.Energy.Point, p ∈ sliceInterior M → p ∈ Icc M R ×ˢ Icc 0 Real.pi ×ˢ Icc 0 (2*Real.pi) →
      ∀ d ≥ (0:ℝ),
      (∀ s : SpatialWord, s.length ≤ l.length →
        |spatialIterate (datumRe f) s p| ≤ d ∧ |spatialIterate (datumIm f) s p| ≤ d) →
      (∀ s : SpatialWord, s.length+1 ≤ l.length →
        |spatialIterate (datumRe g) s p| ≤ d ∧ |spatialIterate (datumIm g) s p| ≤ d) →
      |val u.fields l (0,p)| ≤ C*d ∧ |val v.fields l (0,p)| ≤ C*d := by
  obtain ⟨C,hC,hC'⟩ := initial_word_control M R hM l
  refine ⟨C,hC,fun {f g u v} h p hp hc d hd hf hg => ?_⟩
  have he := Smooth.classical_field u v M
  have hu : ∀ x ∈ exterior M, (u.fields []).L M x = 0 := fun x hx =>
    (he.equation h.classical.equation hx.1 hx.2.1 hx.2.2.1 x.2.2.2).1
  have hv : ∀ x ∈ exterior M, (v.fields []).L M x = 0 := fun x hx =>
    (he.equation h.classical.equation hx.1 hx.2.1 hx.2.2.1 x.2.2.2).2
  refine ⟨hC' u hu p hp hc d hd ?_ ?_,hC' v hv p hp hc d hd ?_ ?_⟩
  · intro s hs
    rw [spatialIterate_congr h.positionTrace.1 s hp]
    exact (hf s hs).1
  · intro s hs
    rw [spatialIterate_congr (h.normalTrace hM).1 s hp]
    exact (hg s hs).1
  · intro s hs
    rw [spatialIterate_congr h.positionTrace.2 s hp]
    exact (hf s hs).2
  · intro s hs
    rw [spatialIterate_congr (h.normalTrace hM).2 s hp]
    exact (hg s hs).2

end
end ExtremalKerr
