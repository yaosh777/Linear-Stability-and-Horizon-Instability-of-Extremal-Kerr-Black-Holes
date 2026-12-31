import ExtremalKerr.WaveSystemPrincipal
import ExtremalKerr.AmbientWaveCalculus
import ExtremalKerr.CauchyTimeJets

/-! Smooth, positive principal coefficients for the first-order extremal
Kerr scalar Cauchy system across the horizon. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set
open scoped ContDiff

/-- A positive radial coefficient on the ambient space. It agrees with
the radius throughout the exterior and the collar down to `M/2`. -/
def kerrEffectiveRadius (M : ℝ) (y : Ambient) : ℝ := safeRadius (M/2) y.2.1

def kerrRhoSq (M : ℝ) (y : Ambient) : ℝ :=
  kerrEffectiveRadius M y^2+M^2*y.2.2.2.2^2

def kerrTimeWeight (M : ℝ) (y : Ambient) : ℝ :=
  kerrRhoSq M y+2*M*kerrEffectiveRadius M y

def kerrShiftSpeed (M : ℝ) (y : Ambient) : ℝ :=
  2*M*kerrEffectiveRadius M y/kerrTimeWeight M y

/-- Scale from the geometric unit-normal derivative to the transport
momentum. -/
def kerrMomentumScale (M : ℝ) (y : Ambient) : ℝ :=
  √(kerrRhoSq M y*kerrTimeWeight M y)/kerrTimeWeight M y

theorem kerrEffectiveRadius_smooth (M : ℝ) : ContDiff ℝ ∞ (kerrEffectiveRadius M) :=
  (safeRadius_smooth (M/2)).comp (by fun_prop)

theorem kerrRhoSq_pos {M : ℝ} (hM : 0 < M) (y : Ambient) : 0 < kerrRhoSq M y :=
  add_pos_of_pos_of_nonneg (pow_pos (safeRadius_pos (half_pos hM) _) _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem kerrTimeWeight_pos {M : ℝ} (hM : 0 < M) (y : Ambient) : 0 < kerrTimeWeight M y :=
  add_pos (kerrRhoSq_pos hM y)
    (mul_pos (mul_pos two_pos hM) (safeRadius_pos (half_pos hM) _))

theorem kerrShiftSpeed_pos {M : ℝ} (hM : 0 < M) (y : Ambient) : 0 < kerrShiftSpeed M y :=
  div_pos (mul_pos (mul_pos two_pos hM) (safeRadius_pos (half_pos hM) _))
    (kerrTimeWeight_pos hM y)

theorem kerrShiftSpeed_lt_one {M : ℝ} (hM : 0 < M) (y : Ambient) : kerrShiftSpeed M y < 1 := by
  apply (div_lt_one (kerrTimeWeight_pos hM y)).mpr
  exact lt_add_of_pos_left _ (kerrRhoSq_pos hM y)

private theorem rhoSq_smooth (M : ℝ) : ContDiff ℝ ∞ (kerrRhoSq M) := by
  unfold kerrRhoSq
  exact ((kerrEffectiveRadius_smooth M).pow 2).add (by fun_prop)

theorem kerrTimeWeight_smooth (M : ℝ) : ContDiff ℝ ∞ (kerrTimeWeight M) :=
  (rhoSq_smooth M).add (contDiff_const.mul (kerrEffectiveRadius_smooth M))

theorem kerrShiftSpeed_smooth {M : ℝ} (hM : 0 < M) : ContDiff ℝ ∞ (kerrShiftSpeed M) :=
  (contDiff_const.mul (kerrEffectiveRadius_smooth M)).div (kerrTimeWeight_smooth M)
    (fun y => (kerrTimeWeight_pos hM y).ne')

theorem kerrMomentumScale_pos {M : ℝ} (hM : 0 < M) (y : Ambient) :
    0 < kerrMomentumScale M y :=
  div_pos (Real.sqrt_pos.mpr (mul_pos (kerrRhoSq_pos hM y) (kerrTimeWeight_pos hM y)))
    (kerrTimeWeight_pos hM y)

theorem kerrMomentumScale_smooth {M : ℝ} (hM : 0 < M) : ContDiff ℝ ∞ (kerrMomentumScale M) :=
  (((rhoSq_smooth M).mul (kerrTimeWeight_smooth M)).sqrt
    (fun y => (mul_pos (kerrRhoSq_pos hM y) (kerrTimeWeight_pos hM y)).ne')).div
      (kerrTimeWeight_smooth M) (fun y => (kerrTimeWeight_pos hM y).ne')

/-- The angular coefficient is written using the tangent projection of
the axial generator. The square-completed radial weight stays positive
where the radial coefficient of the unmodified second-order equation vanishes. -/
def kerrWavePrincipal (M : ℝ) (y : Ambient) : WavePrincipal where
  timeWeight := kerrTimeWeight M y
  drift := kerrShiftSpeed M y
  radialWeight := kerrRhoSq M y^2/kerrTimeWeight M y
  angularShift := ![-M*y.2.2.2.2*y.2.2.2.1,M*y.2.2.2.2*y.2.2.1,
    M*(1-y.2.2.2.2^2)]

theorem kerrWavePrincipal_radial_pos {M : ℝ} (hM : 0 < M) (y : Ambient) :
    0 < (kerrWavePrincipal M y).radialWeight :=
  div_pos (pow_pos (kerrRhoSq_pos hM y) _) (kerrTimeWeight_pos hM y)

/-- The positive time coefficient and the symmetric spatial coefficients
hold on the whole ambient space, including at the physical horizon. -/
theorem kerrWavePrincipal_hyperbolic {M : ℝ} (hM : 0 < M) (y : Ambient) :
    (∀ u : WaveState, u ≠ 0 → 0 < (kerrWavePrincipal M y).timeForm u u) ∧
    (∀ i u v, (kerrWavePrincipal M y).spatialForm i u v =
      (kerrWavePrincipal M y).spatialForm i v u) :=
  ⟨fun _ hu => (kerrWavePrincipal M y).timeForm_pos (kerrTimeWeight_pos hM y)
    (kerrWavePrincipal_radial_pos hM y) hu,
    fun i u v => (kerrWavePrincipal M y).spatialForm_symm i u v⟩

private theorem radialWeight_smooth {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ ∞ (fun y => (kerrWavePrincipal M y).radialWeight) :=
  ((rhoSq_smooth M).pow 2).div (kerrTimeWeight_smooth M) (fun y => (kerrTimeWeight_pos hM y).ne')

private theorem angularShift_smooth (M : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ (fun y => (kerrWavePrincipal M y).angularShift j) := by
  fin_cases j
  · change ContDiff ℝ ∞ (fun y : Ambient => -M*y.2.2.2.2*y.2.2.2.1)
    fun_prop
  · change ContDiff ℝ ∞ (fun y : Ambient => M*y.2.2.2.2*y.2.2.1)
    fun_prop
  · change ContDiff ℝ ∞ (fun y : Ambient => M*(1-y.2.2.2.2^2))
    fun_prop

theorem kerrWaveTimeForm_smooth {M : ℝ} (hM : 0 < M) (u v : WaveState) :
    ContDiff ℝ ∞ (fun y => (kerrWavePrincipal M y).timeForm u v) := by
  unfold WavePrincipal.timeForm WavePrincipal.gradientForm
  have hA : ContDiff ℝ ∞ (fun y => (kerrWavePrincipal M y).timeWeight*u.2.1*v.2.1) :=
    ((kerrTimeWeight_smooth M).mul contDiff_const).mul contDiff_const
  have hD : ContDiff ℝ ∞ (fun y => (kerrWavePrincipal M y).radialWeight*u.2.2 0*v.2.2 0) :=
    ((radialWeight_smooth hM).mul contDiff_const).mul contDiff_const
  apply (contDiff_const.add hA).add (hD.add ?_)
  apply ContDiff.sum
  intro j _
  exact (contDiff_const.add ((angularShift_smooth M j).mul contDiff_const)).mul
    (contDiff_const.add ((angularShift_smooth M j).mul contDiff_const))

private theorem gradientAction_smooth {M : ℝ} (hM : 0 < M) (q : Fin 4 → ℝ) (i : Fin 4) :
    ContDiff ℝ ∞ (fun y => (kerrWavePrincipal M y).gradientAction q i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [WavePrincipal.gradientAction,Fin.cases_zero]
    apply ((radialWeight_smooth hM).mul contDiff_const).add
    apply ContDiff.sum
    intro j _
    exact (angularShift_smooth M j).mul
      (contDiff_const.add ((angularShift_smooth M j).mul contDiff_const))
  · simp only [WavePrincipal.gradientAction,Fin.cases_succ]
    exact contDiff_const.add ((angularShift_smooth M j).mul contDiff_const)

theorem kerrWaveSpatialForm_smooth {M : ℝ} (hM : 0 < M) (i : Fin 4) (u v : WaveState) :
    ContDiff ℝ ∞ (fun y => (kerrWavePrincipal M y).spatialForm i u v) := by
  have h : ContDiff ℝ ∞ (fun y => -(if i = 0 then (kerrWavePrincipal M y).drift else 0)) := by
    by_cases hi : i = 0
    · simpa [hi,kerrWavePrincipal] using (kerrShiftSpeed_smooth hM).neg
    · simpa [hi] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Ambient => (0:ℝ)))
  exact ((h.mul (kerrWaveTimeForm_smooth hM u v)).sub
    (contDiff_const.mul (gradientAction_smooth hM v.2.2 i))).sub
      (contDiff_const.mul (gradientAction_smooth hM u.2.2 i))

/-- Enumerate the rotational frame directions. -/
def kerrRotationDir (j : Fin 3) : Dir := ![.X,.Y,.Z] j

/-- The spatial system uses the radial direction followed by the rotations. -/
def kerrSpatialDir : Fin 4 → Dir := Fin.cases .R kerrRotationDir

theorem kerrSpatialDir_zero : kerrSpatialDir 0 = .R := rfl

theorem kerrSpatialDir_succ (j : Fin 3) : kerrSpatialDir j.succ = kerrRotationDir j := rfl

private theorem shifted_rotation_vector (M : ℝ) (y : Ambient) :
    (∑ j, (kerrWavePrincipal M y).angularShift j•vector (kerrRotationDir j) y) =
      M•vector .Z y := by
  rcases y with ⟨t,r,x,y,z⟩
  simp only [Fin.sum_univ_three]
  change (-M*z*y) • (0,0,z,0,-x) + (M*z*x) • (0,0,0,z,-y) +
    (M*(1-z^2)) • (0,0,-y,x,0) = M • (0,0,-y,x,0)
  simp [Prod.smul_mk,Prod.mk_add_mk]
  repeat' apply And.intro
  all_goals first | trivial | ring

theorem shifted_rotation (M : ℝ) (u : Smooth Ambient) (y : Ambient) :
    (∑ j, (kerrWavePrincipal M y).angularShift j*(u.act (kerrRotationDir j)).val y) =
      M*(u.act .Z).val y := by
  change (∑ j, (kerrWavePrincipal M y).angularShift j*(fderiv ℝ u.val y) (vector (kerrRotationDir j) y)) =
    M*(fderiv ℝ u.val y) (vector .Z y)
  simpa only [map_sum,map_smul,smul_eq_mul] using
    congrArg (fderiv ℝ u.val y) (shifted_rotation_vector M y)

private theorem angularShift_normSq (M : ℝ) (y : Ambient)
    (hy : y.2.2.1^2+y.2.2.2.1^2+y.2.2.2.2^2 = 1) :
    (∑ j, ((kerrWavePrincipal M y).angularShift j)^2) =
      M^2*(1-y.2.2.2.2^2) := by
  rw [Fin.sum_univ_three]
  change (-M*y.2.2.2.2*y.2.2.2.1)^2+(M*y.2.2.2.2*y.2.2.1)^2+
    (M*(1-y.2.2.2.2^2))^2 = _
  linear_combination (M^2*y.2.2.2.2^2)*hy

theorem kerrEffectiveRadius_embed {M : ℝ} (hM : 0 < M) {x : Event}
    (hx : M/2 ≤ x.2.1) : kerrEffectiveRadius M (embed x) = x.2.1 :=
  safeRadius_eq (half_pos hM) hx

theorem kerrTimeWeight_embed {M : ℝ} (hM : 0 < M) {x : Event}
    (hx : M/2 ≤ x.2.1) : kerrTimeWeight M (embed x) = timeCoeff M x.2.1 x.2.2.1 := by
  unfold kerrTimeWeight kerrRhoSq
  rw [kerrEffectiveRadius_embed hM hx]
  rfl

theorem kerrMomentumScale_embed {M : ℝ} (hM : 0 < M) {x : Event}
    (hx : M/2 ≤ x.2.1) :
    kerrMomentumScale M (embed x) =
      √(rho2 M x.2.1 x.2.2.1*timeCoeff M x.2.1 x.2.2.1)/timeCoeff M x.2.1 x.2.2.1 := by
  unfold kerrMomentumScale kerrRhoSq
  rw [kerrEffectiveRadius_embed hM hx,kerrTimeWeight_embed hM hx]
  rfl

private theorem embed_unit (x : Event) :
    (embed x).2.2.1^2+(embed x).2.2.2.1^2+(embed x).2.2.2.2^2 = 1 := by
  simp only [embed]
  calc
    _ = sin x.2.2.1^2*(sin x.2.2.2^2+cos x.2.2.2^2)+cos x.2.2.1^2 := by ring
    _ = _ := by rw [sin_sq_add_cos_sq,mul_one,sin_sq_add_cos_sq]

theorem kerrPrincipal_rr_embed {M : ℝ} (hM : 0 < M) {x : Event} (hx : M/2 ≤ x.2.1) :
    let y := embed x
    let p := kerrWavePrincipal M y
    p.radialWeight+(∑ j, (p.angularShift j)^2)-p.timeWeight*p.drift^2 = delta M x.2.1 := by
  dsimp only
  rw [angularShift_normSq M _ (embed_unit x)]
  have hA := (kerrTimeWeight_pos hM (embed x)).ne'
  change kerrRhoSq M (embed x)^2/kerrTimeWeight M (embed x)+
      M^2*(1-(embed x).2.2.2.2^2)-
      kerrTimeWeight M (embed x)*(2*M*kerrEffectiveRadius M (embed x)/kerrTimeWeight M (embed x))^2 = _
  unfold kerrTimeWeight at hA ⊢
  field_simp [hA]
  unfold kerrRhoSq
  rw [kerrEffectiveRadius_embed hM hx]
  rw [delta]
  ring

end
end ExtremalKerr.Chart.Energy.Frame
