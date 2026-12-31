import ExtremalKerr.KerrFirstOrderData
import ExtremalKerr.SymmetricSystemEnergy
import Mathlib.LinearAlgebra.Pi

/-! The regular Kerr Cauchy system in stationary Cartesian matrix form. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open StationarySymmetricSystem
open scoped ContDiff

def stateCoordinates : WaveState ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (Fin.consLinearEquiv ℝ (fun _ : Fin 5 => ℝ)) |>.trans
    (Fin.consLinearEquiv ℝ (fun _ : Fin 6 => ℝ))

private def basisState (i : Fin 6) : WaveState := stateCoordinates.symm (Pi.single i 1)

private theorem stateExpansion (u : Fin 6 → ℝ) :
    (∑ i, u i • basisState i) = stateCoordinates.symm u := by
  simp only [basisState,← map_smul]
  rw [← map_sum]
  apply congrArg stateCoordinates.symm
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

private theorem pairingOfBasis (B : WaveState →ₗ[ℝ] WaveState →ₗ[ℝ] ℝ) (u v : Fin 6 → ℝ) :
    matrixPair (fun i j => B (basisState i) (basisState j)) u v =
      B (stateCoordinates.symm u) (stateCoordinates.symm v) := by
  rw [← stateExpansion u,← stateExpansion v]
  rw [LinearMap.map_sum₂]
  simp only [matrixPair,map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def gradientBilinear (p : WavePrincipal) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ p.gradientForm
    (by
      intro u v w
      unfold WavePrincipal.gradientForm
      simp only [Pi.add_apply]
      rw [← add_add_add_comm,← Finset.sum_add_distrib]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro a u v
      unfold WavePrincipal.gradientForm
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_add,Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro u v w
      unfold WavePrincipal.gradientForm
      simp only [Pi.add_apply, mul_add]
      rw [← add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro a u v
      unfold WavePrincipal.gradientForm
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [mul_add,Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring)

private def timeBilinear (p : WavePrincipal) : WaveState →ₗ[ℝ] WaveState →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ p.timeForm
    (by
      intro u v w
      change (u.1+v.1)*w.1+p.timeWeight*(u.2.1+v.2.1)*w.2.1+
        gradientBilinear p (u.2.2+v.2.2) w.2.2 = _
      rw [LinearMap.map_add₂]
      simp only [WavePrincipal.timeForm,gradientBilinear,LinearMap.mk₂_apply]
      ring)
    (by
      intro a u v
      change (a*u.1)*v.1+p.timeWeight*(a*u.2.1)*v.2.1+
        gradientBilinear p (a•u.2.2) v.2.2 = _
      rw [LinearMap.map_smul₂]
      simp only [WavePrincipal.timeForm,gradientBilinear,LinearMap.mk₂_apply]
      simp only [smul_eq_mul]
      ring)
    (by
      intro u v w
      change u.1*(v.1+w.1)+p.timeWeight*u.2.1*(v.2.1+w.2.1)+
        gradientBilinear p u.2.2 (v.2.2+w.2.2) = _
      rw [map_add]
      simp only [WavePrincipal.timeForm,gradientBilinear,LinearMap.mk₂_apply]
      ring)
    (by
      intro a u v
      change u.1*(a*v.1)+p.timeWeight*u.2.1*(a*v.2.1)+
        gradientBilinear p u.2.2 (a•v.2.2) = _
      rw [map_smul]
      simp only [WavePrincipal.timeForm,gradientBilinear,LinearMap.mk₂_apply]
      simp only [smul_eq_mul]
      ring)

private theorem gradientAction_eq_bilinear (p : WavePrincipal) (q : Fin 4 → ℝ) (i : Fin 4) :
    p.gradientAction q i = gradientBilinear p (Pi.single i 1) q := by
  change _ = p.gradientForm (Pi.single i 1) q
  rw [p.gradientForm_action]
  simp [Pi.single_apply]

private def spatialBilinear (p : WavePrincipal) (i : Fin 4) :
    WaveState →ₗ[ℝ] WaveState →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (p.spatialForm i)
    (by
      intro u v w
      change -(if i = 0 then p.drift else 0)*timeBilinear p (u+v) w -
        (u.2.1+v.2.1)*p.gradientAction w.2.2 i -
        w.2.1*p.gradientAction (u.2.2+v.2.2) i = _
      rw [LinearMap.map_add₂,gradientAction_eq_bilinear p (u.2.2+v.2.2),map_add]
      simp only [WavePrincipal.spatialForm,timeBilinear,LinearMap.mk₂_apply]
      simp only [gradientAction_eq_bilinear] 
      ring)
    (by
      intro a u v
      change -(if i = 0 then p.drift else 0)*timeBilinear p (a•u) v -
        (a*u.2.1)*p.gradientAction v.2.2 i -
        v.2.1*p.gradientAction (a•u.2.2) i = _
      rw [LinearMap.map_smul₂,gradientAction_eq_bilinear p (a•u.2.2),map_smul]
      simp only [WavePrincipal.spatialForm,timeBilinear,LinearMap.mk₂_apply]
      simp only [gradientAction_eq_bilinear,smul_eq_mul]
      ring)
    (by
      intro u v w
      rw [p.spatialForm_symm i u (v+w),p.spatialForm_symm i u v,p.spatialForm_symm i u w]
      change -(if i = 0 then p.drift else 0)*timeBilinear p (v+w) u -
        (v.2.1+w.2.1)*p.gradientAction u.2.2 i -
        u.2.1*p.gradientAction (v.2.2+w.2.2) i = _
      rw [LinearMap.map_add₂,gradientAction_eq_bilinear p (v.2.2+w.2.2),map_add]
      simp only [WavePrincipal.spatialForm,timeBilinear,LinearMap.mk₂_apply]
      simp only [gradientAction_eq_bilinear]
      ring)
    (by
      intro a u v
      rw [p.spatialForm_symm i u (a•v),p.spatialForm_symm i u v]
      change -(if i = 0 then p.drift else 0)*timeBilinear p (a•v) u -
        (a*v.2.1)*p.gradientAction u.2.2 i -
        u.2.1*p.gradientAction (a•v.2.2) i = _
      rw [LinearMap.map_smul₂,gradientAction_eq_bilinear p (a•v.2.2),map_smul]
      simp only [WavePrincipal.spatialForm,timeBilinear,LinearMap.mk₂_apply]
      simp only [gradientAction_eq_bilinear,smul_eq_mul]
      ring)

private theorem gradientBilinear_apply (p : WavePrincipal) (u v : Fin 4 → ℝ) :
    gradientBilinear p u v = p.gradientForm u v := rfl

private theorem timeBilinear_apply (p : WavePrincipal) (u v : WaveState) :
    timeBilinear p u v = p.timeForm u v := rfl

private theorem spatialBilinear_apply (p : WavePrincipal) (i : Fin 4) (u v : WaveState) :
    spatialBilinear p i u v = p.spatialForm i u v := rfl

private def rowBilinear (p : WavePrincipal) : WaveState →ₗ[ℝ] WaveState →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ p.pairRows
    (by
      intro u v w
      change (u.1+v.1)*w.1+(u.2.1+v.2.1)*w.2.1+gradientBilinear p (u.2.2+v.2.2) w.2.2 = _
      rw [LinearMap.map_add₂]
      simp only [WavePrincipal.pairRows,gradientBilinear_apply]
      ring)
    (by
      intro a u v
      change (a*u.1)*v.1+(a*u.2.1)*v.2.1+gradientBilinear p (a•u.2.2) v.2.2 = _
      rw [LinearMap.map_smul₂]
      simp only [WavePrincipal.pairRows,gradientBilinear_apply,smul_eq_mul]
      ring)
    (by
      intro u v w
      change u.1*(v.1+w.1)+u.2.1*(v.2.1+w.2.1)+gradientBilinear p u.2.2 (v.2.2+w.2.2) = _
      rw [map_add]
      simp only [WavePrincipal.pairRows,gradientBilinear_apply]
      ring)
    (by
      intro a u v
      change u.1*(a*v.1)+u.2.1*(a*v.2.1)+gradientBilinear p u.2.2 (a•v.2.2) = _
      rw [map_smul]
      simp only [WavePrincipal.pairRows,gradientBilinear_apply,smul_eq_mul]
      ring)

private theorem rowBilinear_apply (p : WavePrincipal) (u v : WaveState) :
    rowBilinear p u v = p.pairRows u v := rfl

private def lowerLinear (M : ℝ) (hM : 0 < M) (y : Ambient) : WaveState →ₗ[ℝ] WaveState where
  toFun := kerrLowerValues M hM y
  map_add' u v := by
    refine Prod.ext (by rfl) ?_
    apply Prod.ext
    · simp only [kerrLowerValues,Prod.fst_add,Prod.snd_add,Pi.add_apply]
      ring
    · funext i
      simp only [kerrLowerValues,Prod.snd_add,Pi.add_apply]
      ring
  map_smul' a u := by
    change kerrLowerValues M hM y (a*u.1,a*u.2.1,fun i => a*u.2.2 i) =
      (a*(kerrLowerValues M hM y u).1,a*(kerrLowerValues M hM y u).2.1,
        fun i => a*(kerrLowerValues M hM y u).2.2 i)
    simp only [kerrLowerValues,Prod.mk.injEq,true_and]
    exact ⟨by ring,funext fun _ => by ring⟩

private def lowerBilinear (M : ℝ) (hM : 0 < M) (y : Ambient) :
    WaveState →ₗ[ℝ] WaveState →ₗ[ℝ] ℝ :=
  ((rowBilinear (kerrWavePrincipal M y)).comp (lowerLinear M hM y)).flip

private theorem lowerBilinear_apply (M : ℝ) (hM : 0 < M) (y : Ambient) (u v : WaveState) :
    lowerBilinear M hM y u v = (kerrWavePrincipal M y).pairRows (kerrLowerValues M hM y v) u := rfl

/-- The four spatial Cartesian coordinates of the ambient problem. -/
abbrev WaveCoordinates := Fin 4 → ℝ

def waveEvent (t : ℝ) (x : WaveCoordinates) : Ambient :=
  (t,x 0,x 1,x 2,x 3)

def waveSpatial (y : Ambient) : WaveCoordinates := ![y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2]

def waveFrameComponents (i : Fin 4) (x : WaveCoordinates) : WaveCoordinates :=
  waveSpatial (vector (kerrSpatialDir i) (waveEvent 0 x))

theorem waveEvent_smooth (t : ℝ) : ContDiff ℝ ∞ (waveEvent t) :=
  contDiff_const.prodMk ((contDiff_apply ℝ ℝ (0 : Fin 4)).prodMk
    ((contDiff_apply ℝ ℝ (1 : Fin 4)).prodMk
      ((contDiff_apply ℝ ℝ (2 : Fin 4)).prodMk (contDiff_apply ℝ ℝ (3 : Fin 4)))))

private theorem waveFrameComponents_smooth (i a : Fin 4) :
    ContDiff ℝ ∞ (fun x => waveFrameComponents i x a) := by
  have hv := (vector_smooth (kerrSpatialDir i)).comp (waveEvent_smooth 0)
  fin_cases a
  · exact hv.snd.fst
  · exact hv.snd.snd.fst
  · exact hv.snd.snd.snd.fst
  · exact hv.snd.snd.snd.snd

private theorem timeForm_variable_smooth {M : ℝ} (hM : 0 < M) (u : WaveState)
    {v : Ambient → WaveState} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun y => (kerrWavePrincipal M y).timeForm (v y) u) := by
  have hv₀ := stateCoordinates.toLinearMap.toContinuousLinearMap.contDiff.comp hv
  have hv' (i : Fin 6) : ContDiff ℝ ∞ (fun y => stateCoordinates (v y) i) :=
    (contDiff_pi.mp hv₀) i
  have he (y : Ambient) : v y = ∑ i, stateCoordinates (v y) i • basisState i := by
    rw [stateExpansion,stateCoordinates.symm_apply_apply]
  have hp : (fun y => (kerrWavePrincipal M y).timeForm (v y) u) =
      fun y => ∑ i, stateCoordinates (v y) i*(kerrWavePrincipal M y).timeForm (basisState i) u := by
    funext y
    have hs := LinearMap.map_sum₂ (timeBilinear (kerrWavePrincipal M y)) Finset.univ
      (fun i => stateCoordinates (v y) i • basisState i) u
    rw [← he, timeBilinear_apply] at hs
    simpa only [LinearMap.map_smul₂,timeBilinear_apply,smul_eq_mul] using hs
  rw [hp]
  apply ContDiff.sum
  intro i _
  exact (hv' i).mul (kerrWaveTimeForm_smooth hM (basisState i) u)

private theorem lowerBilinear_smooth {M : ℝ} (hM : 0 < M) (u v : WaveState) :
    ContDiff ℝ ∞ (fun y => lowerBilinear M hM y u v) := by
  have hv := kerrLowerValues_smooth hM v
  have he (y : Ambient) : lowerBilinear M hM y u v =
      (kerrWavePrincipal M y).timeForm (kerrLowerValues M hM y v) u -
      ((kerrTimeWeight M y-1)*(kerrLowerValues M hM y v).2.1)*u.2.1 := by
    rw [lowerBilinear_apply]
    unfold WavePrincipal.pairRows WavePrincipal.timeForm
    change _ = _ - ((kerrWavePrincipal M y).timeWeight-1)*_*_
    ring
  simpa only [he] using (timeForm_variable_smooth hM u hv).sub
    ((((kerrTimeWeight_smooth M).sub contDiff_const).mul hv.snd.fst).mul contDiff_const)

/-- Stationary matrix coefficients obtained from the Kerr first-order
system. Each spatial matrix is a linear combination of the symmetric
frame matrices with the corresponding coordinate components. -/
def kerrCoordinateSystem (M : ℝ) (hM : 0 < M) :
    StationarySymmetricSystem WaveCoordinates (Fin 6) (Fin 4) where
  direction a := Pi.single a 1
  mass x i j := (kerrWavePrincipal M (waveEvent 0 x)).timeForm (basisState i) (basisState j)
  flux a x i j := ∑ d, waveFrameComponents d x a*
    (kerrWavePrincipal M (waveEvent 0 x)).spatialForm d (basisState i) (basisState j)
  lower x i j := lowerBilinear M hM (waveEvent 0 x) (basisState i) (basisState j)
  mass_symm x i j := (kerrWavePrincipal M (waveEvent 0 x)).timeForm_symm _ _
  flux_symm a x i j := Finset.sum_congr rfl fun d _ => by rw [WavePrincipal.spatialForm_symm]
  mass_pos x u hu := by
    change 0 < matrixPair (fun i j => timeBilinear (kerrWavePrincipal M (waveEvent 0 x))
      (basisState i) (basisState j)) u u
    rw [pairingOfBasis,timeBilinear_apply]
    exact (kerrWavePrincipal_hyperbolic hM (waveEvent 0 x)).1 _
      (fun he => hu (stateCoordinates.symm.injective (he.trans (map_zero _).symm)))
  mass_smooth i j := (kerrWaveTimeForm_smooth hM (basisState i) (basisState j)).comp
    (waveEvent_smooth 0)
  flux_smooth a i j := by
    apply ContDiff.sum
    intro d _
    exact (waveFrameComponents_smooth d a).mul
      ((kerrWaveSpatialForm_smooth hM d (basisState i) (basisState j)).comp (waveEvent_smooth 0))
  lower_smooth i j := (lowerBilinear_smooth hM (basisState i) (basisState j)).comp (waveEvent_smooth 0)

theorem kerrCoordinate_massPair {M : ℝ} (hM : 0 < M) (x : WaveCoordinates) (u v : Fin 6 → ℝ) :
    matrixPair ((kerrCoordinateSystem M hM).mass x) u v =
      (kerrWavePrincipal M (waveEvent 0 x)).timeForm (stateCoordinates.symm u) (stateCoordinates.symm v) :=
  pairingOfBasis (timeBilinear (kerrWavePrincipal M (waveEvent 0 x))) u v

theorem kerrCoordinate_lowerPair {M : ℝ} (hM : 0 < M) (x : WaveCoordinates) (u v : Fin 6 → ℝ) :
    matrixPair ((kerrCoordinateSystem M hM).lower x) u v =
      (kerrWavePrincipal M (waveEvent 0 x)).pairRows
        (kerrLowerValues M hM (waveEvent 0 x) (stateCoordinates.symm v)) (stateCoordinates.symm u) :=
  by
    change matrixPair (fun i j => lowerBilinear M hM (waveEvent 0 x) (basisState i) (basisState j)) u v = _
    rw [pairingOfBasis,lowerBilinear_apply]

theorem kerrCoordinate_fluxPair {M : ℝ} (hM : 0 < M) (x : WaveCoordinates) (a : Fin 4)
    (u v : Fin 6 → ℝ) :
    matrixPair ((kerrCoordinateSystem M hM).flux a x) u v =
      ∑ d, waveFrameComponents d x a*(kerrWavePrincipal M (waveEvent 0 x)).spatialForm d
        (stateCoordinates.symm u) (stateCoordinates.symm v) := by
  let B := ∑ d : Fin 4, waveFrameComponents d x a • spatialBilinear (kerrWavePrincipal M (waveEvent 0 x)) d
  have hB (p q : WaveState) : B p q =
      ∑ d, waveFrameComponents d x a*(kerrWavePrincipal M (waveEvent 0 x)).spatialForm d p q := by
    simp only [B,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,spatialBilinear_apply]
  have he : (kerrCoordinateSystem M hM).flux a x = fun i j => B (basisState i) (basisState j) := by
    funext i j
    exact (hB _ _).symm
  rw [he,pairingOfBasis,hB]

def spatialLift : WaveCoordinates →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap
    { toFun := waveEvent 0
      map_add' := by
        intro u v
        change (0,u 0+v 0,u 1+v 1,u 2+v 2,u 3+v 3) =
          (0+0,u 0+v 0,u 1+v 1,u 2+v 2,u 3+v 3)
        rw [zero_add]
      map_smul' := by
        intro a v
        change (0,a*v 0,a*v 1,a*v 2,a*v 3) = (a*0,a*v 0,a*v 1,a*v 2,a*v 3)
        rw [mul_zero] }

theorem waveEvent_hasFDerivAt (t : ℝ) (x : WaveCoordinates) :
    HasFDerivAt (waveEvent t) spatialLift x := by
  have he : (fun z => (t,0,0,0,0)+spatialLift z) = waveEvent t := by
    funext z
    change (t+0,0+z 0,0+z 1,0+z 2,0+z 3) = (t,z 0,z 1,z 2,z 3)
    simp only [add_zero,zero_add]
  rw [← he]
  exact spatialLift.hasFDerivAt.const_add (t,0,0,0,0)

private theorem coordinateExpansion (w : WaveCoordinates) :
    (∑ a, w a • Pi.single a (1:ℝ)) = w := by
  funext a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

theorem vector_eq_coordinate_sum (i : Fin 4) (t : ℝ) (x : WaveCoordinates) :
    vector (kerrSpatialDir i) (waveEvent t x) =
      ∑ a, waveFrameComponents i x a • spatialLift (Pi.single a 1) := by
  simp only [← map_smul,← map_sum,coordinateExpansion]
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · fin_cases j <;> rfl

private def waveStateGradient (s : SmoothWaveState) (y : Ambient) : Ambient →L[ℝ] WaveState :=
  (fderiv ℝ s.1.val y).prod
    ((fderiv ℝ s.2.1.val y).prod (ContinuousLinearMap.pi fun i => fderiv ℝ (s.2.2 i).val y))

private theorem waveStateGradient_hasFDerivAt (s : SmoothWaveState) (y : Ambient) :
    HasFDerivAt (waveStateAt s) (waveStateGradient s y) y :=
  (s.1.gradient y).prodMk ((s.2.1.gradient y).prodMk
    (hasFDerivAt_pi.mpr fun i => (s.2.2 i).gradient y))

private theorem waveStateGradient_frame (s : SmoothWaveState) (d : Dir) (y : Ambient) :
    waveStateGradient s y (vector d y) = waveStateDerivative s d y := rfl

def coordinateState (s : SmoothWaveState) (t : ℝ) (x : WaveCoordinates) : Fin 6 → ℝ :=
  stateCoordinates (waveStateAt s (waveEvent t x))

theorem coordinateState_smooth (s : SmoothWaveState) (t : ℝ) :
    ContDiff ℝ ∞ (coordinateState s t) := by
  have h : ContDiff ℝ ∞ (waveStateAt s) :=
    s.1.property.prodMk (s.2.1.property.prodMk (contDiff_pi.mpr fun i => (s.2.2 i).property))
  exact (stateCoordinates.toLinearMap.toContinuousLinearMap.contDiff.comp h).comp (waveEvent_smooth t)

private theorem coordinateState_time (s : SmoothWaveState) (t : ℝ) (x : WaveCoordinates) :
    stateCoordinates.symm (deriv (fun q => coordinateState s q x) t) =
      waveStateDerivative s .T (waveEvent t x) := by
  have hu := waveStateGradient_hasFDerivAt s (waveEvent t x)
  have hd := ambient_time_jet hu.differentiableAt
  rw [hu.fderiv,waveStateGradient_frame] at hd
  have h := stateCoordinates.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have h' : HasDerivAt (fun q => coordinateState s q x)
      (stateCoordinates (waveStateDerivative s .T (waveEvent t x))) t := h
  rw [h'.deriv,stateCoordinates.symm_apply_apply]

private theorem coordinateState_spatial (s : SmoothWaveState) (t : ℝ) (x : WaveCoordinates)
    (a : Fin 4) :
    stateCoordinates.symm (fun j => directional (Pi.single a 1)
        (fun z => coordinateState s t z j) x) =
      waveStateGradient s (waveEvent t x) (spatialLift (Pi.single a 1)) := by
  have h := (waveStateGradient_hasFDerivAt s (waveEvent t x)).comp x (waveEvent_hasFDerivAt t x)
  have h' := stateCoordinates.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp x h
  have hh (j : Fin 6) := (hasFDerivAt_pi'.mp h' j).fderiv
  have heq : (fun j => directional (Pi.single a 1) (fun z => coordinateState s t z j) x) =
      stateCoordinates (waveStateGradient s (waveEvent t x) (spatialLift (Pi.single a 1))) := by
    funext j
    change (fderiv ℝ (fun z => coordinateState s t z j) x) (Pi.single a 1) = _
    exact congrArg (fun L : WaveCoordinates →L[ℝ] ℝ => L (Pi.single a 1)) (hh j)
  rw [heq,stateCoordinates.symm_apply_apply]

private def zeroTime : Ambient →L[ℝ] Ambient :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))

private theorem shiftDerivative_stationary {M : ℝ} (hM : 0 < M) (d : Dir)
    (hd : d ≠ .T) (t : ℝ) (x : WaveCoordinates) :
    (fderiv ℝ (kerrShiftSpeed M) (waveEvent t x)) (vector d (waveEvent t x)) =
      (fderiv ℝ (kerrShiftSpeed M) (waveEvent 0 x)) (vector d (waveEvent 0 x)) := by
  have hg := (kerrShiftSpeed_smooth hM).differentiable (by simp)
  have hc := (hg (waveEvent 0 x)).hasFDerivAt.comp (waveEvent t x) zeroTime.hasFDerivAt
  have he : kerrShiftSpeed M ∘ zeroTime = kerrShiftSpeed M := rfl
  rw [he] at hc
  rw [hc.fderiv]
  change _ = _
  cases d
  · exact (hd rfl).elim
  all_goals rfl

private theorem kerrLowerValues_stationary {M : ℝ} (hM : 0 < M) (u : WaveState)
    (t : ℝ) (x : WaveCoordinates) :
    kerrLowerValues M hM (waveEvent t x) u = kerrLowerValues M hM (waveEvent 0 x) u := by
  refine Prod.ext (by rfl) (Prod.ext ?_ ?_)
  · unfold kerrLowerValues
    have h := shiftDerivative_stationary hM .R (by decide) t x
    change 2*M*(u.2.1+kerrShiftSpeed M (waveEvent 0 x)*u.2.2 0) +
        (2*(kerrEffectiveRadius M (waveEvent 0 x)-M) +
          kerrTimeWeight M (waveEvent 0 x)*kerrShiftSpeed M (waveEvent 0 x)*
            ((fderiv ℝ (kerrShiftSpeed M) (waveEvent t x)) (vector .R (waveEvent t x))))*u.2.2 0 =
      2*M*(u.2.1+kerrShiftSpeed M (waveEvent 0 x)*u.2.2 0) +
        (2*(kerrEffectiveRadius M (waveEvent 0 x)-M) +
          kerrTimeWeight M (waveEvent 0 x)*kerrShiftSpeed M (waveEvent 0 x)*
            ((fderiv ℝ (kerrShiftSpeed M) (waveEvent 0 x)) (vector .R (waveEvent 0 x))))*u.2.2 0
    rw [h]
  · funext i
    change (fderiv ℝ (kerrShiftSpeed M) (waveEvent t x))
        (vector (kerrSpatialDir i) (waveEvent t x))*u.2.2 0 =
      (fderiv ℝ (kerrShiftSpeed M) (waveEvent 0 x))
        (vector (kerrSpatialDir i) (waveEvent 0 x))*u.2.2 0
    rw [shiftDerivative_stationary hM _ (by fin_cases i <;> decide)]

private theorem kerrCoordinate_fluxSum {M : ℝ} (hM : 0 < M) (s : SmoothWaveState)
    (t : ℝ) (x : WaveCoordinates) (b : Fin 6 → ℝ) :
    (∑ a, matrixPair ((kerrCoordinateSystem M hM).flux a x) b
      (fun j => directional (Pi.single a 1) (fun z => coordinateState s t z j) x)) =
      ∑ d, (kerrWavePrincipal M (waveEvent t x)).spatialForm d
        (waveStateDerivative s (kerrSpatialDir d) (waveEvent t x)) (stateCoordinates.symm b) := by
  let y := waveEvent t x
  let p := kerrWavePrincipal M y
  simp only [kerrCoordinate_fluxPair,coordinateState_spatial]
  change (∑ a, ∑ d, waveFrameComponents d x a*p.spatialForm d (stateCoordinates.symm b)
      (waveStateGradient s y (spatialLift (Pi.single a 1)))) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← waveStateGradient_frame,vector_eq_coordinate_sum,map_sum,p.spatialForm_symm d]
  change _ = spatialBilinear p d (stateCoordinates.symm b)
    (∑ a, waveStateGradient s y (waveFrameComponents d x a • spatialLift (Pi.single a 1)))
  simp only [map_sum,map_smul,smul_eq_mul,spatialBilinear_apply]

/-- The strong coordinate equation and the symmetric first-order equation
agree at each ambient point. -/
theorem kerrCoordinate_firstOrder_at {M : ℝ} (hM : 0 < M) (s : SmoothWaveState)
    (t : ℝ) (x : WaveCoordinates) (b : Fin 6 → ℝ) :
      (matrixPair ((kerrCoordinateSystem M hM).mass x) b (deriv (fun q => coordinateState s q x) t) =
        (kerrCoordinateSystem M hM).spatialPair (fun _ => b) (coordinateState s t) x) ↔
      (let y := waveEvent t x
       let w := stateCoordinates.symm b
       let p := kerrWavePrincipal M y
       p.timeForm (waveStateDerivative s .T y) w +
         (∑ i, p.spatialForm i (waveStateDerivative s (kerrSpatialDir i) y) w) =
           p.pairRows (kerrLowerRows M hM s y) w) := by
  unfold spatialPair
  change (matrixPair ((kerrCoordinateSystem M hM).mass x) b (deriv (fun q => coordinateState s q x) t) =
    matrixPair ((kerrCoordinateSystem M hM).lower x) b (coordinateState s t x) -
    (∑ a, matrixPair ((kerrCoordinateSystem M hM).flux a x) b
      (fun j => directional (Pi.single a 1) (fun z => coordinateState s t z j) x))) ↔ _
  rw [kerrCoordinate_massPair,coordinateState_time,kerrCoordinate_lowerPair,kerrCoordinate_fluxSum]
  unfold coordinateState
  rw [stateCoordinates.symm_apply_apply]
  rw [← kerrLowerValues_stationary hM _ t]
  rw [WavePrincipal.timeForm_symm]
  exact eq_sub_iff_add_eq

/-- The stationary matrices represent the actual Kerr first-order
operator on any smooth state. This is the strong equation before testing
in a finite trial space. -/
theorem kerrCoordinate_iff_firstOrder {M : ℝ} (hM : 0 < M) (s : SmoothWaveState) :
    KerrFirstOrder M hM s ↔ ∀ t x (b : Fin 6 → ℝ),
      matrixPair ((kerrCoordinateSystem M hM).mass x) b (deriv (fun q => coordinateState s q x) t) =
        (kerrCoordinateSystem M hM).spatialPair (fun _ => b) (coordinateState s t) x := by
  unfold KerrFirstOrder
  constructor
  · intro h t x b
    exact (kerrCoordinate_firstOrder_at hM s t x b).mpr (h (waveEvent t x) (stateCoordinates.symm b))
  · intro h y w
    have hh := (kerrCoordinate_firstOrder_at hM s y.1 (waveSpatial y) (stateCoordinates w)).mp
      (h y.1 (waveSpatial y) (stateCoordinates w))
    dsimp only at hh
    rw [stateCoordinates.symm_apply_apply] at hh
    rcases y with ⟨t,r,x₁,x₂,x₃⟩
    exact hh

end
end ExtremalKerr.Chart.Energy.Frame
