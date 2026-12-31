import ExtremalKerr.KerrRadialContinuation
import ExtremalKerr.KerrGalerkinSliceData

/-! Smooth future solutions for arbitrary localized geometric scalar data. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Set Matrix StationarySymmetricSystem
open scoped ContDiff BoundedContinuousFunction

private def smoothStateOfCoordinates (U : ℝ × WaveCoordinates → Fin 6 → ℝ)
    (hU : ∀ i, ContDiff ℝ ∞ (fun z => U z i)) : SmoothWaveState :=
  let V (y : Ambient) := stateCoordinates.symm (U (y.1,waveSpatial y))
  have hV : ContDiff ℝ ∞ V :=
    stateCoordinates.symm.toLinearMap.toContinuousLinearMap.contDiff.comp
      ((contDiff_pi.mpr hU).comp (contDiff_fst.prodMk waveSpatial_smooth))
  (⟨fun y => (V y).1,hV.fst⟩,⟨fun y => (V y).2.1,hV.snd.fst⟩,
    fun i => ⟨fun y => (V y).2.2 i,(contDiff_pi.mp hV.snd.snd) i⟩)

private theorem coordinateState_ofCoordinates (U : ℝ × WaveCoordinates → Fin 6 → ℝ)
    (hU : ∀ i, ContDiff ℝ ∞ (fun z => U z i)) (t : ℝ) (x : WaveCoordinates) :
    coordinateState (smoothStateOfCoordinates U hU) t x = U (t,x) := by
  change stateCoordinates (stateCoordinates.symm (U (t,waveSpatial (waveEvent t x)))) = _
  rw [waveSpatial_waveEvent,stateCoordinates.apply_symm_apply]

private theorem coordinateEquation_pair (c : StationarySymmetricSystem WaveCoordinates (Fin 6) (Fin 4))
    {u : WaveCoordinates → Fin 6 → ℝ} {v : Fin 6 → ℝ} {x : WaveCoordinates}
    (h : c.mass x *ᵥ v = c.unitMassSystem.normalizedSpatialAction u x) (b : Fin 6 → ℝ) :
    matrixPair (c.mass x) b v = c.spatialPair (fun _ => b) u x := by
  calc
    _ = ∑ i, b i*(c.mass x *ᵥ v) i := by
      simp only [matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
    _ = c.spatialPair (fun _ => b) u x := by
      simp only [h,unitMassSystem_normalizedSpatialAction,spatialPair,matrixPair,mul_sub,
        Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
      congr 1
      exact Finset.sum_comm

private theorem smoothStateOfCoordinates_futureRows {M : ℝ} (hM : 0 < M)
    (U : ℝ × WaveCoordinates → Fin 6 → ℝ) (hU : ∀ i, ContDiff ℝ ∞ (fun z => U z i))
    (hEq : ∀ t ≥ 0, ∀ x : WaveCoordinates, (∀ j : Fin 3, |x j.succ| ≤ 3/2) →
      (kerrCoordinateSystem M hM).mass x *ᵥ (fun i => deriv (fun q => U (q,x) i) t) =
        (kerrCoordinateSystem M hM).unitMassSystem.normalizedSpatialAction (fun z => U (t,z)) x) :
    KerrFutureRows M hM (smoothStateOfCoordinates U hU) := by
  intro y hy ht
  let s := smoothStateOfCoordinates U hU
  let x := waveSpatial y
  let p := kerrWavePrincipal M y
  have hy' : |y.2.2.1| < 3/2 ∧ |y.2.2.2.1| < 3/2 ∧ |y.2.2.2.2| < 3/2 := hy
  have hBox : ∀ j : Fin 3, |x j.succ| ≤ 3/2 := by
    intro j
    fin_cases j
    · exact hy'.1.le
    · exact hy'.2.1.le
    · exact hy'.2.2.le
  have hEvent : waveEvent y.1 x = y := by
    rcases y with ⟨t,r,b₁,b₂,b₃⟩
    rfl
  apply (p.pairRows_eq_iff (kerrWavePrincipal_radial_pos hM y) _ _).mp
  intro w
  rw [← p.principalForms_eq_rows]
  have hTest : matrixPair ((kerrCoordinateSystem M hM).mass x) (stateCoordinates w)
      (deriv (fun q => coordinateState s q x) y.1) =
      (kerrCoordinateSystem M hM).spatialPair (fun _ => stateCoordinates w) (coordinateState s y.1) x := by
    have hTime : (fun q => coordinateState s q x) = fun q => U (q,x) :=
      funext fun q => coordinateState_ofCoordinates U hU q x
    have hSpace : coordinateState s y.1 = fun z => U (y.1,z) :=
      funext (coordinateState_ofCoordinates U hU y.1)
    have hDiff (i : Fin 6) : DifferentiableAt ℝ (fun q => U (q,x) i) y.1 :=
      ((hU i).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) y.1
    rw [hTime,hSpace,deriv_pi hDiff]
    exact coordinateEquation_pair (kerrCoordinateSystem M hM) (hEq y.1 ht x hBox) (stateCoordinates w)
  have h := (kerrCoordinate_firstOrder_at hM s y.1 x (stateCoordinates w)).mp hTest
  dsimp only at h
  rw [hEvent,stateCoordinates.symm_apply_apply] at h
  exact h

/-- The real first-order problem admits a smooth solution for every compactly
supported pair of ambient initial traces. -/
theorem exists_kerrFutureRows_of_ambient_data {M : ℝ} (hM : 0 < M) (f g : Smooth Ambient)
    {K : Set WaveCoordinates} (hK : IsCompact K)
    (hf : ∀ x ∉ K, f.val (waveEvent 0 x) = 0)
    (hg : ∀ x ∉ K, g.val (waveEvent 0 x) = 0) :
    ∃ s : SmoothWaveState, KerrFutureRows M hM s ∧ KerrInitialData M hM s f g := by
  let d (i : Fin 6) (x : WaveCoordinates) := coordinateState (kerrInitialState M hM f g) 0 x i
  have hd (i : Fin 6) : ContDiff ℝ ∞ (d i) :=
    contDiff_pi.mp (coordinateState_smooth (kerrInitialState M hM f g) 0) i
  let S := ⋃ i, tsupport (d i)
  have hS : IsCompact S := isCompact_iUnion (kerrInitial_coordinate_support hM f g hK hf hg)
  have hzero (x : WaveCoordinates) (hx : x ∉ S) (i : Fin 6) : d i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩))
  let u₀ (i : Fin 6) : WaveCoordinates →ᵇ ℝ :=
    boundedCoefficient hS (hd i).continuous (fun x hx => hzero x hx i)
  obtain ⟨U,hU,hInit,hEq⟩ := exists_global_kerrCoordinate_state hM u₀ hd hS hzero
  let s := smoothStateOfCoordinates U hU
  refine ⟨s,smoothStateOfCoordinates_futureRows hM U hU hEq,?_⟩
  intro r z
  let x := waveSpatial (0,r,z)
  apply stateCoordinates.injective
  change coordinateState s 0 x = coordinateState (kerrInitialState M hM f g) 0 x
  rw [show coordinateState s 0 x = U (0,x) from coordinateState_ofCoordinates U hU 0 x]
  exact funext (hInit x)

end
end ExtremalKerr.Chart.Energy.Frame

namespace ExtremalKerr
noncomputable section
open Chart Chart.Energy.Frame

/-- A pair of smooth scalar Cauchy data on the closed Kerr slice, represented
by real and imaginary components and radially localized at radius `R`. -/
structure LocalizedScalarData (M R : ℝ) where
  fRe : kerrInitialSlice M → ℝ
  fIm : kerrInitialSlice M → ℝ
  gRe : kerrInitialSlice M → ℝ
  gIm : kerrInitialSlice M → ℝ
  smooth_fRe : SmoothOnKerrInitialSlice fRe
  smooth_fIm : SmoothOnKerrInitialSlice fIm
  smooth_gRe : SmoothOnKerrInitialSlice gRe
  smooth_gIm : SmoothOnKerrInitialSlice gIm
  localized : ∀ x : kerrInitialSlice M, R < x.val 0 →
    fRe x = 0 ∧ fIm x = 0 ∧ gRe x = 0 ∧ gIm x = 0

/-- The four real ambient initial traces represent the given intrinsic data. -/
def LocalizedScalarData.RepresentedBy {M R : ℝ} (d : LocalizedScalarData M R)
    (fRe fIm gRe gIm : Smooth Ambient) : Prop :=
  ∀ x : kerrInitialSlice M,
    fRe.val (waveEvent 0 x) = d.fRe x ∧ fIm.val (waveEvent 0 x) = d.fIm x ∧
    gRe.val (waveEvent 0 x) = d.gRe x ∧ gIm.val (waveEvent 0 x) = d.gIm x

/-- The future scalar Cauchy problem has a smooth solution for every
localized smooth geometric datum on the closed slice. -/
theorem LocalizedScalarData.exists_smooth_solution {M R : ℝ}
    (d : LocalizedScalarData M R) (hM : 0 < M) :
    ∃ (fRe fIm gRe gIm u v : Smooth Ambient), d.RepresentedBy fRe fIm gRe gIm ∧
      Solves M (fun r θ => Smooth.field fRe fIm 0 r θ)
        (fun r θ => Smooth.field gRe gIm 0 r θ) u v ∧
      Localized M R (fun r θ => Smooth.field fRe fIm 0 r θ)
        (fun r θ => Smooth.field gRe gIm 0 r θ) := by
  obtain ⟨fRe,gRe,KRe,hKRe,hfRe,hgRe,hRe⟩ := exists_kerrInitial_pair_extension
    d.fRe d.gRe d.smooth_fRe d.smooth_gRe
    (fun x hx => (d.localized x hx).1) (fun x hx => (d.localized x hx).2.2.1)
  obtain ⟨fIm,gIm,KIm,hKIm,hfIm,hgIm,hIm⟩ := exists_kerrInitial_pair_extension
    d.fIm d.gIm d.smooth_fIm d.smooth_gIm
    (fun x hx => (d.localized x hx).2.1) (fun x hx => (d.localized x hx).2.2.2)
  obtain ⟨sRe,hsRe,hdRe⟩ := exists_kerrFutureRows_of_ambient_data hM fRe gRe hKRe hfRe hgRe
  obtain ⟨sIm,hsIm,hdIm⟩ := exists_kerrFutureRows_of_ambient_data hM fIm gIm hKIm hfIm hgIm
  refine ⟨fRe,fIm,gRe,gIm,sRe.1,sIm.1,
    fun x => ⟨(hRe x).1,(hIm x).1,(hRe x).2,(hIm x).2⟩,
    Solves.of_kerrFutureRows hsRe hsIm hdRe hdIm,Localized.of_geometric_slice ?_⟩
  intro x hx
  rw [(hRe x).1,(hIm x).1,(hRe x).2,(hIm x).2]
  exact d.localized x hx

end
end ExtremalKerr
