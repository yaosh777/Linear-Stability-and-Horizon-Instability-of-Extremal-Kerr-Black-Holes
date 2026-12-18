import ExtremalKerr.KerrJointGreen

/-! Joint radial and parameter dependence of the separated endpoint states. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set

theorem kerrModeStates_spatial {M : ℝ} (hM : 0 < M) (m : ℝ) :
    let U := kerrModeParameters M m ×ˢ (univ : Set ℂ)
    ContinuousOn (fun q : (ℂ × ℂ) × ℂ => logStateAt (kerrModeHorizon (m := m) hM) q.2 q.1) U ∧
    ContinuousOn (fun q : (ℂ × ℂ) × ℂ => logStateAt (kerrModeInfinity (m := m) hM) q.2 q.1) U := by
  let U := kerrModeParameters M m ×ˢ (univ : Set ℂ)
  let ζ := fun q : (ℂ × ℂ) × ℂ => q.1.1
  let l := fun q : (ℂ × ℂ) × ℂ => radialSeparation M m q.1.1 q.1.2
  let H := fun q (hq : q ∈ U) => kerrModeHorizon hM q.1 hq.1
  let G := fun q (hq : q ∈ U) => kerrModeInfinity hM q.1 hq.1
  have hζ : Continuous ζ := continuous_fst.fst
  have hl : Continuous l := by unfold l radialSeparation; fun_prop
  obtain ⟨hH,hG⟩ := kerr_separated_ends_along_continuous hM hζ hl
    (fun q (hq : q ∈ U) => hq.1.1) (fun q hq => hq.1.2.1) (fun q hq => hq.1.2.2)
    H G continuous_snd.continuousOn
  refine ⟨hH.congr ?_,hG.congr ?_⟩
  · intro q hq
    have hq₁ := hq.1
    simp only [logStateAt,dite_eq_left hq,dite_eq_left hq₁,H]
  · intro q hq
    have hq₁ := hq.1
    simp only [logStateAt,dite_eq_left hq,dite_eq_left hq₁,G]

def kerrHorizonAxis {M : ℝ} (hM : 0 < M) (m : ℝ) (p : ℂ × ℂ) (y : ℝ) : State :=
  logStateAt (kerrModeHorizon (m := m) hM) (y:ℂ) p

def kerrInfinityAxis {M : ℝ} (hM : 0 < M) (m : ℝ) (p : ℂ × ℂ) (y : ℝ) : State :=
  logStateAt (kerrModeInfinity (m := m) hM) (y:ℂ) p

/-- Frequency, separation parameter, and radial position vary independently. -/
theorem kerrModeAxis_joint {M : ℝ} (hM : 0 < M) (m : ℝ) :
    let U := kerrModeParameters M m ×ˢ (univ : Set ℝ)
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ => kerrHorizonAxis hM m q.1 q.2) U ∧
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ => kerrInfinityAxis hM m q.1 q.2) U := by
  obtain ⟨hH,hG⟩ := kerrModeStates_spatial hM m
  have hMap : Continuous (fun q : (ℂ × ℂ) × ℝ => (q.1,(q.2:ℂ))) :=
    continuous_fst.prodMk (continuous_ofReal.comp continuous_snd)
  exact ⟨hH.comp hMap.continuousOn (fun _ hq => ⟨hq.1,mem_univ _⟩),
    hG.comp hMap.continuousOn (fun _ hq => ⟨hq.1,mem_univ _⟩)⟩

/-- Joint continuity of the radial Green kernel at both radial arguments. -/
theorem kerrModeGreen_joint_spatial {M : ℝ} (hM : 0 < M) (m : ℝ) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ × ℝ => kerrModeGreen hM m q.2.1 q.2.2 q.1)
      (kerrModeRegular hM m ×ˢ (univ : Set (ℝ × ℝ))) := by
  let U := kerrModeRegular hM m ×ˢ (univ : Set (ℝ × ℝ))
  obtain ⟨hH,hG⟩ := kerrModeAxis_joint hM m
  have hl : Continuous (fun q : (ℂ × ℂ) × ℝ × ℝ => (q.1,min q.2.1 q.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.min continuous_snd.snd)
  have hr : Continuous (fun q : (ℂ × ℂ) × ℝ × ℝ => (q.1,max q.2.1 q.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.max continuous_snd.snd)
  have hS : MapsTo Prod.fst U (kerrModeParameters M m) := fun _ hq => hq.1.1
  have hL := hH.fst.comp hl.continuousOn (fun q (hq : q ∈ U) => ⟨hS hq,mem_univ _⟩)
  have hR := hG.fst.comp hr.continuousOn (fun q (hq : q ∈ U) => ⟨hS hq,mem_univ _⟩)
  exact (hL.mul hR).div ((kerrModeWronskian_joint hM m).comp continuous_fst.continuousOn hS)
    (fun q (hq : q ∈ U) => hq.1.2)

def kerrModeAxisQ (M m : ℝ) (p : ℂ × ℂ) (y : ℝ) : ℂ :=
  kerrSeparatedQ M m p.1 (radialSeparation M m p.1 p.2) (y:ℂ)

theorem kerrModeAxisQ_sub (M m : ℝ) (ζ ν : ℂ) (y : ℝ) :
    kerrModeAxisQ M m (ζ,ν) y = kerrModeAxisQ M m (ζ,0) y-ν := by
  simp only [kerrModeAxisQ,kerrSeparatedQ,separatedQ,radialSeparation]
  ring

theorem kerrModeAxis_solves {M : ℝ} (hM : 0 < M) (m : ℝ)
    {p : ℂ × ℂ} (hp : p ∈ kerrModeParameters M m) :
    Solves (kerrModeAxisQ M m p) (fun y => (kerrHorizonAxis hM m p y).1) (fun y => (kerrHorizonAxis hM m p y).2) ∧
    Solves (kerrModeAxisQ M m p) (fun y => (kerrInfinityAxis hM m p y).1) (fun y => (kerrInfinityAxis hM m p y).2) := by
  have h := end_along_solves (kerrModeHorizon hM p hp).equation 0
  have g := end_along_solves (kerrModeInfinity hM p hp).equation 0
  unfold kerrModeAxisQ
  simpa only [kerrHorizonAxis,kerrInfinityAxis,logStateAt,dite_eq_left hp,line,
    ofReal_zero,zero_mul,Complex.exp_zero,one_mul,add_zero] using And.intro h g

theorem kerrModeAxis_wronskian {M : ℝ} (hM : 0 < M) (m : ℝ)
    {p : ℂ × ℂ} (hp : p ∈ kerrModeParameters M m) (y : ℝ) :
    wr (kerrHorizonAxis hM m p y).1 (kerrHorizonAxis hM m p y).2
      (kerrInfinityAxis hM m p y).1 (kerrInfinityAxis hM m p y).2 = kerrModeWronskian hM m p := by
  simpa only [kerrHorizonAxis,kerrInfinityAxis,kerrModeWronskian,parameterWronskian,logStateAt,dite_eq_left hp]
    using entire_wronskian (kerrModeHorizon hM p hp).equation (kerrModeInfinity hM p hp).equation y 0

end
end ExtremalKerr.Radial.Entire
