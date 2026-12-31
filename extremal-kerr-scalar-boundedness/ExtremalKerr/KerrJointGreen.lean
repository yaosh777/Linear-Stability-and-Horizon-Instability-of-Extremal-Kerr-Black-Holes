import ExtremalKerr.KerrGreenBoundary

/-! The separated radial Green kernel as a function of frequency and angular parameter. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Metric Filter
open scoped Topology

/-- The separation constant in the radial equation for the angular eigenvalue \(\nu\). -/
def radialSeparation (M m : ℝ) (ζ ν : ℂ) : ℂ := ν+(M:ℂ)^2*ζ^2-2*M*m*ζ

/-- Closed upper-half-plane parameters away from the two radial thresholds. -/
def kerrModeParameters (M m : ℝ) : Set (ℂ × ℂ) :=
  {p | 0 ≤ p.1.im ∧ p.1 ≠ 0 ∧ kappa M m p.1 ≠ 0}

theorem kerrModeParameters_of_pos_im {M m : ℝ} (hM : 0 < M) {p : ℂ × ℂ}
    (hIm : 0 < p.1.im) : p ∈ kerrModeParameters M m := by
  have hk : 0 < (kappa M m p.1).im := by
    rw [kappa_im]
    exact mul_pos (by positivity) hIm
  refine ⟨hIm.le,?_,?_⟩
  · intro he
    rw [he,zero_im] at hIm
    exact (lt_irrefl 0) hIm
  · intro he
    rw [he,zero_im] at hk
    exact (lt_irrefl 0) hk

/-- A vertical approach from the open upper half-plane stays in the
admissible parameter set and tends to its base pair. -/
theorem kerrModeParameters_vertical_tendsto {M m : ℝ} (hM : 0 < M)
    {p : ℂ × ℂ} (hp : p ∈ kerrModeParameters M m) :
    Tendsto (fun t : ℝ => (p.1+I*(t:ℂ),p.2)) (𝓝[>] 0) (𝓝[kerrModeParameters M m] p) := by
  let e := fun t : ℝ => (p.1+I*(t:ℂ),p.2)
  have he : Continuous e := by unfold e; fun_prop
  have hBase : e 0 = p := by simp [e]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · change Tendsto e (𝓝[>] 0) (𝓝 p)
    have hT : Tendsto e (𝓝[>] 0) (𝓝 (e 0)) := he.continuousAt.continuousWithinAt
    rwa [hBase] at hT
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    apply kerrModeParameters_of_pos_im hM
    change 0 < (p.1+I*(t:ℂ)).im
    rw [add_im,mul_im,I_re,ofReal_im,I_im,ofReal_re,zero_mul,one_mul,zero_add]
    exact add_pos_of_nonneg_of_pos hp.1 ht₀

def kerrModeHorizon {M m : ℝ} (hM : 0 < M) (p : ℂ × ℂ) (hp : p ∈ kerrModeParameters M m) :
    SeparatedHorizonEnd M m p.1 (radialSeparation M m p.1 p.2) :=
  Classical.choice (kerr_separated_ends_closed hM hp.1 hp.2.1 hp.2.2 _).1

def kerrModeInfinity {M m : ℝ} (hM : 0 < M) (p : ℂ × ℂ) (hp : p ∈ kerrModeParameters M m) :
    SeparatedInfinityEnd M m p.1 (radialSeparation M m p.1 p.2) :=
  Classical.choice (kerr_separated_ends_closed hM hp.1 hp.2.1 hp.2.2 _).2

def kerrModeWronskian {M : ℝ} (hM : 0 < M) (m : ℝ) : ℂ × ℂ → ℂ :=
  parameterWronskian (logStateAt (kerrModeHorizon (m := m) hM) 0)
    (logStateAt (kerrModeInfinity (m := m) hM) 0)

def kerrModeRegular {M : ℝ} (hM : 0 < M) (m : ℝ) : Set (ℂ × ℂ) :=
  {p ∈ kerrModeParameters M m | kerrModeWronskian hM m p ≠ 0}

def kerrModeGreen {M : ℝ} (hM : 0 < M) (m y x : ℝ) (p : ℂ × ℂ) : ℂ :=
  greenKernel (fun z => (logStateAt (kerrModeHorizon (m := m) hM) z p).1)
    (fun z => (logStateAt (kerrModeInfinity (m := m) hM) z p).1) (kerrModeWronskian hM m p) y x

theorem kerrModeStates_joint {M : ℝ} (hM : 0 < M) (m : ℝ) (Y : ℂ) :
    ContinuousOn (logStateAt (kerrModeHorizon (m := m) hM) Y) (kerrModeParameters M m) ∧
    ContinuousOn (logStateAt (kerrModeInfinity (m := m) hM) Y) (kerrModeParameters M m) := by
  have hSep : Continuous (fun p : ℂ × ℂ => radialSeparation M m p.1 p.2) := by
    unfold radialSeparation
    fun_prop
  exact kerr_separated_ends_continuous hM continuous_fst hSep
    (fun _ hp => hp.1) (fun _ hp => hp.2.1) (fun _ hp => hp.2.2)
    (kerrModeHorizon hM) (kerrModeInfinity hM) Y

theorem kerrModeWronskian_joint {M : ℝ} (hM : 0 < M) (m : ℝ) :
    ContinuousOn (kerrModeWronskian hM m) (kerrModeParameters M m) := by
  obtain ⟨hH,hI⟩ := kerrModeStates_joint hM m 0
  exact (hH.fst.mul hI.snd).sub (hH.snd.mul hI.fst)

/-- Joint continuity includes the ordinary real-frequency boundary. -/
theorem kerrModeGreen_joint {M : ℝ} (hM : 0 < M) (m y x : ℝ) :
    ContinuousOn (kerrModeGreen hM m y x) (kerrModeRegular hM m) := by
  have hSub : kerrModeRegular hM m ⊆ kerrModeParameters M m := fun _ hp => hp.1
  have hW : ∀ p ∈ kerrModeRegular hM m, kerrModeWronskian hM m p ≠ 0 := fun _ hp => hp.2
  exact ((((kerrModeStates_joint hM m (min y x : ℝ)).1.fst.mul
    (kerrModeStates_joint hM m (max y x : ℝ)).2.fst).mono hSub).div
      ((kerrModeWronskian_joint hM m).mono hSub) hW)

/-- Holomorphic dependence along every holomorphic frequency and angular-parameter path. -/
theorem kerrModeGreen_hol_path {M : ℝ} (hM : 0 < M) (m y x : ℝ)
    {U : Set ℂ} (hU : IsOpen U) {ζ ν : ℂ → ℂ}
    (hζ : DifferentiableOn ℂ ζ U) (hν : DifferentiableOn ℂ ν U)
    (hIm : ∀ p ∈ U, 0 < (ζ p).im) (hDom : ∀ p ∈ U, (ζ p,ν p) ∈ kerrModeRegular hM m) :
    DifferentiableOn ℂ (fun p => kerrModeGreen hM m y x (ζ p,ν p)) U := by
  let H := fun p hp => kerrModeHorizon hM (ζ p,ν p) (hDom p hp).1
  let G := fun p hp => kerrModeInfinity hM (ζ p,ν p) (hDom p hp).1
  have hSep : DifferentiableOn ℂ (fun p => radialSeparation M m (ζ p) (ν p)) U := by
    unfold radialSeparation
    fun_prop
  have h := kerr_separated_green_hol hU hM hζ hSep hIm H G x y
  have hW (p : ℂ) (hp : p ∈ U) :
      parameterWronskian (logStateAt H 0) (logStateAt G 0) p = kerrModeWronskian hM m (ζ p,ν p) := by
    have hp' := (hDom p hp).1
    simp only [parameterWronskian,kerrModeWronskian,logStateAt,dite_eq_left hp,dite_eq_left hp',H,G]
  have hSub : U ⊆ {p ∈ U | parameterWronskian (logStateAt H 0) (logStateAt G 0) p ≠ 0} :=
    fun p hp => ⟨hp,by rw [hW p hp]; exact (hDom p hp).2⟩
  apply (h.mono hSub).congr
  intro p hp
  have hp' := (hDom p hp).1
  simp only [kerrModeGreen,greenKernel,hW p hp,logStateAt,dite_eq_left hp,dite_eq_left hp',H,G]

/-- A nonzero Wronskian at a base point gives a product neighborhood of regular parameters. -/
theorem kerrModeRegular_product {M : ℝ} (hM : 0 < M) (m : ℝ)
    {ζ ν : ℂ} (h : (ζ,ν) ∈ kerrModeRegular hM m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ζ' ∈ closedBall ζ ε, ∀ ν' ∈ closedBall ν ε, 0 ≤ ζ'.im →
      (ζ',ν') ∈ kerrModeRegular hM m := by
  let U := {p : ℂ × ℂ | 0 ≤ p.1.im}
  let p : ℂ × ℂ := (ζ,ν)
  have hζ : ∀ᶠ q in 𝓝 p, q.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne h.1.2.1
  have hk : Continuous (fun q : ℂ × ℂ => kappa M m q.1) := by unfold kappa; fun_prop
  have hκ : ∀ᶠ q in 𝓝 p, kappa M m q.1 ≠ 0 :=
    hk.continuousAt.eventually_ne h.1.2.2
  have hEvent : kerrModeParameters M m ∈ 𝓝[U] p := by
    filter_upwards [self_mem_nhdsWithin,hζ.filter_mono nhdsWithin_le_nhds,
      hκ.filter_mono nhdsWithin_le_nhds] with q hq hz hk
    exact ⟨hq,hz,hk⟩
  have hc := ((kerrModeWronskian_joint hM m) p h.1).mono_of_mem_nhdsWithin hEvent
  have hw : ∀ᶠ q in 𝓝[U] p, kerrModeWronskian hM m q ≠ 0 :=
    hc.tendsto.eventually (isOpen_ne.mem_nhds h.2)
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hEvent hw)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro ζ' hζ' ν' hν' hIm
  have hB : (ζ',ν') ∈ ball p δ := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt hζ' (half_lt_self hδ)) (lt_of_le_of_lt hν' (half_lt_self hδ))
  exact hδB ⟨hB,hIm⟩

end
end ExtremalKerr.Radial.Entire
