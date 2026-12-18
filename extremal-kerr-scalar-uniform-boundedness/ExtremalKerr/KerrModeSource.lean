import ExtremalKerr.KerrModeSpatial
import ExtremalKerr.CompactRadialIntegral

/-! Separated radial inversion with compactly supported vector-valued forcing. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section RealScalars
variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def kerrModeResponse {M : ℝ} (hM : 0 < M) (m : ℝ) (p : ℂ × ℂ) (J : ℝ → E) (y : ℝ) : E :=
  ∫ x, kerrModeGreen hM m y x p • J x

def kerrModeResponseDeriv {M : ℝ} (hM : 0 < M) (m : ℝ) (p : ℂ × ℂ) (J : ℝ → E) (y : ℝ) : E :=
  radialInverseVectorDeriv (fun y => (kerrHorizonAxis hM m p y).1)
    (fun y => (kerrHorizonAxis hM m p y).2) (fun y => (kerrInfinityAxis hM m p y).1)
    (fun y => (kerrInfinityAxis hM m p y).2) J (kerrModeWronskian hM m p) y

/-- The Bochner Green integral solves the radial equation for the full vector source. -/
theorem kerrModeResponse_equation {M : ℝ} (hM : 0 < M) (m : ℝ) {p : ℂ × ℂ}
    (hp : p ∈ kerrModeRegular hM m) {J : ℝ → E} (hJ : Continuous J)
    (hSupport : HasCompactSupport J) (y : ℝ) :
    Integrable (fun x => kerrModeGreen hM m y x p • J x) ∧
    HasDerivAt (kerrModeResponse hM m p J) (kerrModeResponseDeriv hM m p J y) y ∧
    HasDerivAt (kerrModeResponseDeriv hM m p J)
      (J y-kerrModeAxisQ M m p y • kerrModeResponse hM m p J y) y := by
  let H := fun y => (kerrHorizonAxis hM m p y).1
  let G := fun y => (kerrInfinityAxis hM m p y).1
  let dH := fun y => (kerrHorizonAxis hM m p y).2
  let dG := fun y => (kerrInfinityAxis hM m p y).2
  let W := kerrModeWronskian hM m p
  obtain ⟨hH,hG⟩ := kerrModeAxis_solves hM m hp.1
  have hInt (f : ℝ → ℂ) (hf : Continuous f) : Integrable (fun x => f x • J x) :=
    (hf.smul hJ).integrable_of_hasCompactSupport (hSupport.smul_left)
  have hL (y : ℝ) : IntegrableOn (fun x => H x • J x) (Iio y) :=
    (hInt H (continuous_iff_continuousAt.mpr fun y => (hH.first y).continuousAt)).integrableOn
  have hR (y : ℝ) : IntegrableOn (fun x => G x • J x) (Ioi y) :=
    (hInt G (continuous_iff_continuousAt.mpr fun y => (hG.first y).continuousAt)).integrableOn
  have he : radialInverseVector H G J W = kerrModeResponse hM m p J := by
    funext s
    exact (radialInverseVector_integral hL hR s).2.symm
  refine ⟨(radialInverseVector_integral hL hR y).1,?_,?_⟩
  · have h := radialInverseVector_deriv (W := W) hH hG hJ hL hR y
    rw [he] at h
    exact h
  · have h := radialInverseVector_equation hH hG
      (fun z => kerrModeAxis_wronskian hM m hp.1 z) hp.2 hJ hL hR y
    rw [he] at h
    exact h

omit [IsScalarTower ℝ ℂ E] in
theorem kerrModeResponse_joint {M : ℝ} (hM : 0 < M) (m : ℝ) {K : Set (ℂ × ℂ)} {L : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L) (hReg : K ⊆ kerrModeRegular hM m)
    {J : (ℂ × ℂ) → ℝ → E} (hJ : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => J q.1 q.2) (K ×ˢ univ))
    {a b : ℝ} (hSupport : ∀ p ∈ K, ∀ x ∉ Icc a b, J p x = 0) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ => kerrModeResponse hM m q.1 (J q.1) q.2) (K ×ˢ L) := by
  let F := fun (q : (ℂ × ℂ) × ℝ) (x : ℝ) => kerrModeGreen hM m q.2 x q.1 • J q.1 x
  have hA : Continuous (fun s : ((ℂ × ℂ) × ℝ) × ℝ => (s.1.1,s.1.2,s.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hB : Continuous (fun s : ((ℂ × ℂ) × ℝ) × ℝ => (s.1.1,s.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have hF : ContinuousOn (fun s : ((ℂ × ℂ) × ℝ) × ℝ => F s.1 s.2) ((K ×ˢ L) ×ˢ Icc a b) :=
    ((kerrModeGreen_joint_spatial hM m).comp hA.continuousOn (fun _ hs => ⟨hReg hs.1.1,mem_univ _⟩)).smul
      (hJ.comp hB.continuousOn (fun _ hs => ⟨hs.1.1,mem_univ _⟩))
  apply (compactRadialIntegral_continuous (hK.prod hL) hF).congr
  intro q hq
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (f := F q)
    (fun x hx => by simp only [F,hSupport q.1 hq.1 x hx,smul_zero])).symm

theorem kerrModeResponseDeriv_joint {M : ℝ} (hM : 0 < M) (m : ℝ) {K : Set (ℂ × ℂ)} {L : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L) (hReg : K ⊆ kerrModeRegular hM m)
    {J : (ℂ × ℂ) → ℝ → E} (hJ : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => J q.1 q.2) (K ×ˢ univ))
    {a b : ℝ} (hSupport : ∀ p ∈ K, ∀ x ∉ Icc a b, J p x = 0) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ => kerrModeResponseDeriv hM m q.1 (J q.1) q.2) (K ×ˢ L) := by
  let D := K ×ˢ L
  obtain ⟨hH,hG⟩ := kerrModeAxis_joint hM m
  have hD : D ⊆ kerrModeParameters M m ×ˢ univ := fun q hq => ⟨(hReg hq.1).1,mem_univ _⟩
  have hF (A : (ℂ × ℂ) → ℝ → State)
      (hA : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => A q.1 q.2) (kerrModeParameters M m ×ˢ univ)) :
      ContinuousOn (fun q : (ℂ × ℂ) × ℝ => leftIntegral (fun x => (A q.1 x).1 • J q.1 x) q.2) D ∧
      ContinuousOn (fun q : (ℂ × ℂ) × ℝ => rightIntegral (fun x => (A q.1 x).1 • J q.1 x) q.2) D := by
    have hm : Continuous (fun s : ((ℂ × ℂ) × ℝ) × ℝ => (s.1.1,s.2)) :=
      continuous_fst.fst.prodMk continuous_snd
    have hf : ContinuousOn (fun s : ((ℂ × ℂ) × ℝ) × ℝ => (A s.1.1 s.2).1 • J s.1.1 s.2)
        (D ×ˢ univ) :=
      (hA.fst.comp hm.continuousOn (fun _ hs => ⟨(hReg hs.1.1).1,mem_univ _⟩)).smul
        (hJ.comp hm.continuousOn (fun _ hs => ⟨hs.1.1,mem_univ _⟩))
    exact radialPrimitives_continuous (hK.prod hL) (a := a) (b := b) hf
      (fun q hq x hx => by simp only [hSupport q.1 hq.1 x hx,smul_zero]) continuous_snd.continuousOn
  have hW : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => kerrModeWronskian hM m q.1) D :=
    (kerrModeWronskian_joint hM m).comp continuous_fst.continuousOn (fun _ hq => (hReg hq.1).1)
  exact (hW.inv₀ (fun q hq => (hReg hq.1).2)).smul
    ((((hG.mono hD).snd.smul (hF _ hH).1)).add ((hH.mono hD).snd.smul (hF _ hG).2))

end RealScalars

theorem kerrModeResponse_hol_path [CompleteSpace E] {M : ℝ} (hM : 0 < M) (m y : ℝ) {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) {ζ ν : ℂ → ℂ}
    (hζC : ContinuousOn ζ K) (hνC : ContinuousOn ν K) (hζ : DifferentiableOn ℂ ζ U)
    (hν : DifferentiableOn ℂ ν U) (hIm : ∀ p ∈ U, 0 < (ζ p).im)
    (hReg : ∀ p ∈ K, (ζ p,ν p) ∈ kerrModeRegular hM m)
    {J : ℂ → ℝ → E} (hJ : ContinuousOn (fun q : ℂ × ℝ => J q.1 q.2) (K ×ˢ univ))
    (hJHol : ∀ x : ℝ, DifferentiableOn ℂ (fun p => J p x) U) {a b : ℝ}
    (hSupport : ∀ p ∈ K, ∀ x ∉ Icc a b, J p x = 0) :
    DifferentiableOn ℂ (fun p => kerrModeResponse hM m (ζ p,ν p) (J p) y) U := by
  let F := fun p x => kerrModeGreen hM m y x (ζ p,ν p) • J p x
  have hMap : ContinuousOn (fun q : ℂ × ℝ => ((ζ q.1,ν q.1),y,q.2)) (K ×ˢ Icc a b) :=
    ((hζC.prodMk hνC).comp continuous_fst.continuousOn (fun _ hq => hq.1)).prodMk
      (continuousOn_const.prodMk continuous_snd.continuousOn)
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (K ×ˢ Icc a b) :=
    ((kerrModeGreen_joint_spatial hM m).comp hMap (fun p hp => ⟨hReg p.1 hp.1,mem_univ _⟩)).smul
      (hJ.mono (prod_mono_right (subset_univ _)))
  have hHol (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableOn ℂ (F · x) U :=
    (kerrModeGreen_hol_path hM m y x hU hζ hν hIm (fun p hp => hReg p (hUK hp))).smul (hJHol x)
  apply (compactRadialIntegral_hol hK hU hUK hF hHol).congr
  intro p hp
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (f := F p)
    (fun x hx => by simp only [F,hSupport p (hUK hp) x hx,smul_zero])).symm

end
end ExtremalKerr.Radial.Entire
