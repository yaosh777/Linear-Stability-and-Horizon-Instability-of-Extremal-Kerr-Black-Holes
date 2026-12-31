import ExtremalKerr.SeparatedEndParameter
import ExtremalKerr.RadialGreen

/-! Parameter holomorphy of the extremal Kerr radial Green kernel on its nonsingular set. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set
open scoped Topology

def kerrSeparatedQ (M m : ℝ) (ζ lam : ℂ) : ℂ → ℂ :=
  separatedQ 1 ζ (2*M*ζ) (kappa M m ζ) lam

theorem kerrSeparatedQ_horizon (M m : ℝ) (ζ lam : ℂ) :
    separatedQ (-1) (kappa M m ζ) (2*M*ζ) ζ lam = kerrSeparatedQ M m ζ lam := by
  funext Y
  simp only [kerrSeparatedQ,separatedQ,endpointPosition,ofReal_neg,ofReal_one,
    neg_mul,one_mul,Complex.exp_neg,div_eq_mul_inv,inv_inv]
  ring

def LogEnd.withPotential {s : ℝ} {q q' : ℂ → ℂ} {k b c lam : ℂ}
    (H : LogEnd s q k b c lam) (h : q = q') : LogEnd s q' k b c lam :=
  ⟨H.amplitude,H.state,H.bound,h ▸ H.equation,H.agreement⟩

theorem kerrSeparatedQ_eigenvalue (M m E S : ℝ) (ζ : ℂ) :
    kerrSeparatedQ M m ζ (angularValue M m E S ζ) = logQ M m E S ζ := by
  funext Y
  simp [kerrSeparatedQ,separatedQ,endpointPosition,logQ,Radial.potential]

abbrev SeparatedHorizonEnd (M m : ℝ) (ζ lam : ℂ) :=
  LogEnd (-1) (kerrSeparatedQ M m ζ lam) (kappa M m ζ) (2*M*ζ) ζ lam

abbrev SeparatedInfinityEnd (M m : ℝ) (ζ lam : ℂ) :=
  LogEnd 1 (kerrSeparatedQ M m ζ lam) ζ (2*M*ζ) (kappa M m ζ) lam

theorem kerr_separated_ends {M m : ℝ} (hM : 0 < M) {ζ : ℂ} (hζ : 0 < ζ.im) (lam : ℂ) :
    Nonempty (SeparatedHorizonEnd M m ζ lam) ∧ Nonempty (SeparatedInfinityEnd M m ζ lam) := by
  have hb : 0 ≤ (2*(M:ℂ)*ζ).im := by rw [b_im]; positivity
  have hk : 0 < (kappa M m ζ).im := by rw [kappa_im]; positivity
  have hkn : kappa M m ζ ≠ 0 := fun h => by simp [h] at hk
  have hzn : ζ ≠ 0 := fun h => by simp [h] at hζ
  constructor
  · obtain ⟨H⟩ := separated_end_exists (s := -1) (c := ζ) (lam := lam) (by norm_num) hkn hb
    exact ⟨H.withPotential (kerrSeparatedQ_horizon M m ζ lam)⟩
  · exact separated_end_exists (by norm_num) hzn hb

theorem kerr_separated_ends_hol {U : Set ℂ} (hU : IsOpen U) {M m : ℝ} (hM : 0 < M)
    {ζ lam : ℂ → ℂ} (hζ : DifferentiableOn ℂ ζ U) (hl : DifferentiableOn ℂ lam U)
    (hIm : ∀ p ∈ U, 0 < (ζ p).im)
    (H : ∀ p ∈ U, SeparatedHorizonEnd M m (ζ p) (lam p))
    (G : ∀ p ∈ U, SeparatedInfinityEnd M m (ζ p) (lam p)) (Y : ℂ) :
    DifferentiableOn ℂ (logStateAt H Y) U ∧ DifferentiableOn ℂ (logStateAt G Y) U := by
  have hk : DifferentiableOn ℂ (fun p => kappa M m (ζ p)) U := by
    unfold kappa
    fun_prop
  have hkIm (p : ℂ) (hp : p ∈ U) : 0 < (kappa M m (ζ p)).im := by
    have h := hIm p hp
    rw [kappa_im]; positivity
  have hbIm (p : ℂ) (hp : p ∈ U) : 0 ≤ (2*(M:ℂ)*ζ p).im := by
    have h := hIm p hp
    rw [b_im]; positivity
  let H' := fun p hp => (H p hp).withPotential (kerrSeparatedQ_horizon M m (ζ p) (lam p)).symm
  have hh := separated_end_hol hU (s := -1) (by norm_num) hk
    (hζ.const_mul (2*M)) hζ hl hkIm hbIm H' Y
  have he (p : ℂ) (hp : p ∈ U) : logStateAt H Y p = logStateAt H' Y p := by
    simp only [logStateAt,dite_eq_left hp,H',LogEnd.withPotential]
  exact ⟨hh.congr he,separated_end_hol hU (by norm_num) hζ
    (hζ.const_mul (2*M)) hk hl hIm hbIm G Y⟩

def parameterWronskian {X : Type*} (H G : X → State) (p : X) : ℂ :=
  wr (H p).1 (H p).2 (G p).1 (G p).2

theorem parameterWronskian_hol {U : Set ℂ} {H G : ℂ → State}
    (hH : DifferentiableOn ℂ H U) (hG : DifferentiableOn ℂ G U) :
    DifferentiableOn ℂ (parameterWronskian H G) U :=
  (hH.fst.mul hG.snd).sub (hH.snd.mul hG.fst)

theorem kerr_separated_green_hol {U : Set ℂ} (hU : IsOpen U) {M m : ℝ} (hM : 0 < M)
    {ζ lam : ℂ → ℂ} (hζ : DifferentiableOn ℂ ζ U) (hl : DifferentiableOn ℂ lam U)
    (hIm : ∀ p ∈ U, 0 < (ζ p).im)
    (H : ∀ p ∈ U, SeparatedHorizonEnd M m (ζ p) (lam p))
    (G : ∀ p ∈ U, SeparatedInfinityEnd M m (ζ p) (lam p)) (x y : ℝ) :
    let W := parameterWronskian (logStateAt H 0) (logStateAt G 0)
    DifferentiableOn ℂ (fun p => greenKernel (fun z => (logStateAt H z p).1)
      (fun z => (logStateAt G z p).1) (W p) y x) {p ∈ U | W p ≠ 0} := by
  dsimp only
  let W := parameterWronskian (logStateAt H 0) (logStateAt G 0)
  have hS := kerr_separated_ends_hol hU hM hζ hl hIm H G
  have hW : DifferentiableOn ℂ W U := parameterWronskian_hol (hS 0).1 (hS 0).2
  have hSub : {p ∈ U | W p ≠ 0} ⊆ U := fun _ hp => hp.1
  have hw0 : ∀ p ∈ {p ∈ U | W p ≠ 0}, W p ≠ 0 := fun _ hp => hp.2
  exact (((hS (min y x : ℝ)).1.fst.mul (hS (max y x : ℝ)).2.fst).mono hSub).div
    (hW.mono hSub) hw0

theorem kerr_separated_wronskian_ne_zero {M m E S : ℝ} (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (H : SeparatedHorizonEnd M m ζ (angularValue M m E S ζ))
    (G : SeparatedInfinityEnd M m ζ (angularValue M m E S ζ)) (Y : ℂ) :
    wr (H.state Y).1 (H.state Y).2 (G.state Y).1 (G.state Y).2 ≠ 0 := by
  let HH := H.withPotential (kerrSeparatedQ_eigenvalue M m E S ζ)
  let GG := G.withPotential (kerrSeparatedQ_eigenvalue M m E S ζ)
  have hki : 0 < (kappa M m ζ).im := by rw [kappa_im]; positivity
  have hzn : ζ ≠ 0 := fun h => by simp [h] at hζ
  have hkn : kappa M m ζ ≠ 0 := fun h => by simp [h] at hki
  have hα := upper_arg hζ
  have hβ := upper_arg hki
  apply kerr_wronskian_ne_zero hM hE hS hζ.le hzn hkn _ _ HH GG Y
  · unfold meanAngle
    linarith [hα.1,hβ.1]
  · unfold meanAngle
    linarith [hα.2,hβ.2]

end
end ExtremalKerr.Radial.Entire
