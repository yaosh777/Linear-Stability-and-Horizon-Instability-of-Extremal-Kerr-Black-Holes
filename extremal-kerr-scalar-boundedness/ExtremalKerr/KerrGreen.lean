import ExtremalKerr.KerrModePair
import ExtremalKerr.RadialGreen

/-! Green inversion on the original radial axis at positive imaginary frequency. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

variable {M m E S : ℝ} {ζ : ℂ}

def onAxis (F : ℂ → State) (y : ℝ) := F (y:ℂ)
def axisQ (M m E S : ℝ) (ζ : ℂ) (y : ℝ) := logQ M m E S ζ (y:ℂ)

theorem axis_solves {s : ℝ} {k b c lam : ℂ}
    (F : LogEnd s (logQ M m E S ζ) k b c lam) :
    Solves (axisQ M m E S ζ) (fun y => (onAxis F.state y).1) (fun y => (onAxis F.state y).2) := by
  unfold axisQ onAxis
  simpa [line] using end_along_solves F.equation 0

theorem axis_wronskian {H : HorizonEnd M m E S ζ} {G : InfinityEnd M m E S ζ} (x y : ℝ) :
    wr (onAxis H.state x).1 (onAxis H.state x).2 (onAxis G.state x).1 (onAxis G.state x).2 =
      wr (onAxis H.state y).1 (onAxis H.state y).2 (onAxis G.state y).1 (onAxis G.state y).2 :=
  entire_wronskian H.equation G.equation (x:ℂ) (y:ℂ)

theorem axis_end_limits (hM : 0 < M) (hζ : 0 < ζ.im)
    (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ) :
    Tendsto (onAxis H.state) atBot (𝓝 0) ∧ Tendsto (onAxis G.state) atTop (𝓝 0) := by
  have hk : 0 < (kappa M m ζ).im := by rw [kappa_im]; positivity
  have hζn : ζ ≠ 0 := by intro h; simp [h] at hζ
  have hkn : kappa M m ζ ≠ 0 := by intro h; simp [h] at hk
  have hb : 0 ≤ (2*(M:ℂ)*ζ).im := by rw [b_im]; positivity
  have hα := upper_arg hζ
  have hβ := upper_arg hk
  have hI := outgoing_limit (s := 1) (θ := 0) (by norm_num) hζn hb
    (by simpa using hα.1) (by simpa using hα.2) G.bound G.agreement
  have hH := outgoing_limit (s := -1) (θ := 0) (by norm_num) hkn hb
    (by simpa using hβ.1) (by simpa using hβ.2) H.bound
    (by simpa only [ofReal_neg,ofReal_one] using H.agreement)
  unfold onAxis
  constructor
  · simpa [line,Function.comp_def] using hH.comp (tendsto_neg_atBot_atTop (G := ℝ))
  · simpa [line] using hI

theorem zero_decaying_axis (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1) (hζ : 0 < ζ.im)
    {w v : ℝ → ℂ} (h : Solves (axisQ M m E S ζ) w v)
    (hl : Tendsto (fun y => (w y,v y)) atBot (𝓝 (0:State)))
    (hr : Tendsto (fun y => (w y,v y)) atTop (𝓝 (0:State))) :
    w = 0 ∧ v = 0 := by
  obtain ⟨H,G,hw⟩ := nonsingular_outgoing_pair (m := m) hM hE hS hζ
  obtain ⟨hL,hR⟩ := axis_end_limits hM hζ H G
  have hc : Continuous (fun u : State × State => wr u.1.1 u.1.2 u.2.1 u.2.2) := by
    unfold wr
    fun_prop
  have hzero : ∀ {F : ℂ → State} {l : Filter ℝ} [NeBot l],
      (∀ Y, HasDerivAt F (rhs (logQ M m E S ζ) Y (F Y)) Y) →
      Tendsto (onAxis F) l (𝓝 0) → Tendsto (fun y => (w y,v y)) l (𝓝 (0:State)) →
      ∀ y, wr ((onAxis F y).1) ((onAxis F y).2) (w y) (v y) = 0 := by
    intro F l _ hF hlim hl' y
    have ha : Solves (axisQ M m E S ζ) (fun y => (onAxis F y).1) (fun y => (onAxis F y).2) := by
      unfold axisQ onAxis
      simpa [line] using end_along_solves hF 0
    have hb := hc.continuousAt.tendsto.comp (hlim.prodMk_nhds hl')
    have hb' : Tendsto (fun t => wr (onAxis F t).1 (onAxis F t).2 (w t) (v t)) l (𝓝 0) := by
      simpa [Function.comp_def,wr] using hb
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall
      fun t => (wronskian_constant ha h t y).symm)) hb'
  have hH := hzero H.equation hL hl
  have hG := hzero G.equation hR hr
  have hz (y : ℝ) :
      w y = 0 ∧ v y = 0 := by
    have hv := hw (y:ℂ)
    let a := onAxis H.state y
    let b := onAxis G.state y
    have hv' : wr a.1 a.2 b.1 b.2 ≠ 0 := hv
    have hh : wr a.1 a.2 (w y) (v y) = 0 := hH y
    have hg : wr b.1 b.2 (w y) (v y) = 0 := hG y
    unfold wr at hh hg hv'
    constructor
    · apply (mul_eq_zero.mp (show (a.1*b.2-a.2*b.1)*w y = 0 by
        linear_combination b.1*hh - a.1*hg)).resolve_left hv'
    · apply (mul_eq_zero.mp (show (a.1*b.2-a.2*b.1)*v y = 0 by
        linear_combination b.2*hh - a.2*hg)).resolve_left hv'
  exact ⟨funext fun y => (hz y).1,funext fun y => (hz y).2⟩

theorem kerr_radial_inverse (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1) (hζ : 0 < ζ.im) :
    ∃ (H : HorizonEnd M m E S ζ) (G : InfinityEnd M m E S ζ),
      let a := fun y => (onAxis H.state y).1
      let da := fun y => (onAxis H.state y).2
      let b := fun y => (onAxis G.state y).1
      let db := fun y => (onAxis G.state y).2
      let W := wr (a 0) (da 0) (b 0) (db 0)
      W ≠ 0 ∧ ∀ p : ℝ → ℂ, Continuous p →
        (∀ y, IntegrableOn (a*p) (Iio y)) →
        (∀ y, IntegrableOn (b*p) (Ioi y)) →
          ∀ y, Integrable (fun x => greenKernel a b W y x*p x) ∧
            (∫ x, greenKernel a b W y x*p x) = radialInverse a b p W y ∧
            HasDerivAt (radialInverse a b p W) (radialInverseDeriv a da b db p W y) y ∧
            HasDerivAt (radialInverseDeriv a da b db p W)
              (p y - axisQ M m E S ζ y * radialInverse a b p W y) y := by
  obtain ⟨H,G,hW⟩ := nonsingular_outgoing_pair (m := m) hM hE hS hζ
  refine ⟨H,G,hW 0,?_⟩
  intro p hp hL hR y
  have ha := axis_solves H
  have hb := axis_solves G
  obtain ⟨hi,he⟩ := inverse_integral hL hR y
  exact ⟨hi,he,inverse_deriv ha hb hp hL hR y,
    inverse_equation ha hb (fun x => axis_wronskian (H := H) (G := G) x 0) (hW 0) hp hL hR y⟩

end
end ExtremalKerr.Radial.Entire
