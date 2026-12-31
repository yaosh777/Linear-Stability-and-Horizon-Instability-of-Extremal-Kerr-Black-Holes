import ExtremalKerr.KerrRadialFirstOrderFlux
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A radial exhaustion of the Kerr coordinate system, using one fixed
angular cutoff around the physical sphere. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set StationarySymmetricSystem
open scoped ContDiff

private def symmetricTaper (a b s : ℝ) : ℝ :=
  smoothTransition (b*(a-s))*smoothTransition (b*(a+s))

private theorem symmetricTaper_mem (a b s : ℝ) : symmetricTaper a b s ∈ Icc 0 1 := by
  refine ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),?_⟩
  unfold symmetricTaper
  simpa only [mul_one] using mul_le_mul (smoothTransition.le_one (b*(a-s)))
    (smoothTransition.le_one (b*(a+s))) (smoothTransition.nonneg _) zero_le_one

private theorem symmetricTaper_one {a b s : ℝ} (hb : 0 ≤ b) (h : |s| ≤ a-b⁻¹) (hb' : 0 < b) :
    symmetricTaper a b s = 1 := by
  have h₁ : b⁻¹ ≤ a-s := by linarith only [(abs_le.mp h).2]
  have h₂ : b⁻¹ ≤ a+s := by linarith only [(abs_le.mp h).1]
  have h' (x : ℝ) (hx : b⁻¹ ≤ x) : 1 ≤ b*x := by
    simpa only [mul_inv_cancel₀ hb'.ne'] using mul_le_mul_of_nonneg_left hx hb
  rw [symmetricTaper,smoothTransition.one_of_one_le (h' _ h₁),smoothTransition.one_of_one_le (h' _ h₂),one_mul]

private theorem symmetricTaper_zero {a b s : ℝ} (hb : 0 ≤ b) (h : a ≤ |s|) :
    symmetricTaper a b s = 0 := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs] at h
    rw [symmetricTaper,smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h)),zero_mul]
  · rw [abs_of_neg (lt_of_not_ge hs)] at h
    rw [symmetricTaper,smoothTransition.zero_of_nonpos (x := b*(a+s))
      (mul_nonpos_of_nonneg_of_nonpos hb (by linarith)),mul_zero]

/-- The same compact angular taper is used for every radial cutoff. -/
def kerrAngularTaper (x : WaveCoordinates) : ℝ :=
  ∏ j : Fin 3, symmetricTaper 2 2 (x j.succ)

def kerrExhaustionTaper (R : ℝ) (x : WaveCoordinates) : ℝ :=
  symmetricTaper (R+1) 1 (x 0)*kerrAngularTaper x

theorem kerrExhaustionTaper_smooth (R : ℝ) :
    ContDiff ℝ ∞ (kerrExhaustionTaper R) := by
  unfold kerrExhaustionTaper kerrAngularTaper symmetricTaper
  apply ContDiff.mul (by fun_prop)
  exact contDiff_prod fun j _ => by fun_prop

theorem kerrExhaustionTaper_mem (R : ℝ) (x : WaveCoordinates) :
    kerrExhaustionTaper R x ∈ Icc 0 1 := by
  have hA : kerrAngularTaper x ∈ Icc 0 1 :=
    ⟨Finset.prod_nonneg fun j _ => (symmetricTaper_mem 2 2 (x j.succ)).1,
      Finset.prod_le_one₀ (fun j _ => (symmetricTaper_mem 2 2 (x j.succ)).1)
        (fun j _ => (symmetricTaper_mem 2 2 (x j.succ)).2)⟩
  refine ⟨mul_nonneg (symmetricTaper_mem (R+1) 1 (x 0)).1 hA.1,?_⟩
  unfold kerrExhaustionTaper
  simpa only [mul_one] using mul_le_mul (symmetricTaper_mem (R+1) 1 (x 0)).2 hA.2 hA.1 zero_le_one

theorem kerrExhaustionTaper_eq_angular {R : ℝ} {x : WaveCoordinates} (h : |x 0| ≤ R) :
    kerrExhaustionTaper R x = kerrAngularTaper x := by
  have h' : symmetricTaper (R+1) 1 (x 0) = 1 :=
    symmetricTaper_one zero_le_one (by simpa using h) zero_lt_one
  simp only [kerrExhaustionTaper,h',one_mul]

theorem kerrAngularTaper_one {x : WaveCoordinates} (h : ∀ j : Fin 3, |x j.succ| ≤ 3/2) :
    kerrAngularTaper x = 1 := by
  apply Finset.prod_eq_one
  intro j _
  exact symmetricTaper_one (by norm_num) (by norm_num; exact h j) (by norm_num)

private theorem kerrAngularTaper_ne_zero_imp {x : WaveCoordinates} (h : kerrAngularTaper x ≠ 0) :
    ∀ j : Fin 3, |x j.succ| < 2 := by
  intro j
  by_contra! hj
  exact h (Finset.prod_eq_zero (Finset.mem_univ j) (symmetricTaper_zero (by norm_num) hj))

private theorem kerrExhaustionTaper_zero_outside (R : ℝ) (x : WaveCoordinates)
    (hx : x ∉ Metric.closedBall 0 (max (R+1) 2)) : kerrExhaustionTaper R x = 0 := by
  by_contra hq
  have hr : |x 0| ≤ R+1 := by
    by_contra! h
    exact hq (by simp [kerrExhaustionTaper,symmetricTaper_zero zero_le_one h.le])
  have ha := kerrAngularTaper_ne_zero_imp (right_ne_zero_of_mul hq)
  apply hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ max (R+1) 2 by positivity)).mpr
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact hr.trans (le_max_left _ _)
  · exact (ha k).le.trans (le_max_right _ _)

/-- A compact cutoff of the Kerr system on the ambient Cartesian domain. -/
def kerrRadialCutoffSystem (M : ℝ) (hM : 0 < M) (R : ℝ) :
    StationarySymmetricSystem WaveCoordinates (Fin 6) (Fin 4) :=
  (kerrCoordinateSystem M hM).cutoffSystem (kerrExhaustionTaper R) (kerrExhaustionTaper_smooth R)
    (kerrExhaustionTaper_mem R)

theorem kerrRadialCutoffSystem_constantOutside (M : ℝ) (hM : 0 < M) (R : ℝ) :
    (kerrRadialCutoffSystem M hM R).ConstantOutside (Metric.closedBall 0 (max (R+1) 2)) := by
  constructor
  · intro x hx
    simp [kerrRadialCutoffSystem,cutoffSystem,kerrExhaustionTaper_zero_outside R x hx]
  · intro j x hx
    simp [kerrRadialCutoffSystem,cutoffSystem,kerrExhaustionTaper_zero_outside R x hx]
  · intro x hx
    simp [kerrRadialCutoffSystem,cutoffSystem,kerrExhaustionTaper_zero_outside R x hx]

theorem kerrRadialCutoffSystem_flux_bound (M : ℝ) (hM : 0 < M) (R : ℝ)
    (x : WaveCoordinates) (w : Fin 6 → ℝ) :
    |matrixPair ((kerrRadialCutoffSystem M hM R).flux 0 x) w w| ≤
      128*matrixPair ((kerrRadialCutoffSystem M hM R).mass x) w w := by
  apply cutoffSystem_radialFlux_bound_on_support (kerrCoordinateSystem M hM) 0
    (kerrExhaustionTaper_smooth R) (kerrExhaustionTaper_mem R) (by norm_num)
  intro y hy z
  exact kerrCoordinate_radialFlux_bound hM y
    (fun j => (kerrAngularTaper_ne_zero_imp (right_ne_zero_of_mul hy) j).le) z

theorem kerrRadialCutoffSystem_overlap (M : ℝ) (hM : 0 < M)
    {R R' : ℝ} {x : WaveCoordinates} (hR : |x 0| ≤ R) (hR' : |x 0| ≤ R') :
    (kerrRadialCutoffSystem M hM R).mass x = (kerrRadialCutoffSystem M hM R').mass x ∧
    (∀ j, (kerrRadialCutoffSystem M hM R).flux j x = (kerrRadialCutoffSystem M hM R').flux j x) ∧
    (kerrRadialCutoffSystem M hM R).lower x = (kerrRadialCutoffSystem M hM R').lower x := by
  simp [kerrRadialCutoffSystem,cutoffSystem,kerrExhaustionTaper_eq_angular hR,kerrExhaustionTaper_eq_angular hR']

theorem kerrRadialCutoffSystem_agrees (M : ℝ) (hM : 0 < M)
    {R : ℝ} {x : WaveCoordinates} (hR : |x 0| ≤ R) (hA : ∀ j : Fin 3, |x j.succ| ≤ 3/2) :
    (kerrRadialCutoffSystem M hM R).mass x = (kerrCoordinateSystem M hM).mass x ∧
    (∀ j, (kerrRadialCutoffSystem M hM R).flux j x = (kerrCoordinateSystem M hM).flux j x) ∧
    (kerrRadialCutoffSystem M hM R).lower x = (kerrCoordinateSystem M hM).lower x := by
  simp [kerrRadialCutoffSystem,cutoffSystem,kerrExhaustionTaper_eq_angular hR,kerrAngularTaper_one hA]

end
end ExtremalKerr.Chart.Energy.Frame
