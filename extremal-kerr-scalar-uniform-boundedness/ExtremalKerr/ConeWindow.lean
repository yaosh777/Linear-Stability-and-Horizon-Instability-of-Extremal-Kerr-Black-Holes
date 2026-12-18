import ExtremalKerr.FluxIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local energy on a backwards cone

Use a smooth weight supported in a shrinking radial interval. Integration
is over a fixed radial interval starting at the horizon. The inner cutoff
is permitted to start strictly below the horizon, so the same estimate
also treats the uniqueness problem.
-/

namespace ExtremalKerr.Chart.Energy
noncomputable section
open Real Set Filter Topology MeasureTheory

def window (A B t r : ℝ) :=
  smoothTransition (r-A-128*t) * smoothTransition (B-r-128*t)

def leftD (A B t r : ℝ) :=
  deriv smoothTransition (r-A-128*t) * smoothTransition (B-r-128*t)

def rightD (A B t r : ℝ) :=
  smoothTransition (r-A-128*t) * deriv smoothTransition (B-r-128*t)

def wt (A B t r : ℝ) := -128 * (leftD A B t r + rightD A B t r)
def wr (A B t r : ℝ) := leftD A B t r - rightD A B t r

@[fun_prop] theorem smoothD_cont : Continuous (deriv smoothTransition) :=
  smoothTransition.contDiff.continuous_deriv_one

theorem window_nonneg (A B t r : ℝ) : 0 ≤ window A B t r :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem window_time (A B t r : ℝ) : HasDerivAt (fun y => window A B y r) (wt A B t r) t := by
  have hi := (hasDerivAt_id' t).const_mul 128
  have hd (x : ℝ) := ((@smoothTransition.contDiff 1).differentiable (by simp) x).hasDerivAt
  have h := ((hd _).comp t (hi.const_sub (r-A))).mul ((hd _).comp t (hi.const_sub (B-r)))
  convert h using 1
  · rfl
  simp only [Function.comp_apply, wt, leftD, rightD]
  ring

theorem window_radial (A B t r : ℝ) : HasDerivAt (window A B t) (wr A B t r) r := by
  have hi := hasDerivAt_id' r
  have hd (x : ℝ) := ((@smoothTransition.contDiff 1).differentiable (by simp) x).hasDerivAt
  have h := ((hd _).comp r ((hi.sub_const A).sub_const (128*t))).mul
    ((hd _).comp r ((hi.const_sub B).sub_const (128*t)))
  convert h using 1
  · rfl
  simp only [Function.comp_apply, wr, leftD, rightD]
  ring

theorem window_sign (A B t r : ℝ) {e f : ℝ} (h : |f| ≤ 128*e) :
    wt A B t r * e ≤ wr A B t r * f := by
  have hl : 0 ≤ leftD A B t r :=
    mul_nonneg smoothTransition.monotone.deriv_nonneg (smoothTransition.nonneg _)
  have hr : 0 ≤ rightD A B t r :=
    mul_nonneg (smoothTransition.nonneg _) smoothTransition.monotone.deriv_nonneg
  unfold wt wr
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hl,
    mul_le_mul_of_nonneg_left (abs_le.mp h).2 hr]

structure Balance (M k : ℝ) (e f et fr : ℝ → ℝ → ℝ) : Prop where
  ce : Continuous e.uncurry
  cf : Continuous f.uncurry
  cet : Continuous et.uncurry
  cfr : Continuous fr.uncurry
  time : ∀ t, 0 < t → ∀ r, M < r → HasDerivAt (fun y => e y r) (et t r) t
  radial : ∀ t, 0 < t → ∀ r, M < r → HasDerivAt (f t) (fr t r) r
  sign : ∀ t, 0 < t → 0 ≤ f t M
  nonneg : ∀ t, 0 ≤ t → ∀ r, M < r → 0 ≤ e t r
  speed : ∀ t, 0 < t → ∀ r, M < r → |f t r| ≤ 128 * e t r
  growth : ∀ t, 0 < t → ∀ r, M < r → et t r ≤ fr t r + k * e t r

def localD (A B : ℝ) (e et : ℝ → ℝ → ℝ) (t r : ℝ) :=
  wt A B t r * e t r + window A B t r * et t r

def fluxD (A B : ℝ) (f fr : ℝ → ℝ → ℝ) (t r : ℝ) :=
  wr A B t r * f t r + window A B t r * fr t r

variable {M k A B t : ℝ} {e f et fr : ℝ → ℝ → ℝ}

theorem frozen (hc : Continuous e.uncurry) (t : ℝ) : Continuous (e t) :=
  hc.comp (continuous_const.prodMk continuous_id)

theorem window_cont (hc : Continuous e.uncurry) (A B : ℝ) :
    Continuous (fun x : ℝ × ℝ => window A B x.1 x.2 * e x.1 x.2) := by
  refine Continuous.mul ?_ hc
  unfold window
  fun_prop

theorem Balance.local_cont (h : Balance M k e f et fr) (A B : ℝ) :
    Continuous (localD A B e et).uncurry := by
  refine (Continuous.mul ?_ h.ce).add (window_cont h.cet A B)
  change Continuous (fun x : ℝ × ℝ => wt A B x.1 x.2)
  unfold wt leftD rightD
  fun_prop

theorem Balance.balance (h : Balance M k e f et fr) (A : ℝ) (hB : M < B) (ht : 0 < t) :
    (∫ r in M..B, localD A B e et t r) ≤ k * ∫ r in M..B, window A B t r * e t r := by
  have hi := frozen h.cf t
  have hj := frozen h.cfr t
  have hd : Continuous (fluxD A B f fr t) := by
    unfold fluxD wr window leftD rightD
    fun_prop
  have hc : Continuous (fun r => window A B t r * f t r) := by unfold window; fun_prop
  have hd' (r) (hr : r ∈ Ioo M B) :
      HasDerivAt (fun x => window A B t x * f t x) (fluxD A B f fr t r) r :=
    (window_radial A B t r).mul (h.radial t ht r hr.1)
  have hf : (∫ r in M..B, fluxD A B f fr t r) ≤ 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB.le hc.continuousOn hd'
      (hd.intervalIntegrable _ _)]
    have hz : window A B t B = 0 := by
      unfold window
      rw [smoothTransition.zero_of_nonpos (by linarith : B-B-128*t ≤ 0), mul_zero]
    rw [hz, zero_mul, sub_nonpos]
    exact mul_nonneg (window_nonneg _ _ _ _) (h.sign t ht)
  have hw : Continuous (fun r => window A B t r * e t r) :=
    (window_cont h.ce A B).comp (continuous_const.prodMk continuous_id)
  have hl := frozen (h.local_cont A B) t
  have hle (r) (hr : r ∈ Ioo M B) :
      localD A B e et t r ≤ fluxD A B f fr t r + k*(window A B t r * e t r) := by
    unfold localD fluxD
    linarith only [window_sign A B t r (h.speed t ht r hr.1),
      mul_le_mul_of_nonneg_left (h.growth t ht r hr.1) (window_nonneg A B t r)]
  have hq := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hB.le
    (hl.intervalIntegrable _ _) ((hd.add (hw.const_mul k)).intervalIntegrable _ _) hle
  change (∫ r in M..B, localD A B e et t r) ≤
    ∫ r in M..B, fluxD A B f fr t r + k*(window A B t r * e t r) at hq
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _)
    ((hw.const_mul k).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hq
  exact hq.trans (add_le_of_nonpos_left hf)

theorem nonpos_of_initial {g d : ℝ → ℝ} (hc : Continuous g)
    (hd : ∀ t, 0 < t → HasDerivAt g (d t) t) (hg : ∀ t, 0 < t → d t ≤ k * g t)
    (h₀ : g 0 ≤ 0) (ht : 0 ≤ t) : g t ≤ 0 := by
  let Q := fun x => exp (-k*x) * g x
  have he (x) (hx : 0 < x) :
      HasDerivAt Q (exp (-k*x)*(d x - k*g x)) x := by
    convert ((hasDerivAt_const_mul (x := x) (-k)).exp).mul (hd x hx) using 1
    ring
  have hm : AntitoneOn Q (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (show Continuous Q by unfold Q; fun_prop).continuousOn
    · rw [interior_Ici]
      exact fun x hx => (he x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(he x hx).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hg x hx))
  have hq := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [Q, mul_zero, exp_zero, one_mul] at hq
  exact nonpos_of_mul_nonpos_right (hq.trans h₀) (exp_pos _)

theorem Balance.propagation (h : Balance M k e f et fr)
    (h₀ : ∀ r, M < r → A < r → e 0 r = 0)
    (ht : 0 ≤ t) {x : ℝ} (hx : M < x) (ha : A+128*t < x) : e t x = 0 := by
  let B := x + 128*t + 1
  have hB : M < B := by unfold B; linarith
  let g := fun y => ∫ r in M..B, window A B y r * e y r
  have hc : Continuous g := mean_cont (f := fun y r => window A B y r * e y r)
    (window_cont h.ce A B) M B
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt g (∫ r in M..B, localD A B e et y r) y := by
    refine mean_deriv (f := fun z r => window A B z r * e z r) (g := localD A B e et)
      hB.le (window_cont h.ce A B) (h.local_cont A B) (Ioi_mem_nhds hy) ?_
    exact fun z hz r hr => (window_time A B z r).mul (h.time z hz r hr.1)
  have hw (y) : Continuous (fun r => window A B y r * e y r) :=
    (window_cont h.ce A B).comp (continuous_const.prodMk continuous_id)
  have hinit : g 0 ≤ 0 := by
    have hl (r) (hr : r ∈ Ioo M B) : window A B 0 r * e 0 r ≤ 0 := by
      rcases le_or_gt r A with hr'|hr'
      · unfold window
        rw [smoothTransition.zero_of_nonpos (by linarith : r-A-128*0 ≤ 0),zero_mul,zero_mul]
      · rw [h₀ r hr.1 hr',mul_zero]
    have he := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hB.le
      ((hw 0).intervalIntegrable _ _) (intervalIntegrable_const (c := (0:ℝ))) hl
    exact he.trans (by simp)
  have hi := nonpos_of_initial hc hd (fun y hy => h.balance A hB hy) hinit ht
  have hz := mean_rigid (hw t) hB (fun r hr =>
    mul_nonneg (window_nonneg _ _ _ _) (h.nonneg t ht r hr.1)) hi x
    ⟨hx.le,by unfold B; linarith⟩
  have hp : 0 < window A B t x := mul_pos
    (smoothTransition.pos_of_pos (by linarith))
    (smoothTransition.pos_of_pos (by unfold B; linarith))
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'

end
end ExtremalKerr.Chart.Energy

