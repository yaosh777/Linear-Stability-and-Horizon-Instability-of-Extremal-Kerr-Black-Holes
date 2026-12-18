import ExtremalKerr.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Geometry of the superradiant radial barrier. -/

namespace ExtremalKerr.Radial
noncomputable section
open Real Filter Topology

def offset (M m ω : ℝ) := 2*M^2*ω - M*m
def barrier (M m ω y : ℝ) := ω * X M y + 2*M*ω + offset M m ω / X M y
def slope (M m ω y : ℝ) := ω * X M y - offset M m ω / X M y

structure Band (M m ω : ℝ) : Prop where
  mass : 0 < M
  freq : 0 < ω
  strict : 2*M*ω < m

variable {M m ω : ℝ}

theorem Band.offset_neg (h : Band M m ω) : offset M m ω < 0 := by
  unfold offset
  nlinarith [mul_lt_mul_of_pos_left h.strict h.mass]

theorem Band.gap (h : Band M m ω) :
    0 < -4*ω*offset M m ω ∧ -4*ω*offset M m ω ≤ m^2/2 := by
  refine ⟨mul_pos_of_neg_of_neg (by linarith [h.freq]) h.offset_neg, ?_⟩
  unfold offset
  nlinarith [sq_nonneg (4*M*ω-m)]

theorem barrier_deriv (hM : 0 < M) (m ω y : ℝ) :
    HasDerivAt (barrier M m ω) (slope M m ω y) y := by
  have hx := X_pos hM y
  have d := X_deriv M y
  have q := (hasDerivAt_const y (offset M m ω)).div d hx.ne'
  convert ((d.const_mul ω).add_const (2*M*ω)).add q using 1
  · rfl
  · unfold slope
    field_simp
    ring

theorem slope_deriv (hM : 0 < M) (m ω y : ℝ) :
    HasDerivAt (slope M m ω) (barrier M m ω y - 2*M*ω) y := by
  have hx := X_pos hM y
  have d := X_deriv M y
  have q := (hasDerivAt_const y (offset M m ω)).div d hx.ne'
  convert (d.const_mul ω).sub q using 1
  · rfl
  · unfold barrier
    field_simp
    ring

theorem slope_sq (hM : 0 < M) (m ω y : ℝ) :
    slope M m ω y ^ 2 = (barrier M m ω y - 2*M*ω)^2 - 4*ω*offset M m ω := by
  have hx := X_pos hM y
  unfold slope barrier
  field_simp
  ring

theorem Band.increasing (h : Band M m ω) : StrictMono (barrier M m ω) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(barrier_deriv h.mass m ω y).deriv, slope]
  have hx := X_pos h.mass y
  exact sub_pos.mpr ((div_neg_of_neg_of_pos h.offset_neg hx).trans (mul_pos h.freq hx))

theorem Band.central_slope (h : Band M m ω) {μ y : ℝ}
    (hμ : 0 < μ) (hl : m^2/4 ≤ μ^2) (hy : |barrier M m ω y| ≤ μ/2) :
    slope M m ω y ≤ 3*μ := by
  have hb : 0 < 2*M*ω := by have := h.mass; have := h.freq; positivity
  have hm : m ≤ 2*μ := by nlinarith [h.strict]
  have hd : (barrier M m ω y - 2*M*ω)^2 ≤ (5*μ/2)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by positivity : 0 < 5*μ/2), abs_le]
    constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2,h.strict]
  have hs : slope M m ω y ^ 2 ≤ (3*μ)^2 := by
    rw [slope_sq h.mass]
    nlinarith [h.gap.2]
  exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_pos (by positivity)))

theorem Band.central_width (h : Band M m ω) {μ a b : ℝ}
    (hμ : 0 < μ) (hl : m^2/4 ≤ μ^2)
    (ha : -(μ/2) ≤ barrier M m ω a) (hb : barrier M m ω b ≤ μ/2)
    (hd : μ/2 ≤ barrier M m ω b - barrier M m ω a) : 1/6 ≤ b - a := by
  have hab : a < b := h.increasing.lt_iff_lt.mp (by linarith)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (barrier M m ω) (slope M m ω) hab
    (fun x _ => (barrier_deriv h.mass m ω x).continuousAt.continuousWithinAt)
    (fun x _ => barrier_deriv h.mass m ω x)
  have hu := h.central_slope (y := c) hμ hl (abs_le.mpr
    ⟨ha.trans (h.increasing hc.1).le,(h.increasing hc.2).le.trans hb⟩)
  rw [he,div_le_iff₀ (sub_pos.mpr hab)] at hu
  apply (mul_le_mul_iff_right₀ hμ).mp
  linarith

/-- The two turning levels and each intermediate level are attained. -/
theorem Band.level (h : Band M m ω) (f : ℝ) : ∃ y, barrier M m ω y = f := by
  let b := 2*M*ω
  let D := Real.sqrt ((f-b)^2-4*ω*offset M m ω)
  have hdisc : 0 ≤ (f-b)^2-4*ω*offset M m ω := by
    linarith [sq_nonneg (f-b),h.gap.1]
  have hD : D^2 = (f-b)^2-4*ω*offset M m ω := Real.sq_sqrt hdisc
  have hd : f-b < D ∧ -(f-b) < D := by
    have hf : (f-b)^2 < D^2 := by linarith [h.gap.1]
    have h := sq_lt_sq.mp hf
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact ⟨(le_abs_self _).trans_lt h,(neg_le_abs _).trans_lt h⟩
  let x := (f-b+D)/(2*ω)
  have hx : 0 < x := div_pos (by linarith [hd.2]) (by linarith [h.freq])
  let y := Real.log (x/M)
  have he : X M y = x := by
    rw [X,Real.exp_log (div_pos hx h.mass)]
    field_simp [h.mass.ne']
  refine ⟨y,?_⟩
  unfold barrier
  rw [he]
  have hq : ω*x^2+(b-f)*x+offset M m ω = 0 := by
    dsimp only [x]
    have hω := h.freq.ne'
    field_simp
    linear_combination hD
  change ω*x+b+offset M m ω/x = f
  apply eq_of_sub_eq_zero
  field_simp [hx.ne']
  linear_combination hq

end
end ExtremalKerr.Radial
