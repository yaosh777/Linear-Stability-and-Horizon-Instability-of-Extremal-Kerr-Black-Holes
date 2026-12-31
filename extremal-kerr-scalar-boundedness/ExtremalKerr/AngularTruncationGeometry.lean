import ExtremalKerr.AngularDiagonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! Lower bounds for the distance from expanding circles to the spherical spectrum. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Metric Set
open scoped Real Topology

def midpointMargin (m : ℤ) (n : ℕ) : ℝ := (m.natAbs:ℝ)+n+1
def midpointRadius (m : ℤ) (n : ℕ) : ℝ := midpointMargin m n ^ 2

theorem midpointMargin_pos (m : ℤ) (n : ℕ) : 0 < midpointMargin m n := by
  unfold midpointMargin
  positivity

theorem midpointRadius_pos (m : ℤ) (n : ℕ) : 0 < midpointRadius m n :=
  sq_pos_of_pos (midpointMargin_pos m n)

theorem midpoint_before (m : ℤ) {n j : ℕ} (h : j ≤ n) :
    sphericalValue m j ≤ midpointRadius m n-midpointMargin m n := by
  have he : sphericalValue m n = midpointRadius m n-midpointMargin m n := by
    unfold sphericalValue midpointRadius midpointMargin
    ring
  exact ((sphericalValue_strictMono m).monotone h).trans_eq he

theorem midpoint_after (m : ℤ) {n j : ℕ} (h : n < j) :
    midpointRadius m n+midpointMargin m n ≤ sphericalValue m j := by
  have he : midpointRadius m n+midpointMargin m n = sphericalValue m (n+1) := by
    simp only [sphericalValue,midpointRadius,midpointMargin,Nat.cast_add,Nat.cast_one]
    ring
  exact he.trans_le ((sphericalValue_strictMono m).monotone (Nat.succ_le_of_lt h))

theorem midpoint_sphere_gap (m : ℤ) (n : ℕ) {z : ℂ} (hz : z ∈ sphere 0 (midpointRadius m n))
    (j : ℕ) : midpointMargin m n ≤ ‖z-(sphericalValue m j : ℂ)‖ := by
  rw [mem_sphere,dist_zero_right] at hz
  have hp := norm_sub_norm_le z (sphericalValue m j : ℂ)
  have hm := norm_sub_norm_le (sphericalValue m j : ℂ) z
  rw [hz,Complex.norm_real,Real.norm_of_nonneg (sphericalValue_nonneg m j)] at hp hm
  rw [norm_sub_rev] at hm
  rcases le_or_gt j n with h|h
  · linarith [midpoint_before m h]
  · linarith [midpoint_after m h]

def foldedAngle (t : ℝ) : ℝ := min t (2*π-t)

theorem foldedAngle_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) (2*π)) :
    0 ≤ foldedAngle t := le_min ht.1 (sub_nonneg.mpr ht.2)

theorem foldedAngle_le_pi (t : ℝ) : foldedAngle t ≤ π := by
  by_cases h : t ≤ π
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem foldedAngle_sin (t : ℝ) : Real.sin (foldedAngle t / 2) = Real.sin (t/2) := by
  unfold foldedAngle
  rcases le_total t (2*π-t) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,show (2*π-t)/2 = π-t/2 by ring,Real.sin_pi_sub]

theorem circle_chord_lower {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc (0:ℝ) (2*π)) :
    2*(R/π*foldedAngle t) ≤ ‖circleMap 0 R t-(R:ℂ)‖ := by
  have hA := foldedAngle_nonneg ht
  have hs : foldedAngle t / π ≤ Real.sin (t/2) := by
    have he := Real.mul_le_sin (x := foldedAngle t/2) (by positivity)
      (div_le_div_of_nonneg_right (foldedAngle_le_pi t) (by norm_num))
    rw [foldedAngle_sin] at he
    calc
      _ = 2/π*(foldedAngle t/2) := by ring
      _ ≤ _ := he
  have hs' : 0 ≤ Real.sin (t/2) := (div_nonneg hA Real.pi_pos.le).trans hs
  have hchord : ‖circleMap 0 R t-(R:ℂ)‖ = R*(2*Real.sin (t/2)) := by
    rw [circleMap,zero_add,← mul_sub_one,Complex.norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hR.le,mul_comm (t:ℂ),norm_exp_I_mul_ofReal_sub_one,
      Real.norm_of_nonneg (by positivity)]
  rw [hchord]
  calc
    _ = (2*R)*(foldedAngle t/π) := by ring
    _ ≤ (2*R)*Real.sin (t/2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem circle_distance_angular_lower {R t a : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    (ht : t ∈ Icc (0:ℝ) (2*π)) : R/π*foldedAngle t ≤ ‖circleMap 0 R t-(a:ℂ)‖ := by
  let z := circleMap 0 R t
  have hz : ‖z‖ = R := (norm_circleMap_zero R t).trans (abs_of_pos hR)
  have hu := norm_sub_norm_le z (a:ℂ)
  have hl := norm_sub_norm_le (a:ℂ) z
  rw [hz,Complex.norm_real,Real.norm_of_nonneg ha] at hu hl
  rw [norm_sub_rev] at hl
  have habs : ‖(a:ℂ)-(R:ℂ)‖ ≤ ‖z-(a:ℂ)‖ := by
    rw [← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact ⟨by linarith,hl⟩
  have hc := norm_sub_le_norm_sub_add_norm_sub z (a:ℂ) (R:ℂ)
  have hd := circle_chord_lower hR ht
  change _ ≤ ‖z-(R:ℂ)‖ at hd
  linarith

theorem midpoint_circle_gap (m : ℤ) (n j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) (2*π)) :
    (midpointMargin m n+midpointRadius m n/π*foldedAngle t)/2 ≤
      ‖circleMap 0 (midpointRadius m n) t-(sphericalValue m j : ℂ)‖ := by
  have hR := midpointRadius_pos m n
  have hs := midpoint_sphere_gap m n (circleMap_mem_sphere 0 hR.le t) j
  have ha := circle_distance_angular_lower hR (sphericalValue_nonneg m j) ht
  linarith

end
end ExtremalKerr.AngularSpectral
