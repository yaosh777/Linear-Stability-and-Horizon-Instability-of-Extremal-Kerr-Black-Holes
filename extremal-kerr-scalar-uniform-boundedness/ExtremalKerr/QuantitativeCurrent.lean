import ExtremalKerr.CurrentEnds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A lower bound for a limiting current from a finite outward segment. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Filter Set
open scoped Topology

def outwardLog (s p X : ℝ) := s * Real.log (X/p)

theorem outwardLog_deriv {s p X : ℝ} (hp : 0 < p) (hX : 0 < X) :
    HasDerivAt (outwardLog s p) (s/X) X := by
  have hlog := (Real.hasDerivAt_log (div_ne_zero hX.ne' hp.ne')).comp X
    ((hasDerivAt_id X).div_const p)
  have h := hlog.const_mul s
  convert h using 1
  · rfl
  · simp only [one_div]
    field_simp

theorem signed_current_derivative {J D : ℝ → ℝ} (hD : ∀ y, HasDerivAt J (D y) y)
    {s p X : ℝ} (hs : s^2 = 1) (hp : 0 < p) (hX : 0 < X) :
    HasDerivAt (fun x => s*J (outwardLog s p x)) (D (outwardLog s p X)/X) X := by
  have h := ((hD _).comp X (outwardLog_deriv (s := s) hp hX)).const_mul s
  apply (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
  calc
    _ = s^2*(D (outwardLog s p X)/X) := by ring
    _ = _ := by rw [hs,one_mul]

/-- The current has the sign of the end orientation. Its size at the
comparison point is bounded below by the drop over any outward segment. -/
theorem segment_current_lower {J D : ℝ → ℝ} {s p L R C : ℝ}
    (hs : s^2 = 1) (hp : 0 < p) (hpL : p ≤ L) (hLR : L ≤ R)
    (hD : ∀ y, HasDerivAt J (D y) y) (hn : ∀ y, D y ≤ 0)
    (ht : Tendsto (fun t : ℝ => J (s*t)) atTop (𝓝 0))
    (hseg : ∀ X ∈ Ioo L R, C ≤ -D (outwardLog s p X)/X) :
    C*(R-L) ≤ s*J 0 := by
  let V := fun y : ℝ => s*J (s*y)
  have hV (y : ℝ) : HasDerivAt V (D (s*y)) y := by
    have h := ((hD (s*y)).comp y ((hasDerivAt_id y).const_mul s)).const_mul s
    rw [mul_one] at h
    apply (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
    calc
      _ = s^2*D (s*y) := by ring
      _ = _ := by rw [hs,one_mul]
  have hm : Antitone V := antitone_of_deriv_nonpos
    (fun y => (hV y).differentiableAt)
    (fun y => by rw [(hV y).deriv]; exact hn _)
  have hv : Tendsto V atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul s
  have hR : 0 ≤ s*J (outwardLog s p R) := hm.le_of_tendsto hv _
  have h₀ : s*J (outwardLog s p L) ≤ s*J 0 := by
    have hl : 0 ≤ Real.log (L/p) := Real.log_nonneg ((one_le_div hp).mpr hpL)
    simpa only [V,mul_zero,outwardLog] using hm hl
  let F := fun X : ℝ => s*J (outwardLog s p X)+C*X
  have hF (X : ℝ) (hX : 0 < X) :
      HasDerivAt F (D (outwardLog s p X)/X+C) X := by
    have h := (signed_current_derivative hD hs hp hX).add ((hasDerivAt_id X).const_mul C)
    rwa [mul_one] at h
  have hm' : AntitoneOn F (Icc L R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hF x (hp.trans_le (hpL.trans hx.1))).continuousAt.continuousWithinAt)
      (fun x hx => (hF x ((hp.trans_le hpL).trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hh := hF x ((hp.trans_le hpL).trans hx.1)
    rw [hh.deriv]
    have h := hseg x hx
    rw [neg_div] at h
    linarith
  have hDrop := hm' (left_mem_Icc.mpr hLR) (right_mem_Icc.mpr hLR) hLR
  change s*J (outwardLog s p R)+C*R ≤ s*J (outwardLog s p L)+C*L at hDrop
  linarith

end
end ExtremalKerr.Radial.Entire
