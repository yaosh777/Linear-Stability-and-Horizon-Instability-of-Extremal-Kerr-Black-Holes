import ExtremalKerr.ModeWeights
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

namespace ExtremalKerr
noncomputable section
open Real MeasureTheory Set

/-! A single integrable function dominates both rescaled frequency thresholds.
The same function works for all azimuthal numbers and all contour heights. -/

def halfKernel (u : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun x => x ^ (-3/4 : ℝ)) u +
  (Ioi (1 : ℝ)).indicator (fun x => x ^ (-5/4 : ℝ)) u

def kernel (u : ℝ) : ℝ := halfKernel u + halfKernel (-u)

theorem halfKernel_integrable : Integrable halfKernel := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-3/4 : ℝ)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
    norm_num
  have g := integrableOn_Ioi_rpow_of_lt (a := -5/4) (by norm_num) one_pos
  exact ((integrable_indicator_iff measurableSet_Ioc).2 h).add
    ((integrable_indicator_iff measurableSet_Ioi).2 g)

theorem kernel_integrable : Integrable kernel :=
  halfKernel_integrable.add halfKernel_integrable.comp_neg

theorem kernel_abs (u : ℝ) : kernel u = halfKernel |u| := by
  have h (x : ℝ) (hx : x ≤ 0) : halfKernel x = 0 := by
    simp [halfKernel, not_lt.mpr hx, not_lt.mpr (hx.trans zero_le_one)]
  rcases le_total 0 u with hu|hu
  · rw [kernel, abs_of_nonneg hu, h _ (neg_nonpos.mpr hu), add_zero]
  · rw [kernel, abs_of_nonpos hu, h _ hu, zero_add]

theorem kernel_near {u : ℝ} (hp : 0 < |u|) (hu : |u| ≤ 1) :
    kernel u = |u| ^ (-3/4 : ℝ) := by
  rw [kernel_abs]
  simp [halfKernel,hp,hu,not_lt.mpr hu]

theorem kernel_far {u : ℝ} (hu : 1 < |u|) :
    kernel u = |u| ^ (-5/4 : ℝ) := by
  rw [kernel_abs]
  simp [halfKernel,hu,not_le.mpr hu]

theorem kernel_nonneg (u : ℝ) : 0 ≤ kernel u := by
  by_cases hz : u = 0
  · subst u
    simp [kernel,halfKernel]
  rcases le_or_gt |u| 1 with h|h
  · rw [kernel_near (abs_pos.mpr hz) h]
    positivity
  · rw [kernel_far h]
    positivity

def bump (s c ω : ℝ) : ℝ := kernel ((ω-c)/s) / s
def kernelMass : ℝ := ∫ u, kernel u

theorem kernelMass_nonneg : 0 ≤ kernelMass := integral_nonneg kernel_nonneg

theorem bump_integrable {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Integrable (bump s c) :=
  ((kernel_integrable.comp_div hs.ne').comp_sub_right c).div_const s

theorem bump_mass {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (∫ ω, bump s c ω) = kernelMass := by
  unfold bump kernelMass
  rw [integral_div, integral_sub_right_eq_self (fun u => kernel (u/s)) c,
    Measure.integral_comp_div, smul_eq_mul, abs_of_pos hs, mul_div_cancel_left₀ _ hs.ne']

end
end ExtremalKerr

