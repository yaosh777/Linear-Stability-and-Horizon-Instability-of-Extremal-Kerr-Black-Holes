import ExtremalKerr.Current
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The Green operator of the radial equation with two endpoint solutions. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

variable {q H dH G dG p : ℝ → ℂ}

def leftIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (y : ℝ) := ∫ x in Iio y, f x
def rightIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (y : ℝ) := ∫ x in Ioi y, f x

theorem leftIntegral_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f)
    (hi : ∀ y, IntegrableOn f (Iio y)) (y : ℝ) :
    HasDerivAt (leftIntegral f) (f y) y := by
  let a := y-1
  have hd := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a y)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add (leftIntegral f a)
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro x
  have he := intervalIntegral.integral_Iio_sub_Iio' (hi x) (hi a)
  change (∫ t in Iio x, f t) = (∫ t in Iio a, f t) + ∫ t in a..x, f t
  rw [← he]
  abel

theorem rightIntegral_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f)
    (hi : ∀ y, IntegrableOn f (Ioi y)) (y : ℝ) :
    HasDerivAt (rightIntegral f) (-f y) y := by
  let a := y-1
  have ha : a < y := by dsimp [a]; linarith
  have hd := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a y)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_sub (rightIntegral f a)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with x hx
  have he := intervalIntegral.integral_Ioi_sub_Ioi (hi a) hx.le
  unfold rightIntegral
  rw [← he]
  abel

def greenKernel (H G : ℝ → ℂ) (W : ℂ) (y x : ℝ) :=
  H (min y x)*G (max y x)/W

def radialInverse (H G p : ℝ → ℂ) (W : ℂ) (y : ℝ) :=
  (G y*leftIntegral (H*p) y + H y*rightIntegral (G*p) y)/W

def radialInverseDeriv (H dH G dG p : ℝ → ℂ) (W : ℂ) (y : ℝ) :=
  (dG y*leftIntegral (H*p) y + dH y*rightIntegral (G*p) y)/W

variable {W : ℂ}

theorem inverse_deriv (hH : Solves q H dH) (hG : Solves q G dG)
    (hp : Continuous p) (hL : ∀ y, IntegrableOn (H*p) (Iio y))
    (hR : ∀ y, IntegrableOn (G*p) (Ioi y)) (y : ℝ) :
    HasDerivAt (radialInverse H G p W) (radialInverseDeriv H dH G dG p W y) y := by
  have h₁ := leftIntegral_deriv ((continuous_iff_continuousAt.mpr fun y =>
    (hH.first y).continuousAt).mul hp) hL y
  have h₂ := rightIntegral_deriv ((continuous_iff_continuousAt.mpr fun y =>
    (hG.first y).continuousAt).mul hp) hR y
  have h := (((hG.first y).mul h₁).add ((hH.first y).mul h₂)).div_const W
  apply (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
  unfold radialInverseDeriv
  simp only [Pi.mul_apply]
  ring

theorem inverse_equation (hH : Solves q H dH) (hG : Solves q G dG)
    (hW : ∀ y, wr (H y) (dH y) (G y) (dG y) = W) (hW₀ : W ≠ 0)
    (hp : Continuous p) (hL : ∀ y, IntegrableOn (H*p) (Iio y))
    (hR : ∀ y, IntegrableOn (G*p) (Ioi y)) (y : ℝ) :
    HasDerivAt (radialInverseDeriv H dH G dG p W)
      (p y - q y*radialInverse H G p W y) y := by
  have h₁ := leftIntegral_deriv ((continuous_iff_continuousAt.mpr fun y =>
    (hH.first y).continuousAt).mul hp) hL y
  have h₂ := rightIntegral_deriv ((continuous_iff_continuousAt.mpr fun y =>
    (hG.first y).continuousAt).mul hp) hR y
  have h := (((hG.second y).mul h₁).add ((hH.second y).mul h₂)).div_const W
  apply (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
  unfold radialInverse
  simp only [Pi.mul_apply]
  field_simp
  rw [← hW y]
  unfold wr
  ring

theorem kernel_on_left {y x : ℝ} (hy : y ≤ x) :
    greenKernel H G W y x = H y*G x/W := by simp [greenKernel,min_eq_left hy,max_eq_right hy]

theorem kernel_on_right {y x : ℝ} (hy : x ≤ y) :
    greenKernel H G W y x = H x*G y/W := by simp [greenKernel,min_eq_right hy,max_eq_left hy]

theorem kernel_jump (hW₀ : W ≠ 0) (x : ℝ)
    (hW : wr (H x) (dH x) (G x) (dG x) = W) :
    (H x*dG x/W)-(dH x*G x/W) = 1 := by rw [← sub_div,← wr,hW,div_self hW₀]

theorem kernel_left_derivative (hH : Solves q H dH) (x : ℝ) :
    HasDerivWithinAt (fun y => greenKernel H G W y x) (dH x*G x/W) (Iic x) x :=
  (((hH.first x).mul_const (G x)).div_const W).hasDerivWithinAt.congr_of_mem
    (fun _ hy => kernel_on_left hy) self_mem_Iic

theorem kernel_right_derivative (hG : Solves q G dG) (x : ℝ) :
    HasDerivWithinAt (fun y => greenKernel H G W y x) (H x*dG x/W) (Ici x) x :=
  (((hG.first x).const_mul (H x)).div_const W).hasDerivWithinAt.congr_of_mem
    (fun _ hy => kernel_on_right hy) self_mem_Ici

theorem inverse_integral (hL : ∀ y, IntegrableOn (H*p) (Iio y))
    (hR : ∀ y, IntegrableOn (G*p) (Ioi y)) (y : ℝ) :
    Integrable (fun x => greenKernel H G W y x*p x) ∧
      ∫ x, greenKernel H G W y x*p x = radialInverse H G p W y := by
  let K := fun x => greenKernel H G W y x*p x
  have h₁ : EqOn K (fun x => (G y/W)*(H x*p x)) (Iio y) := by
    intro x hx
    unfold K
    rw [kernel_on_right hx.le]
    ring
  have h₂ : EqOn K (fun x => (H y/W)*(G x*p x)) (Ioi y) := by
    intro x hx
    unfold K
    rw [kernel_on_left hx.le]
    ring
  have hLI : IntegrableOn K (Iio y) :=
    (integrableOn_congr_fun h₁ measurableSet_Iio).mpr ((hL y).const_mul _)
  have hRI' : IntegrableOn K (Ioi y) :=
    (integrableOn_congr_fun h₂ measurableSet_Ioi).mpr ((hR y).const_mul _)
  have hRI : IntegrableOn K (Ici y) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := K) (μ := volume)).mpr hRI'
  have hI : Integrable K := by
    rw [← integrableOn_univ, ← union_compl_self (Iio y),compl_Iio,integrableOn_union]
    exact ⟨hLI,hRI⟩
  refine ⟨hI,?_⟩
  change ∫ x, K x = _
  rw [← integral_add_compl measurableSet_Iio hI,compl_Iio,integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun measurableSet_Iio h₁,setIntegral_congr_fun measurableSet_Ioi h₂,
    integral_const_mul,integral_const_mul]
  unfold radialInverse leftIntegral rightIntegral
  simp only [Pi.mul_apply]
  ring

end
end ExtremalKerr.Radial
