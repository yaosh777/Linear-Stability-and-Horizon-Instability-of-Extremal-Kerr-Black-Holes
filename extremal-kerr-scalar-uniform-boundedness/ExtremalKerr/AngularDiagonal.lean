import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The spherical angular eigenvalues and the unbounded diagonal operator on their coefficients. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Set
open scoped ENNReal Topology

abbrev AngularCoefficients := lp (fun _ : ℕ => ℂ) 2
abbrev CoefficientEnd := AngularCoefficients →L[ℂ] AngularCoefficients

/-- The index counts degrees upward from `|m|`. -/
def sphericalValue (m : ℤ) (n : ℕ) : ℝ :=
  ((m.natAbs : ℝ)+n)*((m.natAbs : ℝ)+n+1)

theorem sphericalValue_nonneg (m : ℤ) (n : ℕ) : 0 ≤ sphericalValue m n := by
  unfold sphericalValue
  positivity

theorem sphericalValue_succ (m : ℤ) (n : ℕ) :
    sphericalValue m (n+1)-sphericalValue m n = 2*((m.natAbs : ℝ)+n+1) := by
  simp only [sphericalValue,Nat.cast_add,Nat.cast_one]
  ring

theorem sphericalValue_strictMono (m : ℤ) : StrictMono (sphericalValue m) := by
  apply strictMono_nat_of_lt_succ
  intro n
  linarith [sphericalValue_succ m n, Nat.cast_nonneg (α := ℝ) m.natAbs, Nat.cast_nonneg (α := ℝ) n]

theorem sphericalValue_tendsto (m : ℤ) : Tendsto (sphericalValue m) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  have h : (n:ℝ) ≤ (m.natAbs:ℝ)+n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h1 : 1 ≤ (m.natAbs:ℝ)+n+1 := le_add_of_nonneg_left (by positivity)
  simpa only [sphericalValue, mul_one] using
    (mul_le_mul h h1 (zero_le_one : (0:ℝ) ≤ 1) (by positivity))

private theorem multiplier_mem {a : ℕ → ℂ} {B : ℝ} (h : ∀ n, ‖a n‖ ≤ B)
    (u : AngularCoefficients) : Memℓp (fun n => a n*u n) 2 :=
  ((lp.memℓp u).norm.const_smul B).mono (fun n => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))

/-- Multiplication by a bounded sequence in spherical-harmonic coordinates. -/
def multiplier (a : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ n, ‖a n‖ ≤ B) : CoefficientEnd :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun n => a n*u n,multiplier_mem h u⟩
      map_add' := fun u v => lp.ext (funext fun n => (mul_add (a n) (u n) (v n)))
      map_smul' := fun c u => lp.ext (funext fun n => by
        change a n*(c*u n) = c*(a n*u n)
        ring) } B (fun u => by
      have hn : ∀ n, ‖a n*u n‖ ≤ ‖(B:ℂ) • u n‖ := by
        intro n
        rw [norm_mul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hB]
        exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)
      simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg hB] using
        (lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0) (y := (B:ℂ) • u) hn))

@[simp] theorem multiplier_apply {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ n, ‖a n‖ ≤ B)
    (u : AngularCoefficients) (n : ℕ) : multiplier a hB h u n = a n*u n := rfl

theorem multiplier_norm_le (a : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ n, ‖a n‖ ≤ B) :
    ‖multiplier a hB h‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

theorem coefficientEnd_ext {F G : CoefficientEnd}
    (h : ∀ u n, F u n = G u n) : F = G :=
  ContinuousLinearMap.ext fun u => lp.ext (funext (h u))

/-- The natural domain of the spherical angular operator in spectral coordinates. -/
def SphericalDomain (m : ℤ) (u : AngularCoefficients) : Prop :=
  Memℓp (fun n => (sphericalValue m n : ℂ)*u n) 2

/-- The action of the unbounded operator on its natural domain. -/
def sphericalOperator (m : ℤ) (u : AngularCoefficients) (hu : SphericalDomain m u) :
    AngularCoefficients := ⟨fun n => (sphericalValue m n : ℂ)*u n,hu⟩

@[simp] theorem sphericalOperator_apply (m : ℤ) (u : AngularCoefficients)
    (hu : SphericalDomain m u) (n : ℕ) :
    sphericalOperator m u hu n = (sphericalValue m n : ℂ)*u n := rfl

def uniformlySeparated (m : ℤ) (ν : ℂ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ n, d ≤ ‖ν-(sphericalValue m n : ℂ)‖

theorem separated_iff (m : ℤ) (ν : ℂ) :
    uniformlySeparated m ν ↔ ∀ n, ν ≠ (sphericalValue m n : ℂ) := by
  constructor
  · rintro ⟨d,hd,h⟩ n hn
    simpa [hn] using hd.trans_le (h n)
  · intro h
    obtain ⟨N,hN⟩ := (eventually_atTop.mp ((sphericalValue_tendsto m).eventually
      (eventually_ge_atTop (‖ν‖+1))))
    let a := fun n => ‖ν-(sphericalValue m n : ℂ)‖
    have hpos (n : ℕ) : 0 < a n := norm_pos_iff.mpr (sub_ne_zero.mpr (h n))
    let L := insert 1 ((Finset.range N).image a)
    have hL : L.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
    let d := L.min' hL
    have hDM := Finset.min'_mem L hL
    refine ⟨d,?_,?_⟩
    · dsimp [d]
      rcases Finset.mem_insert.mp hDM with hd|hd
      · rw [hd]; exact zero_lt_one
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hd
        rw [← hj]; exact hpos j
    · intro n
      by_cases hn : n < N
      · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_range.mpr hn)))
      · have hd := Finset.min'_le L 1 (Finset.mem_insert_self _ _)
        apply hd.trans
        have ha := norm_sub_norm_le (sphericalValue m n : ℂ) ν
        rw [Complex.norm_real,Real.norm_of_nonneg (sphericalValue_nonneg m n),norm_sub_rev] at ha
        linarith [hN n (le_of_not_gt hn)]

theorem uniformlySeparated_open (m : ℤ) : IsOpen {ν | uniformlySeparated m ν} := by
  apply Metric.isOpen_iff.mpr
  rintro ν ⟨d,hd,hdm⟩
  refine ⟨d/2,half_pos hd,?_⟩
  intro w hw
  refine ⟨d/2,half_pos hd,fun n => ?_⟩
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have ht := norm_sub_le_norm_sub_add_norm_sub ν w (sphericalValue m n : ℂ)
  rw [norm_sub_rev ν w] at ht
  linarith [hdm n]

end
end ExtremalKerr.AngularSpectral
