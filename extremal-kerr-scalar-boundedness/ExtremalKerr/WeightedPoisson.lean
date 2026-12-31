import ExtremalKerr.WeightedDirichlet

/-! A uniform weight bound for both Poisson kernels on the forbidden interval. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

def poissonDecayRate : ℝ := Real.exp (-1)/32

theorem poisson_decay_rate_pos : 0 < poissonDecayRate := by unfold poissonDecayRate; positivity

def poissonWeightConstant := Real.sqrt (1+Real.exp 1)+2*(1+poissonDecayRate⁻¹)

theorem poisson_weight_constant_pos : 0 < poissonWeightConstant := by
  unfold poissonWeightConstant
  positivity [poisson_decay_rate_pos]

theorem radial_weight_distance {A C y t : ℝ} (hA : 0 < A)
    (hFar : Real.exp 1*(1+radialWeight A C t) < radialWeight A C y) : 1 ≤ |t-y| := by
  by_contra! hh
  have hcomp := radial_weight_lower (C := C) hA.le hh.le
  have hb := mul_le_mul_of_nonneg_left hcomp (Real.exp_nonneg 1)
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hb
  linarith [Real.exp_pos 1]

theorem poisson_weight_of_decay {B B₀ P : ℝ} (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    (hP : 0 ≤ P) (hP₁ : P ≤ 1)
    (hdec : Real.exp 1*(1+B₀) < B → P ≤ (Real.cosh (poissonDecayRate*B))⁻¹) :
    Real.sqrt (1+B)*P ≤ poissonWeightConstant*Real.sqrt (1+B₀) := by
  let c := poissonDecayRate
  have hc : 0 < c := poisson_decay_rate_pos
  have hQ : 0 ≤ Real.sqrt (1+B₀) := Real.sqrt_nonneg _
  have hQ' : 1 ≤ Real.sqrt (1+B₀) := Real.sqrt_one.ge.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right hB₀))
  have hextra : 0 ≤ 2*(1+c⁻¹) := by positivity
  by_cases h : B ≤ Real.exp 1*(1+B₀)
  · have he : 1+B ≤ (1+Real.exp 1)*(1+B₀) := by nlinarith
    have hu := Real.sqrt_le_sqrt he
    rw [Real.sqrt_mul (by positivity : 0 ≤ 1+Real.exp (1:ℝ))] at hu
    have hconst : Real.sqrt (1+Real.exp (1:ℝ)) ≤ poissonWeightConstant :=
      le_add_of_nonneg_right hextra
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hP₁).trans
      (hu.trans (mul_le_mul_of_nonneg_right hconst hQ))
  have hsmall := hdec (lt_of_not_ge h)
  have hs : Real.sqrt (1+B) ≤ 1+B := by
    have hh := sq_le_sq.mp (show Real.sqrt (1+B)^2 ≤ (1+B)^2 by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg B])
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (show 0 ≤ 1+B by positivity)] using hh
  have hcosh : 1+c*B ≤ 2*Real.cosh (c*B) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_nonneg (-(c*B)),Real.add_one_le_exp (c*B)]
  have hx : 1+B ≤ 2*(1+c⁻¹)*Real.cosh (c*B) := by
    have hmul := mul_le_mul_of_nonneg_left hcosh (by positivity : 0 ≤ 1+c⁻¹)
    have hh : (1+c⁻¹)*(1+c*B) = 1+c*B+c⁻¹+B := by
      field_simp [hc.ne']; ring
    rw [hh] at hmul
    nlinarith [mul_nonneg hc.le hB,inv_nonneg.mpr hc.le]
  calc
    _ ≤ (1+B)*(Real.cosh (c*B))⁻¹ := mul_le_mul hs hsmall hP (by positivity)
    _ ≤ 2*(1+c⁻¹) := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.cosh_pos _)).mpr hx
    _ ≤ poissonWeightConstant := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    _ ≤ _ := le_mul_of_one_le_right poisson_weight_constant_pos.le hQ'

namespace DirichletBasis
variable {V : ℝ → ℝ} {a z : ℝ} (D : DirichletBasis V a z)

theorem left_poisson_local_decay {y k : ℝ} (hy : y ∈ Icc a z) (hL : 1 ≤ y-a) (hk : 0 < k)
    (hPot : ∀ t ∈ Icc (y-1/2) (y-1/4), k^2 ≤ V t) :
    D.leftPoisson y ≤ (Real.cosh (k/4))⁻¹ := by
  let u := fun t => D.right (-t)
  let d := fun t => -D.dright (-t)
  let l := -(y-1/4)
  let r := -(y-1/2)
  have hL' : y-1/2 ∈ Icc a z := ⟨by linarith,by linarith [hy.2]⟩
  have hR' : y-1/4 ∈ Icc a z := ⟨by linarith,by linarith [hy.2]⟩
  have hd : 0 ≤ d l := by
    have h := (D.right_bounds.2.2 _ hR').1
    dsimp [d,l]
    rw [neg_neg]
    linarith
  have hV (t : ℝ) (ht : t ∈ Icc l r) : k^2*u t ≤ V (-t)*u t := by
    have ht' : -t ∈ Icc (y-1/2) (y-1/4) := ⟨by have := ht.2; dsimp [r] at this; linarith,
      by have := ht.1; dsimp [l] at this; linarith⟩
    exact mul_le_mul_of_nonneg_right (hPot (-t) ht') (D.right_nonneg
      ⟨hL'.1.trans ht'.1,ht'.2.trans hR'.2⟩)
  have hlen : r-l = 1/4 := by dsimp [r,l]; ring
  obtain ⟨hcomp,_⟩ := hyperbolic_comparison (show l ≤ r by linarith) hk hd
    D.solvesRight.reflect.first D.solvesRight.reflect.second hV
  rw [hlen,← mul_div_assoc,mul_one] at hcomp
  simp only [l,r,neg_neg] at hcomp
  have he : D.right y*Real.cosh (k/4) ≤ D.denom :=
    ((mul_le_mul_of_nonneg_right (D.right_bounds.1 hR' hy (by linarith))
      (Real.cosh_pos _).le).trans hcomp).trans
      (D.right_bounds.1 (left_mem_Icc.mpr D.ordered.le) hL' hL'.1)
  rw [leftPoisson,← one_div]
  apply (le_div_iff₀ (Real.cosh_pos _)).mpr
  rwa [div_mul_eq_mul_div,div_le_one D.denom_pos]

theorem right_poisson_local_decay {y k : ℝ} (hy : y ∈ Icc a z) (hR : 1 ≤ z-y) (hk : 0 < k)
    (hPot : ∀ t ∈ Icc (y+1/4) (y+1/2), k^2 ≤ V t) :
    D.rightPoisson y ≤ (Real.cosh (k/4))⁻¹ := by
  have hL' : y+1/4 ∈ Icc a z := ⟨by linarith [hy.1],by linarith⟩
  have hR' : y+1/2 ∈ Icc a z := ⟨by linarith [hy.1],by linarith⟩
  have hd : 0 ≤ D.dleft (y+1/4) := zero_le_one.trans (D.left_bounds.2.2 _ hL').1
  have hV (t : ℝ) (ht : t ∈ Icc (y+1/4) (y+1/2)) : k^2*D.left t ≤ V t*D.left t :=
    mul_le_mul_of_nonneg_right (hPot t ht) (D.left_nonneg ⟨hL'.1.trans ht.1,ht.2.trans hR'.2⟩)
  obtain ⟨hcomp,_⟩ := hyperbolic_comparison (show y+1/4 ≤ y+1/2 by linarith) hk hd
    D.solvesLeft.first D.solvesLeft.second hV
  rw [show y+1/2-(y+1/4) = 1/4 by ring,← mul_div_assoc,mul_one] at hcomp
  have he : D.left y*Real.cosh (k/4) ≤ D.denom := by
    rw [D.denom_eq_left]
    exact ((mul_le_mul_of_nonneg_right (D.left_bounds.1 hy hL' (by linarith))
      (Real.cosh_pos _).le).trans hcomp).trans
      (D.left_bounds.1 hR' (right_mem_Icc.mpr D.ordered.le) hR'.2)
  rw [rightPoisson,← one_div]
  apply (le_div_iff₀ (Real.cosh_pos _)).mpr
  rwa [div_mul_eq_mul_div,div_le_one D.denom_pos]

end DirichletBasis

theorem weighted_barrier_poisson {A b C μ a z : ℝ} (hA : 0 < A) (hμ : 0 < μ)
    {V : ℝ → ℝ} (hV : ∀ t, V t = μ^2-expProfile A b C t^2) (D : DirichletBasis V a z)
    (hEnds : 0 ≤ C → expProfile A b C a = μ ∧ expProfile A b C z = μ)
    {y : ℝ} (hy : y ∈ Icc a z) :
    Real.sqrt (1+radialWeight A C y)*D.leftPoisson y ≤
      poissonWeightConstant*Real.sqrt (1+radialWeight A C a) ∧
    Real.sqrt (1+radialWeight A C y)*D.rightPoisson y ≤
      poissonWeightConstant*Real.sqrt (1+radialWeight A C z) := by
  let B := radialWeight A C
  let k := (Real.exp (-1)/8)*B y
  have hB (t : ℝ) : 0 < B t := radial_weight_pos hA
  have hk : 0 < k := by dsimp [k]; positivity [hB y]
  have hkr : k/4 = poissonDecayRate*B y := by unfold k poissonDecayRate; ring
  have hRange (t : ℝ) (ht : t ∈ Icc a z) : -μ ≤ expProfile A b C t ∧ expProfile A b C t ≤ μ := by
    have hh := D.nonnegative t ht
    rw [hV] at hh
    have hh' := sq_le_sq.mp (show expProfile A b C t^2 ≤ μ^2 by linarith)
    rw [abs_of_pos hμ] at hh'
    exact abs_le.mp hh'
  obtain ⟨hl,hl₁,hr,hr₁⟩ := D.poisson_bounds hy
  rcases lt_or_ge C 0 with hC|hC
  · have hloc (t : ℝ) (ht₁ : y-1 ≤ t-1/8) (ht₂ : t+1/8 ≤ y+1)
        (hta : a ≤ t-1/8) (htz : t+1/8 ≤ z) : k^2 ≤ V t := by
      have hlt : t-1/8 ∈ Icc a z := ⟨hta,by linarith⟩
      have hrt : t+1/8 ∈ Icc a z := ⟨by linarith,htz⟩
      have hh := negative_profile_floor hA hC (by norm_num : 0 < (1/8:ℝ)) ht₁ ht₂
        (hRange _ hlt).1 (hRange _ hrt).2
      rw [hV]
      convert hh using 1
      dsimp [k,B]
      ring
    constructor
    · apply poisson_weight_of_decay (hB y).le (hB a).le hl hl₁
      intro hf
      have hdist := radial_weight_distance hA hf
      rw [abs_of_nonpos (by linarith [hy.1] : a-y ≤ 0)] at hdist
      have hL : 1 ≤ y-a := by linarith
      have h := D.left_poisson_local_decay hy hL hk (fun t ht =>
        hloc t (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [ht.2,hy.2]))
      rwa [hkr] at h
    · apply poisson_weight_of_decay (hB y).le (hB z).le hr hr₁
      intro hf
      have hdist := radial_weight_distance hA hf
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)] at hdist
      have h := D.right_poisson_local_decay hy hdist hk (fun t ht =>
        hloc t (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1,hy.1]) (by linarith [ht.2]))
      rwa [hkr] at h
  · obtain ⟨hEa,hEz⟩ := hEnds hC
    have he (t : ℝ) : B t = expProfile A b C t-b := by
      simp only [B,radialWeight,expProfile,abs_of_nonneg hC]
      ring
    have hL : B y ≤ B a := by rw [he,he,hEa]; linarith [(hRange y hy).2]
    have hR : B y ≤ B z := by rw [he,he,hEz]; linarith [(hRange y hy).2]
    have hconst : 1 ≤ poissonWeightConstant := by
      unfold poissonWeightConstant
      have hh : 0 ≤ poissonDecayRate⁻¹ := inv_nonneg.mpr poisson_decay_rate_pos.le
      linarith [Real.sqrt_nonneg (1+Real.exp 1)]
    exact ⟨((mul_le_of_le_one_right (Real.sqrt_nonneg _) hl₁).trans
      (Real.sqrt_le_sqrt (by linarith))).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hconst),
      ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hr₁).trans
      (Real.sqrt_le_sqrt (by linarith))).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hconst)⟩

end
end ExtremalKerr.Radial.Entire
