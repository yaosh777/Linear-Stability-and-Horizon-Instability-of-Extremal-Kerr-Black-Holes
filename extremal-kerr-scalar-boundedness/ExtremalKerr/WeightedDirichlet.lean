import ExtremalKerr.DirichletBarrier
import ExtremalKerr.BarrierWeight

/-! Uniform weighted estimates for the Dirichlet Green function inside the barrier. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

def barrierComparisonRate : ℝ := Real.exp (-2)/2

theorem barrier_comparison_rate_pos : 0 < barrierComparisonRate := by
  unfold barrierComparisonRate
  positivity

theorem profile_diagonal_floor {A b C μ a z y t : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hμ : 0 < μ) (hy : y ∈ Icc a z) (hBig : 1 ≤ radialWeight A C y)
    (hrange : ∀ x ∈ Icc a z, |expProfile A b C x| ≤ μ)
    (ht : |t-y| ≤ (Real.sqrt (radialWeight A C y))⁻¹)
    (htL : t-(Real.sqrt (radialWeight A C y))⁻¹ ∈ Icc a z)
    (htR : t+(Real.sqrt (radialWeight A C y))⁻¹ ∈ Icc a z) :
    (barrierComparisonRate*Real.sqrt (radialWeight A C y))^2 ≤ μ^2-expProfile A b C t^2 := by
  let B := radialWeight A C y
  let p := Real.sqrt B
  let r := p⁻¹
  let U := Real.exp (-2)
  have hB : 0 < B := by change 1 ≤ B at hBig; linarith
  have hp : 0 < p := Real.sqrt_pos.mpr hB
  have hp₂ : p^2 = B := Real.sq_sqrt hB.le
  have hpr : 1 ≤ p := by
    have h := sq_le_sq.mp (show (1:ℝ)^2 ≤ p^2 by rw [hp₂]; simpa only [one_pow] using hBig)
    simpa only [abs_one,abs_of_pos hp] using h
  have hr : 0 < r := inv_pos.mpr hp
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ hpr
  have hUB : 0 < U := Real.exp_pos _
  have hU₁ : U ≤ 1 := by dsimp [U]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have ht' := abs_le.mp ht
  have hfloorL := (abs_le.mp (hrange _ htL)).1
  have hfloorR := (abs_le.mp (hrange _ htR)).2
  rcases lt_or_ge C 0 with hC|hC
  · have hlo : y-2 ≤ t-r := by have hh : -r ≤ t-y := ht'.1; linarith
    have hhi : t+r ≤ y+2 := by have := ht'.2; change t-y ≤ r at this; linarith
    have hlow := negative_profile_floor hA hC hr hlo hhi hfloorL hfloorR
    have he : r*(U*B) = U*p := by dsimp [r]; rw [← hp₂]; field_simp
    change (r*(U*B))^2 ≤ _ at hlow
    rw [he] at hlow
    apply le_trans _ hlow
    apply pow_le_pow_left₀ (by positivity [barrier_comparison_rate_pos])
    change U/2*p ≤ U*p
    nlinarith
  · have hBμ : B ≤ μ := by
      have hF := (abs_le.mp (hrange y hy)).2
      dsimp only [B,radialWeight]
      rw [abs_of_nonneg hC]
      unfold expProfile at hF
      linarith
    have hbt : U*B ≤ radialWeight A C t := radial_weight_lower hA.le (ht.trans (hr'.trans (by norm_num)))
    have hx := positive_profile_floor hA hC hb hμ.le hr.le (abs_le.mp (hrange _ htL)).2 hfloorR
    have hBr : B*r^2 = 1 := by dsimp [r]; rw [← hp₂,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hp.ne')]
    have hpV : U*B/2 ≤ μ^2-expProfile A b C t^2 := by
      have hle := mul_le_mul_of_nonneg_right hbt (sq_nonneg r)
      rw [mul_assoc,hBr,mul_one] at hle
      have hl' : U/2 ≤ radialWeight A C t*r^2/2 := by linarith
      have hh := mul_le_mul hBμ hl' (by positivity) hμ.le
      convert hh.trans hx using 1
      ring
    apply le_trans _ hpV
    change (U/2*p)^2 ≤ U*B/2
    rw [mul_pow,hp₂]
    rw [show U*B/2 = (U/2)*B by ring]
    apply mul_le_mul_of_nonneg_right _ hB.le
    nlinarith [mul_le_mul_of_nonneg_left hU₁ hUB.le]

def dirichletWeightConstant :=
  4+2*Real.cosh barrierComparisonRate/(barrierComparisonRate*Real.sinh barrierComparisonRate)

theorem dirichlet_weight_constant_pos : 0 < dirichletWeightConstant := by
  unfold dirichletWeightConstant
  have hs := Real.sinh_pos_iff.mpr barrier_comparison_rate_pos
  positivity [Real.cosh_pos barrierComparisonRate, barrier_comparison_rate_pos]

theorem weighted_green_dirichlet {A b C μ a z : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (hμ : 0 < μ)
    {V : ℝ → ℝ} (hV : ∀ t, V t = μ^2-expProfile A b C t^2) (D : DirichletBasis V a z)
    {y x : ℝ} (hy : y ∈ Icc a z) (hx : x ∈ Icc a z) :
    Real.sqrt (1+radialWeight A C y)*D.green y x ≤ dirichletWeightConstant*(1+(z-a)) := by
  let B := radialWeight A C y
  let p := Real.sqrt B
  let r := p⁻¹
  let Q := Real.sqrt (1+B)
  let c := barrierComparisonRate
  have hB : 0 < B := radial_weight_pos hA
  have hp : 0 < p := Real.sqrt_pos.mpr hB
  have hp₂ : p^2 = B := Real.sq_sqrt hB.le
  have hr : 0 < r := inv_pos.mpr hp
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hQ₂ : Q^2 = 1+B := Real.sq_sqrt (by positivity)
  have hrange (t : ℝ) (ht : t ∈ Icc a z) : |expProfile A b C t| ≤ μ := by
    have hm := D.nonnegative t ht
    rw [hV] at hm
    have ha := sq_le_sq.mp (show expProfile A b C t^2 ≤ μ^2 by linarith)
    rwa [abs_of_pos hμ] at ha
  have hDist := D.green_le_end_distances hy hx
  have hK := (D.green_le_diagonal hy hx).1
  have hWidth := sub_pos.mpr D.ordered
  have hConst : 4 ≤ dirichletWeightConstant := by
    have hc := barrier_comparison_rate_pos
    have hpos : 0 ≤ 2*Real.cosh c/(c*Real.sinh c) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.cosh_pos c).le)
        (mul_nonneg hc.le (Real.sinh_pos_iff.mpr hc).le)
    exact le_add_of_nonneg_right hpos
  change Q*D.green y x ≤ _
  by_cases hB₁ : B ≤ 1
  · have hQ' : Q ≤ 2 := by
      have hqs : Q^2 ≤ (2:ℝ)^2 := by linarith
      simpa only [abs_of_nonneg hQ,abs_of_pos (by norm_num : (0:ℝ)<2)] using sq_le_sq.mp hqs
    have hk' : D.green y x ≤ z-a := (hDist.trans (min_le_left _ _)).trans (by linarith [hy.2])
    calc
      _ ≤ 2*(z-a) := mul_le_mul hQ' hk' hK (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ dirichletWeightConstant-4 by linarith) hWidth.le]
  have hBig : 1 ≤ B := (lt_of_not_ge hB₁).le
  have hQ' : Q ≤ 2*p := by
    have hqs : Q^2 ≤ (2*p)^2 := by nlinarith
    simpa only [abs_of_nonneg hQ,abs_of_pos (show 0 < 2*p by positivity)] using sq_le_sq.mp hqs
  have hCommon : Q*(2*r) ≤ 4 := by
    have h := mul_le_mul_of_nonneg_right hQ' (show 0 ≤ 2*r by positivity)
    have hrp : p*r = 1 := mul_inv_cancel₀ hp.ne'
    linarith only [h, congrArg (fun s : ℝ => 4*s) hrp]
  have hLarge : 4 ≤ dirichletWeightConstant*(1+(z-a)) := by
    have h := mul_le_mul_of_nonneg_right hConst (show 0 ≤ 1+(z-a) by linarith)
    linarith
  by_cases hdist : min (y-a) (z-y) ≤ 2*r
  · exact (mul_le_mul_of_nonneg_left (hDist.trans hdist) hQ).trans (hCommon.trans hLarge)
  have hL := (min_le_left (y-a) (z-y))
  have hR := (min_le_right (y-a) (z-y))
  have hFar := lt_of_not_ge hdist
  have hLeft := hFar.trans_le hL
  have hRight := hFar.trans_le hR
  have hc := barrier_comparison_rate_pos
  let k := c*p
  have hk : 0 < k := mul_pos hc hp
  have hkr : k*r = c := by dsimp only [k,r]; rw [mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  have hf (t : ℝ) (ht : t ∈ Icc (y-r) y) : k^2 ≤ V t := by
    rw [hV]
    exact profile_diagonal_floor hA hb hμ hy hBig hrange
      (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      ⟨by linarith [ht.1],by linarith [ht.2,hy.2]⟩
      ⟨by linarith [ht.1,hy.1],by linarith [ht.2]⟩
  have hya : a ≤ y-r := by linarith
  have hF := D.green_le_of_left_potential hy hx hk hr hya hf
  rw [hkr] at hF
  have hs := Real.sinh_pos_iff.mpr hc
  have hProduct := mul_le_mul hQ' hF hK (show 0 ≤ 2*p by positivity)
  have hc' : 0 ≤ 2*Real.cosh c/(c*Real.sinh c) := by positivity [Real.cosh_pos c]
  calc
    _ ≤ (2*p)*(Real.cosh c/(k*Real.sinh c)) := hProduct
    _ = 2*Real.cosh c/(c*Real.sinh c) := by dsimp only [k]; field_simp
    _ ≤ dirichletWeightConstant := le_add_of_nonneg_left (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right dirichlet_weight_constant_pos.le (by linarith)

end
end ExtremalKerr.Radial.Entire
