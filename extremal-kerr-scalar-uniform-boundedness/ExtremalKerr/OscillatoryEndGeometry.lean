import ExtremalKerr.OutwardTurningAmplitude
import ExtremalKerr.TurningGeometry

/-! The outward exponential profiles attached to the two real radial ends. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set

def leftProfileSign (C : ℝ) : ℝ := if 0 ≤ C then 1 else -1

theorem left_profile_sign_sq (C : ℝ) : leftProfileSign C ^ 2 = 1 := by
  unfold leftProfileSign
  split <;> norm_num

theorem left_profile_abs (C : ℝ) : (leftProfileSign C)*C = |C| := by
  unfold leftProfileSign
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge (by assumption))]

theorem left_profile_abs_sign (C : ℝ) : |leftProfileSign C| = 1 := by
  unfold leftProfileSign
  split <;> norm_num

theorem outward_right_profile (A b C z t : ℝ) :
    expProfile (A*Real.exp z) b (C*Real.exp (-z)) t = expProfile A b C (t+z) := by
  simp only [expProfile,neg_add,Real.exp_add]
  ring

theorem outward_left_profile (A b C a t : ℝ) :
    expProfile (|C| * Real.exp (-a)) (leftProfileSign C*b) (leftProfileSign C*A*Real.exp a) t =
      leftProfileSign C*expProfile A b C (-t+a) := by
  rw [← left_profile_abs C]
  simp only [expProfile,neg_add,neg_neg,Real.exp_add]
  ring

theorem outward_right_weight (A C z t : ℝ) :
    radialWeight (A*Real.exp z) (C*Real.exp (-z)) t = radialWeight A C (t+z) := by
  simp only [radialWeight,abs_mul,abs_of_pos (Real.exp_pos (-z)),neg_add,Real.exp_add]
  ring

theorem outward_left_weight {A : ℝ} (hA : 0 ≤ A) (C a t : ℝ) :
    radialWeight (|C| * Real.exp (-a)) (leftProfileSign C*A*Real.exp a) t =
      radialWeight A C (-t+a) := by
  simp only [radialWeight,abs_mul,left_profile_abs_sign,abs_of_nonneg hA,
    abs_of_pos (Real.exp_pos a),one_mul,neg_add,neg_neg,Real.exp_add]
  ring

theorem outward_right_product (A C z : ℝ) :
    (A*Real.exp z)*|C*Real.exp (-z)| = A*|C| := by
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ = A*|C| * (Real.exp z*Real.exp (-z)) := by ring
    _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem outward_left_product {A : ℝ} (hA : 0 ≤ A) (C a : ℝ) :
    (|C| * Real.exp (-a))*|leftProfileSign C*A*Real.exp a| = A*|C| := by
  rw [abs_mul,abs_mul,left_profile_abs_sign,abs_of_nonneg hA,abs_of_pos (Real.exp_pos a),one_mul]
  calc
    _ = A*|C| * (Real.exp (-a)*Real.exp a) := by ring
    _ = _ := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

structure OscillatoryEnds (A b C μ : ℝ) where
  left : ℝ
  right : ℝ
  ordered : left ≤ right
  left_data : OutwardTurningData (|C| * Real.exp (-left)) (leftProfileSign C*b)
    (leftProfileSign C*A*Real.exp left) μ
  right_data : OutwardTurningData (A*Real.exp right) b (C*Real.exp (-right)) μ
  profile_bound : left < right → ∀ t ∈ Icc left right, |expProfile A b C t| ≤ μ
  positive_endpoints : left < right → 0 ≤ C →
    expProfile A b C left = μ ∧ expProfile A b C right = μ
  positive_symmetry : 0 < C →
    |C| * Real.exp (-left) = A*Real.exp right ∧
    leftProfileSign C*b = b ∧
    leftProfileSign C*A*Real.exp left = C*Real.exp (-right)

theorem exists_oscillatory_ends {A b C μ : ℝ} (hA : 0 < A) (hC : C ≠ 0)
    (hb : 0 ≤ b) (hμ : 1/2 ≤ μ)
    (hneg : C < 0 → b ≤ 2*μ ∧ -4*A*C ≤ 2*μ^2) :
    Nonempty (OscillatoryEnds A b C μ) := by
  have hμ' : 0 < μ := by linarith
  rcases lt_or_gt_of_ne hC with hn|hp
  · obtain ⟨a,ha⟩ := negative_profile_level (b := b) hA hn (-μ)
    obtain ⟨z,hz⟩ := negative_profile_level (b := b) hA hn μ
    have hm := negative_profile_strictMono (b := b) hA hn
    have haz : a < z := hm.lt_iff_lt.mp (by rw [ha,hz]; linarith)
    have hσ : leftProfileSign C = -1 := ite_eq_right hn.not_ge
    have hleft₀ : |C| * Real.exp (-a)+leftProfileSign C*b+leftProfileSign C*A*Real.exp a = μ := by
      have hh : expProfile (|C| * Real.exp (-a)) (leftProfileSign C*b)
          (leftProfileSign C*A*Real.exp a) 0 = μ := by
        rw [outward_left_profile,neg_zero,zero_add,ha,hσ,neg_one_mul,neg_neg]
      simpa only [expProfile,Real.exp_zero,neg_zero,mul_one] using hh
    have hright₀ : A*Real.exp z+b+C*Real.exp (-z) = μ := hz
    have hgapR : -4*(A*Real.exp z)*(C*Real.exp (-z)) = -4*A*C := by
      have he : Real.exp z*Real.exp (-z) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      nlinarith only [congrArg (fun x : ℝ => (-4*A*C)*x) he]
    have hgapL : -4*(|C| * Real.exp (-a))*(leftProfileSign C*A*Real.exp a) = -4*A*C := by
      have he : Real.exp (-a)*Real.exp a = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
      rw [abs_of_neg hn,hσ]
      nlinarith only [congrArg (fun x : ℝ => (-4*A*C)*x) he]
    have hAbs : |b| ≤ 2*μ := by rw [abs_of_nonneg hb]; exact (hneg hn).1
    have hCL : leftProfileSign C*A*Real.exp a < 0 := by rw [hσ]; nlinarith [mul_pos hA (Real.exp_pos a)]
    have hCR : C*Real.exp (-z) < 0 := mul_neg_of_neg_of_pos hn (Real.exp_pos _)
    refine ⟨⟨a,z,haz.le,?_,?_,?_,fun _ hc => (hn.not_ge hc).elim,fun hc => (hn.not_gt hc).elim⟩⟩
    · have hAL : 0 < |C| * Real.exp (-a) := mul_pos (abs_pos.mpr hC) (Real.exp_pos _)
      exact ⟨hAL,hCL.ne,hCL.le.trans hAL.le,hμ,hleft₀.ge,fun hc => (hCL.not_ge hc).elim,
        fun _ => ⟨hleft₀,by simpa [hσ] using hAbs,by rw [hgapL]; exact (hneg hn).2⟩⟩
    · have hAR : 0 < A*Real.exp z := mul_pos hA (Real.exp_pos _)
      exact ⟨hAR,hCR.ne,hCR.le.trans hAR.le,hμ,hright₀.ge,fun _ => hb,
        fun _ => ⟨hright₀,hAbs,by rw [hgapR]; exact (hneg hn).2⟩⟩
    · intro _ t ht
      exact abs_le.mpr ⟨ha.ge.trans (hm.monotone ht.1), (hm.monotone ht.2).trans hz.le⟩
  · let k := Real.sqrt (A*C)
    let y₀ := Real.log (k/A)
    let r := if μ ≤ b+2*k then 0 else Real.arcosh ((μ-b)/(2*k))
    let a := y₀-r
    let z := y₀+r
    have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos hA hp)
    have hk₂ : k^2 = A*C := Real.sq_sqrt (mul_nonneg hA.le hp.le)
    have hσ : leftProfileSign C = 1 := ite_eq_left hp.le
    have hF (y : ℝ) : expProfile A b C y = b+2*k*Real.cosh (y-y₀) := positive_profile_cosh hA hp y
    have hr (hh : ¬μ ≤ b+2*k) : 0 < r := by
      dsimp only [r]
      rw [ite_eq_right hh]
      exact Real.arcosh_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))
    have hr₀ : 0 ≤ r := by
      by_cases hh : μ ≤ b+2*k
      · simp [r,hh]
      · exact (hr hh).le
    have hv (hh : ¬μ ≤ b+2*k) : b+2*k*Real.cosh r = μ := by
      dsimp only [r]
      rw [ite_eq_right hh,Real.cosh_arcosh ((le_div_iff₀ (by positivity)).mpr (by linarith))]
      field_simp
      ring
    have hE : A*Real.exp y₀ = k := by
      rw [show Real.exp y₀ = k/A from Real.exp_log (div_pos hk hA)]
      field_simp
    have hE' : C*Real.exp (-y₀) = k := by
      rw [Real.exp_neg,show Real.exp y₀ = k/A from Real.exp_log (div_pos hk hA),inv_div]
      apply mul_right_cancel₀ hk.ne'
      rw [mul_assoc,div_mul_cancel₀ _ hk.ne',← sq,hk₂,mul_comm]
    have hAR : A*Real.exp z = k*Real.exp r := by
      change A*Real.exp (y₀+r) = _
      rw [Real.exp_add,← mul_assoc,hE]
    have hCR : C*Real.exp (-z) = k*Real.exp (-r) := by
      change C*Real.exp (-(y₀+r)) = _
      rw [neg_add,Real.exp_add,← mul_assoc,hE']
    have hAL : |C| * Real.exp (-a) = A*Real.exp z := by
      change |C| * Real.exp (-(y₀-r)) = _
      rw [abs_of_pos hp,hAR,show -(y₀-r) = -y₀+r by ring,Real.exp_add,← mul_assoc,hE']
    have hCL : leftProfileSign C*A*Real.exp a = C*Real.exp (-z) := by
      change leftProfileSign C*A*Real.exp (y₀-r) = _
      rw [hσ,one_mul,sub_eq_add_neg,Real.exp_add,← mul_assoc,hE,hCR]
    have hRight : OutwardTurningData (A*Real.exp z) b (C*Real.exp (-z)) μ := by
      have hAR₀ : 0 < A*Real.exp z := mul_pos hA (Real.exp_pos _)
      have hCR₀ : 0 < C*Real.exp (-z) := mul_pos hp (Real.exp_pos _)
      refine ⟨hAR₀,hCR₀.ne',?_,hμ,?_,fun _ => hb,fun hh => (hCR₀.not_ge hh.le).elim⟩
      · rw [hAR,hCR]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk.le
      · change μ ≤ expProfile A b C z
        rw [hF,show z-y₀ = r by dsimp [z]; ring]
        by_cases hh : μ ≤ b+2*k
        · have he := mul_le_mul_of_nonneg_left (Real.one_le_cosh r) (show 0 ≤ 2*k by positivity)
          linarith
        · exact (hv hh).ge
    have hLeft : OutwardTurningData (|C| * Real.exp (-a)) (leftProfileSign C*b)
        (leftProfileSign C*A*Real.exp a) μ := by rw [hAL,hCL,hσ,one_mul]; exact hRight
    have hEnds (hDistinct : a < z) : expProfile A b C a = μ ∧ expProfile A b C z = μ := by
      have hh : ¬μ ≤ b+2*k := by
        intro hsmall
        have he : r = 0 := ite_eq_left hsmall
        dsimp only [a,z] at hDistinct
        linarith
      constructor
      · rw [hF,show a-y₀ = -r by dsimp [a]; ring,Real.cosh_neg,hv hh]
      · rw [hF,show z-y₀ = r by dsimp [z]; ring,hv hh]
    refine ⟨⟨a,z,by dsimp [a,z]; linarith, hLeft,hRight,?_,fun hd _ => hEnds hd,
      fun _ => ⟨hAL,by rw [hσ,one_mul],hCL⟩⟩⟩
    intro hd t ht
    have hmin : 0 < expProfile A b C t := by rw [hF]; positivity [Real.cosh_pos (t-y₀)]
    rw [abs_of_pos hmin,hF,← (hEnds hd).2,hF,show z-y₀ = r by dsimp [z]; ring]
    have htr : |t-y₀| ≤ r := abs_le.mpr ⟨by have := ht.1; dsimp [a] at this; linarith,
      by have := ht.2; dsimp [z] at this; linarith⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.cosh_le_cosh.mpr (htr.trans_eq (abs_of_nonneg hr₀).symm)) (by positivity))

end
end ExtremalKerr.Radial.Entire
