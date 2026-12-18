import ExtremalKerr.Current
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A weighted square-integrability criterion for vanishing endpoint Wronskians. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology

/-- Small comparison states at an end force a finite Wronskian limit to vanish.
The unit-interval test needs only a bound for the field itself in the weighted norm. -/
theorem wronskian_limit_zero_of_weighted_segments {h dh u v : ℝ → ℂ} {w : ℝ → ℝ} {W : ℂ}
    (hh : ∀ t, HasDerivAt h (dh t) t) (hdc : Continuous dh)
    (hu : ∀ t, HasDerivAt u (v t) t) (hvc : Continuous v)
    (hw : ∀ t, 0 < w t) (hi : Integrable fun t => ‖(w t : ℂ) * u t‖ ^ 2)
    (htail : ∀ ε > 0, ∃ a : ℝ, ∀ t ∈ Icc a (a+1),
      ‖h t‖ / w t ≤ ε ∧ ‖dh t‖ / w t ≤ ε ∧ ‖wr (h t) (dh t) (u t) (v t)-W‖ ≤ ε) :
    W = 0 := by
  let ρ : ℝ → ℝ := fun t => ‖(w t : ℂ) * u t‖ ^ 2
  let K : ℝ := 3 * (1 + ∫ t, ρ t) + 1
  have hK : 0 < K := by
    have hρ₀ : 0 ≤ ∫ t, ρ t := integral_nonneg (fun _ => sq_nonneg _)
    dsimp only [K]
    linarith
  by_contra hn
  let ε := ‖W / 6‖ / (2*K)
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (div_ne_zero hn (by norm_num))) (by positivity)
  obtain ⟨a,ha⟩ := htail ε hε
  let z : ℝ → ℂ := fun t => (t:ℂ) - a
  let χ : ℝ → ℂ := fun t => z t * (1-z t)
  let dχ : ℝ → ℂ := fun t => 1-2*z t
  let p : ℝ → ℂ := fun t => z t ^ 2 / 2 - z t ^ 3 / 3
  let F₀ : ℝ → ℂ := fun t => (dχ t * h t + 2*χ t * dh t) * u t
  let F : ℝ → ℂ := fun t => F₀ t + χ t*(wr (h t) (dh t) (u t) (v t)-W)
  have hz (t : ℝ) : HasDerivAt z 1 t := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    simpa [z] using hd.sub_const (a:ℂ)
  have hχ (t : ℝ) : HasDerivAt χ (dχ t) t := by
    convert (hz t).mul ((hasDerivAt_const t (1:ℂ)).sub (hz t)) using 1
    dsimp [dχ]
    ring
  have hp (t : ℝ) : HasDerivAt p (χ t) t := by
    convert (((hz t).pow 2).div_const 2).sub (((hz t).pow 3).div_const 3) using 1
    dsimp [χ]
    ring
  have hF : Continuous F := by
    have hz' : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
    have hh' : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
    have hu' : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
    unfold F F₀ wr dχ χ
    fun_prop
  have hId (t : ℝ) : HasDerivAt (fun s => χ s * h s * u s - W*p s) (F t) t := by
    convert (((hχ t).mul (hh t)).mul (hu t)).sub ((hp t).const_mul W) using 1
    dsimp [F,F₀,wr]
    ring
  have hI : (∫ t in a..a+1, F t) = -(W / 6) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hId t) (hF.intervalIntegrable a (a+1))]
    simp [χ,p,z,ofReal_add]
    ring
  have hab : a ≤ a+1 := by linarith
  have hB (t : ℝ) (ht : t ∈ Icc a (a+1)) : ‖F t‖ ≤ 3*ε*(1+ρ t)+ε := by
    obtain ⟨hhw,hdw,hW⟩ := ha t ht
    have hh₁ : ‖h t‖ ≤ ε*w t := (div_le_iff₀ (hw t)).mp hhw
    have hd₁ : ‖dh t‖ ≤ ε*w t := (div_le_iff₀ (hw t)).mp hdw
    have hz₀ : 0 ≤ t-a := sub_nonneg.mpr ht.1
    have hz₁ : t-a ≤ 1 := by linarith [ht.2]
    have hzR : z t = ((t-a : ℝ):ℂ) := by simp [z]
    have hχ₁ : ‖χ t‖ ≤ 1 := by
      dsimp only [χ]
      rw [norm_mul,hzR,← ofReal_one,← ofReal_sub,norm_real,norm_real,
        Real.norm_of_nonneg hz₀,Real.norm_of_nonneg (sub_nonneg.mpr hz₁)]
      nlinarith [sq_nonneg (t-a)]
    have hdχ₁ : ‖dχ t‖ ≤ 1 := by
      dsimp only [dχ]
      rw [hzR,← ofReal_ofNat,← ofReal_mul,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hρ : ‖(w t:ℂ) * u t‖ ≤ 1 + ρ t := by
      dsimp only [ρ]
      nlinarith [sq_nonneg (‖(w t:ℂ) * u t‖ - 1)]
    have hM₁ := mul_le_mul hdχ₁ hh₁ (norm_nonneg _) zero_le_one
    have hM₂ := mul_le_mul hχ₁ hd₁ (norm_nonneg _) zero_le_one
    calc
      ‖F t‖ ≤ ‖F₀ t‖ + ε := by
        apply (norm_add_le _ _).trans
        apply add_le_add_right
        rw [norm_mul]
        exact (mul_le_mul hχ₁ hW (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
      _ ≤ (‖dχ t‖ * ‖h t‖ + 2*(‖χ t‖ * ‖dh t‖)) * ‖u t‖ + ε := by
        apply add_le_add_left
        dsimp only [F₀]
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa [norm_mul,mul_assoc] using norm_add_le (dχ t * h t) (2*χ t*dh t)
      _ ≤ (3*ε*w t)*‖u t‖ + ε := by
        gcongr
        linarith
      _ = 3*ε*‖(w t:ℂ) * u t‖ + ε := by
        rw [norm_mul,norm_real,Real.norm_of_nonneg (hw t).le,mul_assoc]
      _ ≤ 3*ε*(1+ρ t)+ε := add_le_add_left (mul_le_mul_of_nonneg_left hρ (by positivity)) ε
  have hconst : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a (a+1) :=
    intervalIntegrable_const
  have hρi : IntervalIntegrable ρ volume a (a+1) := hi.intervalIntegrable
  have hJ : (∫ t in a..a+1, ρ t) ≤ ∫ t, ρ t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  have hbound : ‖W/6‖ ≤ ε*K := calc
    ‖W/6‖ = ‖∫ t in a..a+1, F t‖ := by rw [hI,norm_neg]
    _ ≤ ∫ t in a..a+1, ‖F t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..a+1, 3*ε*(1+ρ t)+ε :=
      intervalIntegral.integral_mono_on hab (hF.norm.intervalIntegrable a (a+1))
        (((hconst.add hρi).const_mul _).add intervalIntegrable_const) hB
    _ ≤ ε*K := by
      rw [intervalIntegral.integral_add ((hconst.add hρi).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_add hconst hρi]
      simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one]
      have hh₁ : (a+1)-a = 1 := by ring
      rw [hh₁,one_mul]
      calc
        3*ε*(1+∫ t in a..a+1, ρ t)+ε ≤ 3*ε*(1+∫ t, ρ t)+ε := by gcongr
        _ = ε*K := by dsimp [K]; ring
  have hWpos : 0 < ‖W/6‖ := norm_pos_iff.mpr (div_ne_zero hn (by norm_num))
  have hHalf : ε*K = ‖W/6‖ / 2 := by
    dsimp only [ε]
    field_simp
  rw [hHalf] at hbound
  linarith

/-- A conserved Wronskian subject to the weighted endpoint condition is zero. -/
theorem wronskian_zero_of_weighted_segments {q h dh u v : ℝ → ℂ} {w : ℝ → ℝ}
    (hh : Solves q h dh) (hu : Solves q u v) (hw : ∀ t, 0 < w t)
    (hi : Integrable fun t => ‖(w t : ℂ) * u t‖ ^ 2)
    (htail : ∀ ε > 0, ∃ a : ℝ, ∀ t ∈ Icc a (a+1),
      ‖h t‖ / w t ≤ ε ∧ ‖dh t‖ / w t ≤ ε) (y : ℝ) :
    wr (h y) (dh y) (u y) (v y) = 0 := by
  apply wronskian_limit_zero_of_weighted_segments hh.first
    (continuous_iff_continuousAt.mpr fun t => (hh.second t).continuousAt) hu.first
    (continuous_iff_continuousAt.mpr fun t => (hu.second t).continuousAt) hw hi
  intro ε hε
  obtain ⟨a,ha⟩ := htail ε hε
  refine ⟨a,fun t ht => ⟨(ha t ht).1,(ha t ht).2,?_⟩⟩
  rw [wronskian_constant hh hu t y,sub_self,norm_zero]
  exact hε.le

/-- A weighted field gives zero Wronskian limit at either radial end where
the comparison state divided by the weight tends to zero. -/
theorem wronskian_limit_zero_of_weighted_end {h dh u v : ℝ → ℂ} {w : ℝ → ℝ} {W : ℂ}
    (hh : ∀ t, HasDerivAt h (dh t) t) (hdc : Continuous dh)
    (hu : ∀ t, HasDerivAt u (v t) t) (hvc : Continuous v)
    (hw : ∀ t, 0 < w t) (hi : Integrable fun t => ‖(w t : ℂ) * u t‖ ^ 2)
    {l : Filter ℝ} (hl : l = atBot ∨ l = atTop)
    (h₁ : Tendsto (fun t => ‖h t‖ / w t) l (𝓝 0))
    (h₂ : Tendsto (fun t => ‖dh t‖ / w t) l (𝓝 0))
    (hW : Tendsto (fun t => wr (h t) (dh t) (u t) (v t)) l (𝓝 W)) : W = 0 := by
  apply wronskian_limit_zero_of_weighted_segments hh hdc hu hvc hw hi
  intro ε hε
  have h₃ : Tendsto (fun t => ‖wr (h t) (dh t) (u t) (v t)-W‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hW.sub (tendsto_const_nhds (x := W))).norm
  have hb : ∀ᶠ t in l, ‖h t‖ / w t ≤ ε ∧ ‖dh t‖ / w t ≤ ε ∧
      ‖wr (h t) (dh t) (u t) (v t)-W‖ ≤ ε :=
    (h₁.eventually (eventually_le_nhds hε)).and
      ((h₂.eventually (eventually_le_nhds hε)).and (h₃.eventually (eventually_le_nhds hε)))
  rcases hl with rfl | rfl
  · obtain ⟨A,hA⟩ := eventually_atBot.mp hb
    exact ⟨A-1,fun t ht => hA t (by linarith [ht.2])⟩
  · obtain ⟨A,hA⟩ := eventually_atTop.mp hb
    exact ⟨A,fun t ht => hA t ht.1⟩

/-- Either radial end supplies the short intervals required by the test. -/
theorem wronskian_zero_of_weighted_end {q h dh u v : ℝ → ℂ} {w : ℝ → ℝ}
    (hh : Solves q h dh) (hu : Solves q u v) (hw : ∀ t, 0 < w t)
    (hi : Integrable fun t => ‖(w t : ℂ) * u t‖ ^ 2)
    (htail : ∃ l : Filter ℝ, (l = atBot ∨ l = atTop) ∧
      Tendsto (fun t => ‖h t‖ / w t) l (𝓝 0) ∧
      Tendsto (fun t => ‖dh t‖ / w t) l (𝓝 0))
    (y : ℝ) : wr (h y) (dh y) (u y) (v y) = 0 := by
  apply wronskian_zero_of_weighted_segments hh hu hw hi _ y
  obtain ⟨l,hl,h₁,h₂⟩ := htail
  intro ε hε
  have hb : ∀ᶠ t in l, ‖h t‖ / w t ≤ ε ∧ ‖dh t‖ / w t ≤ ε :=
    (h₁.eventually (eventually_le_nhds hε)).and (h₂.eventually (eventually_le_nhds hε))
  rcases hl with rfl | rfl
  · obtain ⟨A,hA⟩ := eventually_atBot.mp hb
    exact ⟨A-1,fun t ht => hA t (by linarith [ht.2])⟩
  · obtain ⟨A,hA⟩ := eventually_atTop.mp hb
    exact ⟨A,fun t ht => hA t ht.1⟩

end
end ExtremalKerr.Radial
