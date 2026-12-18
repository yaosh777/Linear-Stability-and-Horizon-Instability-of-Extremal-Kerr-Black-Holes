import ExtremalKerr.BarrierComparison
import ExtremalKerr.EntireEquation

/-! Real fundamental solutions on a finite interval with nonnegative potential. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Set
open scoped Topology

structure RealSolves (V u d : ℝ → ℝ) : Prop where
  first : ∀ y, HasDerivAt u (d y) y
  second : ∀ y, HasDerivAt d (V y*u y) y

theorem RealSolves.cast {q : ℝ → ℂ} {V u d : ℝ → ℝ} (h : RealSolves V u d)
    (hq : ∀ y : ℝ, q y = ((-V y:ℝ):ℂ)) :
    Solves q (fun y => (u y:ℂ)) (fun y => (d y:ℂ)) := by
  refine ⟨fun y => (h.first y).ofReal_comp,?_⟩
  intro y
  apply ((h.second y).ofReal_comp).congr_deriv
  simp [hq]

theorem real_axis_initial_value {q : ℂ → ℂ} (hq : Differentiable ℂ q)
    {V : ℝ → ℝ} (hV : ∀ t : ℝ, q t = ((-V t:ℝ):ℂ)) (a A B : ℝ) :
    ∃ u d, RealSolves V u d ∧ u a = A ∧ d a = B := by
  obtain ⟨F,hF₀,hF⟩ := exists_solution hq (a:ℂ) ((A:ℂ),(B:ℂ))
  let u := fun y : ℝ => (F y).1.re
  let d := fun y : ℝ => (F y).2.re
  have h₁ (y : ℝ) := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt
    (y:ℂ) (hF y)).comp_ofReal
  have h₂ (y : ℝ) := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt
    (y:ℂ) (hF y)).comp_ofReal
  refine ⟨u,d,⟨?_,?_⟩,?_,?_⟩
  · intro y
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (h₁ y)
  · intro y
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (h₂ y)
    change HasDerivAt d (-q (y:ℂ)*(F (y:ℂ)).1).re y at hh
    simpa only [hV,Complex.ofReal_neg,neg_neg,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,u] using hh
  · simp [u,hF₀]
  · simp [d,hF₀]

theorem RealSolves.reflect {V u d : ℝ → ℝ} (h : RealSolves V u d) :
    RealSolves (fun y => V (-y)) (fun y => u (-y)) (fun y => -d (-y)) := by
  constructor <;> intro y
  · convert (h.first (-y)).comp y ((hasDerivAt_id y).neg) using 1
    · rfl
    · ring
  · convert ((h.second (-y)).comp y ((hasDerivAt_id y).neg)).neg using 1
    · rfl
    · ring

theorem RealSolves.positive_left {V u d : ℝ → ℝ} (h : RealSolves V u d)
    {a b : ℝ} (hab : a ≤ b) (hV : ∀ y ∈ Icc a b, 0 ≤ V y)
    (h₀ : u a = 0) (h₁ : d a = 1) :
    MonotoneOn u (Icc a b) ∧ MonotoneOn d (Icc a b) ∧
    ∀ y ∈ Icc a b, 1 ≤ d y ∧ y-a ≤ u y ∧ u y ≤ (y-a)*d y := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr (fun y => (h.first y).continuousAt)
  have hdc : Continuous d := continuous_iff_continuousAt.mpr (fun y => (h.second y).continuousAt)
  have hmonoU (t : ℝ) (hd : ∀ x ∈ interior (Icc a t), 0 ≤ d x) : MonotoneOn u (Icc a t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) huc.continuousOn
      (fun y _ => (h.first y).differentiableAt.differentiableWithinAt) (by
        intro y hy; rw [(h.first y).deriv]; exact hd y hy)
  have hmonoD (t : ℝ) (ht : t ∈ Icc a b) (hu : MonotoneOn u (Icc a t)) :
      MonotoneOn d (Icc a t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdc.continuousOn
      (fun y _ => (h.second y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : y ∈ Icc a t := interior_subset hy
    have hup := hu (left_mem_Icc.mpr ht.1) hy' hy'.1
    rw [h₀] at hup
    rw [(h.second y).deriv]
    exact mul_nonneg (hV y ⟨hy'.1,hy'.2.trans ht.2⟩) hup
  have hpos : ∀ y ∈ Icc a b, 0 ≤ d y := by
    intro y hy
    by_contra! hy'
    let K := Icc a b ∩ d ⁻¹' Iic (1/2)
    have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_Iic.preimage hdc)
    have hNE : K.Nonempty := ⟨y,hy, (show d y ≤ 1/2 by linarith)⟩
    obtain ⟨t,ht,hmin⟩ := hK.exists_isMinOn hNE continuous_id.continuousOn
    have htm : t ∈ Icc a b := ht.1
    have hdt : d t ≤ 1/2 := ht.2
    have hdu (x : ℝ) (hx : x ∈ interior (Icc a t)) : 0 ≤ d x := by
      rw [interior_Icc] at hx
      by_contra! hd
      have hxK : x ∈ K := ⟨⟨hx.1.le,hx.2.le.trans htm.2⟩,show d x ≤ 1/2 by linarith⟩
      exact (not_le_of_gt hx.2) (hmin hxK)
    have hh := hmonoD t htm (hmonoU t hdu) (left_mem_Icc.mpr htm.1)
      (right_mem_Icc.mpr htm.1) htm.1
    rw [h₁] at hh
    linarith
  have hum := hmonoU b (fun y hy => hpos y (interior_subset hy))
  have hdm := hmonoD b (right_mem_Icc.mpr hab) hum
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  refine ⟨hum,hdm,fun y hy => ⟨?_,?_⟩⟩
  · simpa only [h₁] using hdm ha hy hy.1
  · rcases hy.1.eq_or_lt with he|he
    · rw [← he,h₀,sub_self,zero_mul]
      exact ⟨le_rfl,le_rfl⟩
    obtain ⟨t,ht,hmean⟩ := exists_hasDerivAt_eq_slope u d he
      (fun x _ => (h.first x).continuousAt.continuousWithinAt) (fun x _ => h.first x)
    have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2.le.trans hy.2⟩
    have hdt₀ := hdm ha ht' ht.1.le
    have hdt₁ := hdm ht' hy ht.2.le
    rw [h₁,hmean,h₀,sub_zero] at hdt₀
    rw [hmean,h₀,sub_zero] at hdt₁
    exact ⟨by have := (le_div_iff₀ (sub_pos.mpr he)).mp hdt₀; linarith,
      (div_le_iff₀ (sub_pos.mpr he)).mp hdt₁ |>.trans_eq (mul_comm _ _)⟩

theorem RealSolves.positive_right {V u d : ℝ → ℝ} (h : RealSolves V u d)
    {a b : ℝ} (hab : a ≤ b) (hV : ∀ y ∈ Icc a b, 0 ≤ V y)
    (h₀ : u b = 0) (h₁ : d b = -1) :
    AntitoneOn u (Icc a b) ∧ MonotoneOn d (Icc a b) ∧
    ∀ y ∈ Icc a b, d y ≤ -1 ∧ b-y ≤ u y ∧ u y ≤ (b-y)*(-d y) := by
  have hVr (y : ℝ) (hy : y ∈ Icc (-b) (-a)) : 0 ≤ V (-y) :=
    hV (-y) ⟨by have := hy.2; linarith,by have := hy.1; linarith⟩
  obtain ⟨hu,hd,hb⟩ := h.reflect.positive_left (neg_le_neg hab) hVr
    (by simpa only [neg_neg] using h₀) (by simp [h₁])
  have hr (y : ℝ) (hy : y ∈ Icc a b) : -y ∈ Icc (-b) (-a) :=
    ⟨neg_le_neg hy.2,neg_le_neg hy.1⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    simpa only [neg_neg] using hu (hr y hy) (hr x hx) (neg_le_neg hxy)
  · intro x hx y hy hxy
    simpa only [neg_neg,neg_le_neg_iff] using hd (hr y hy) (hr x hx) (neg_le_neg hxy)
  · intro y hy
    have hh := hb (-y) (hr y hy)
    simp only [neg_neg,neg_sub_neg] at hh
    exact ⟨by linarith only [hh.1],hh.2⟩

end
end ExtremalKerr.Radial.Entire
