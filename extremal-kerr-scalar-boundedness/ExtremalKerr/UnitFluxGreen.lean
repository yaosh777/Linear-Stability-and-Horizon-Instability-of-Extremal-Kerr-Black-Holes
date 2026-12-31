import ExtremalKerr.RadialGreen
import ExtremalKerr.Wronskian

/-! A uniform same-end kernel bound from a unit-flux connection formula. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex
open scoped ComplexConjugate

theorem conjugate_solves {q w v : ℝ → ℂ} (h : Solves q w v) (hq : ∀ y, (q y).im = 0) :
    Solves q (fun y => conj (w y)) (fun y => conj (v y)) := by
  refine ⟨fun y => (h.first y).star,?_⟩
  intro y
  have hq' : conj (q y) = q y := Complex.ext (by simp) (by simp [hq y])
  have hd := (h.second y).star
  change HasDerivAt (fun t => conj (v t)) (conj (-(q y)*w y)) y at hd
  rwa [map_mul,map_neg,hq'] at hd

theorem conjugate_wronskian (a da : ℂ) :
    wr a da (conj a) (conj da) = -2*I*(current 1 a da:ℂ) := by
  apply Complex.ext
  · simp [wr,current,mul_re,mul_im]
    ring
  · simp [wr,current,mul_re,mul_im]
    ring

theorem connection_first (a da b db : ℂ) (hW : wr a da (conj a) (conj da) ≠ 0) :
    wr b db (conj a) (conj da)/wr a da (conj a) (conj da)*a +
      wr a da b db/wr a da (conj a) (conj da)*conj a = b := by
  field_simp [hW]
  unfold wr
  ring

theorem connection_second (a da b db : ℂ) (hW : wr a da (conj a) (conj da) ≠ 0) :
    wr b db (conj a) (conj da)/wr a da (conj a) (conj da)*da +
      wr a da b db/wr a da (conj a) (conj da)*conj da = db := by
  field_simp [hW]
  unfold wr
  ring

theorem current_connection (A B a da : ℂ) :
    current 1 (A*a+B*conj a) (A*da+B*conj da) =
      (‖A‖^2-‖B‖^2)*current 1 a da := by
  let C := conj A*B*conj a*conj da
  have he : conj (A*a+B*conj a)*(A*da+B*conj da) =
      (normSq A:ℂ)*(conj a*da)+(normSq B:ℂ)*conj (conj a*da)+C+conj C := by
    unfold C
    simp only [normSq_eq_conj_mul_self,map_add,map_mul,conj_conj]
    ring
  unfold current
  simp only [one_mul,he,add_im,mul_im,ofReal_re,ofReal_im,conj_im,zero_mul,add_zero]
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq]
  ring

/-- A single coefficient bound applies at every observation point. -/
theorem connection_bound {q a da b db : ℝ → ℂ} (ha : Solves q a da) (hb : Solves q b db)
    (hq : ∀ y, (q y).im = 0)
    (haJ : |current 1 (a 0) (da 0)| = 1) (hbJ : |current 1 (b 0) (db 0)| = 1)
    {c : ℝ} (hc : 0 < c) (hW : c ≤ ‖wr (a 0) (da 0) (b 0) (db 0)‖) (y : ℝ) :
    ‖b y‖/‖wr (a 0) (da 0) (b 0) (db 0)‖ ≤ (1+1/c)*‖a y‖ := by
  let aC := fun y => conj (a y)
  let daC := fun y => conj (da y)
  let W := wr (a 0) (da 0) (b 0) (db 0)
  let Wa := wr (a 0) (da 0) (aC 0) (daC 0)
  let A := wr (b 0) (db 0) (aC 0) (daC 0)/Wa
  let B := W/Wa
  have hC : Solves q aC daC := conjugate_solves ha hq
  have hWa : ‖Wa‖ = 2 := by
    unfold Wa aC daC
    rw [conjugate_wronskian,norm_mul,norm_mul,norm_neg,norm_I,norm_ofNat,mul_one,
      Complex.norm_real,Real.norm_eq_abs,haJ,mul_one]
  have hWan : Wa ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hWa]
    norm_num
  have he (y : ℝ) : A*a y+B*conj (a y) = b y := by
    unfold A B W Wa
    rw [← wronskian_constant hb hC y 0,← wronskian_constant ha hb y 0,
      ← wronskian_constant ha hC y 0]
    have hWan' : wr (a y) (da y) (aC y) (daC y) ≠ 0 := by
      rwa [wronskian_constant ha hC y 0]
    exact connection_first _ _ _ _ hWan'
  have he' : A*da 0+B*conj (da 0) = db 0 := connection_second _ _ _ _ hWan
  have hdiff : |‖A‖^2-‖B‖^2| = 1 := by
    have hj := current_connection A B (a 0) (da 0)
    rw [he 0,he'] at hj
    have h := congrArg abs hj
    rw [abs_mul,haJ,mul_one,hbJ] at h
    exact h.symm
  have hA : ‖A‖ ≤ 1+‖B‖ := by
    have hs : ‖A‖^2-‖B‖^2 ≤ 1 := (le_abs_self _).trans_eq hdiff
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [norm_nonneg B]
  have hBn : ‖B‖ = ‖W‖/2 := by unfold B; rw [norm_div,hWa]
  have hbn : ‖b y‖ ≤ (1+‖W‖)*‖a y‖ := by
    rw [← he y]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_conj,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith [hBn,hA]
  have hp : 0 < ‖W‖ := hc.trans_le hW
  change ‖b y‖/‖W‖ ≤ _
  calc
    _ ≤ ((1+‖W‖)*‖a y‖)/‖W‖ := div_le_div_of_nonneg_right hbn hp.le
    _ = (1+1/‖W‖)*‖a y‖ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (one_div_le_one_div_of_le hc hW)) (norm_nonneg _)

theorem kernel_same_end {q a da b db : ℝ → ℂ} (ha : Solves q a da) (hb : Solves q b db)
    (hq : ∀ y, (q y).im = 0)
    (haJ : |current 1 (a 0) (da 0)| = 1) (hbJ : |current 1 (b 0) (db 0)| = 1)
    {c : ℝ} (hc : 0 < c) (hW : c ≤ ‖wr (a 0) (da 0) (b 0) (db 0)‖) (y x : ℝ) :
    ‖greenKernel a b (wr (a 0) (da 0) (b 0) (db 0)) y x‖ ≤ (1+1/c)*‖a y‖*‖a x‖ := by
  unfold greenKernel
  rw [norm_div,norm_mul,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (connection_bound ha hb hq haJ hbJ hc hW _) (norm_nonneg _)).trans_eq
  rcases le_total y x with h|h
  · rw [min_eq_left h,max_eq_right h]; ring
  · rw [min_eq_right h,max_eq_left h]; ring

end
end ExtremalKerr.Radial
