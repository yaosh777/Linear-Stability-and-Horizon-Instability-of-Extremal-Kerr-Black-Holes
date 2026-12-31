import ExtremalKerr.KerrWronskianBound
import ExtremalKerr.UnitFluxGreen

/-! Unit-flux normalization and same-end Green bounds for bounded real frequencies. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex

def unitFluxScale (k : ℝ) : ℂ := (Real.sqrt |k| : ℂ)⁻¹

theorem norm_unitFluxScale (k : ℝ) : ‖unitFluxScale k‖ = (Real.sqrt |k|)⁻¹ := by
  rw [unitFluxScale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem unit_current {k : ℝ} {u v : ℂ} (hk : k ≠ 0) (h : |current 1 u v| = |k|) :
    |current 1 (unitFluxScale k*u) (unitFluxScale k*v)| = 1 := by
  have hc := current_connection (unitFluxScale k) 0 u v
  simp only [zero_mul,add_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hc
  rw [hc,abs_mul,abs_of_nonneg (sq_nonneg _),h,norm_unitFluxScale,inv_pow,Real.sq_sqrt (abs_nonneg _)]
  exact inv_mul_cancel₀ (abs_ne_zero.mpr hk)

theorem scaled_solves {q u v : ℝ → ℂ} (h : Solves q u v) (A : ℂ) :
    Solves q (fun y => A*u y) (fun y => A*v y) := by
  refine ⟨fun y => (h.first y).const_mul A,?_⟩
  intro y
  apply ((h.second y).const_mul A).congr_deriv
  ring

theorem normalized_wr {ω κ : ℝ} {a da b db : ℂ} (hω : ω ≠ 0) (hk : κ ≠ 0) {C : ℝ}
    (hC : C*Real.sqrt (|ω| * |κ|) ≤ ‖wr a da b db‖) :
    C ≤ ‖wr (unitFluxScale κ*a) (unitFluxScale κ*da)
      (unitFluxScale ω*b) (unitFluxScale ω*db)‖ := by
  have hSω := Real.sqrt_pos.mpr (abs_pos.mpr hω)
  have hSk := Real.sqrt_pos.mpr (abs_pos.mpr hk)
  have h := mul_pos hSk hSω
  have hscale : wr (unitFluxScale κ*a) (unitFluxScale κ*da)
      (unitFluxScale ω*b) (unitFluxScale ω*db) =
      unitFluxScale κ*unitFluxScale ω*wr a da b db := by unfold wr; ring
  rw [hscale,norm_mul,norm_mul,norm_unitFluxScale,norm_unitFluxScale,← mul_inv,
    mul_comm ((Real.sqrt |κ| * Real.sqrt |ω|)⁻¹),← div_eq_mul_inv,le_div_iff₀ h]
  rwa [mul_comm (Real.sqrt |κ|), ← Real.sqrt_mul (abs_nonneg ω)]

theorem kernel_other_end {q a da b db : ℝ → ℂ} (ha : Solves q a da) (hb : Solves q b db)
    (hq : ∀ y, (q y).im = 0)
    (haJ : |current 1 (a 0) (da 0)| = 1) (hbJ : |current 1 (b 0) (db 0)| = 1)
    {C : ℝ} (hC : 0 < C) (hW : C ≤ ‖wr (a 0) (da 0) (b 0) (db 0)‖) (y x : ℝ) :
    ‖greenKernel a b (wr (a 0) (da 0) (b 0) (db 0)) y x‖ ≤ (1+1/C)*‖b y‖*‖b x‖ := by
  have he : wr (b 0) (db 0) (a 0) (da 0) = -wr (a 0) (da 0) (b 0) (db 0) := by unfold wr; ring
  have hn : ‖wr (b 0) (db 0) (a 0) (da 0)‖ = ‖wr (a 0) (da 0) (b 0) (db 0)‖ := by rw [he,norm_neg]
  have hu := connection_bound hb ha hq hbJ haJ hC (by rwa [hn]) (min y x)
  rw [hn] at hu
  unfold greenKernel
  rw [norm_div,norm_mul,mul_comm ‖a (min y x)‖ ‖b (max y x)‖,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq
  rcases le_total y x with h|h
  · rw [min_eq_left h,max_eq_right h]; ring
  · rw [min_eq_right h,max_eq_left h]; ring

/-- For bounded noncritical real frequencies the Green kernel is controlled by
the product of either same-end unit-flux solution evaluated at the two points. -/
theorem bounded_real_kernel {M K : ℝ} (hM : 0 < M) (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧
      ∀ m E S ω : ℝ, 0 ≤ E → 0 ≤ S → S ≤ 1 → ω ≠ 0 → realKappa M m ω ≠ 0 →
        |m| ≤ K → |ω| ≤ K → ‖angularValue M m E S (ω:ℂ)‖ ≤ K →
        ∃ (H : HorizonEnd M m E S (ω:ℂ)) (G : InfinityEnd M m E S (ω:ℂ)),
          let a := fun y => unitFluxScale (realKappa M m ω)*(onAxis H.state y).1
          let da := fun y => unitFluxScale (realKappa M m ω)*(onAxis H.state y).2
          let b := fun y => unitFluxScale ω*(onAxis G.state y).1
          let db := fun y => unitFluxScale ω*(onAxis G.state y).2
          let W := wr (a 0) (da 0) (b 0) (db 0)
          c ≤ ‖W‖ ∧ ∀ x y, ‖greenKernel a b W y x‖ ≤ (1+1/c)*‖a y‖*‖a x‖ ∧
            ‖greenKernel a b W y x‖ ≤ (1+1/c)*‖b y‖*‖b x‖ := by
  obtain ⟨c,hc,h⟩ := bounded_parameter_wronskian hM hK
  refine ⟨c,hc,?_⟩
  intro m E S ω hE hS₀ hS hω hk hm hωK hlam
  have hk' : kappa M m (ω:ℂ) ≠ 0 := by rw [kappa_real]; exact ofReal_ne_zero.mpr hk
  obtain ⟨H,G,hW⟩ := h m E S (ω:ℂ) hE hS₀ hS (by simp) (ofReal_ne_zero.mpr hω) hk' hm
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hωK) hlam
  let a := fun y => unitFluxScale (realKappa M m ω)*(onAxis H.state y).1
  let da := fun y => unitFluxScale (realKappa M m ω)*(onAxis H.state y).2
  let b := fun y => unitFluxScale ω*(onAxis G.state y).1
  let db := fun y => unitFluxScale ω*(onAxis G.state y).2
  have ha : Solves (axisQ M m E S (ω:ℂ)) a da := scaled_solves (axis_solves H) _
  have hb : Solves (axisQ M m E S (ω:ℂ)) b db := scaled_solves (axis_solves G) _
  obtain ⟨hH,hG⟩ := real_current_values hω hk H G 0
  have haJ : |current 1 (a 0) (da 0)| = 1 := unit_current hk (by rw [hH,abs_neg])
  have hbJ : |current 1 (b 0) (db 0)| = 1 := unit_current hω (by rw [hG])
  have hC : c ≤ ‖wr (a 0) (da 0) (b 0) (db 0)‖ := by
    have hw := hW 0
    have hkn : ‖kappa M m (ω:ℂ)‖ = |realKappa M m ω| := by rw [kappa_real,Complex.norm_real,Real.norm_eq_abs]
    rw [hkn,Complex.norm_real,Real.norm_eq_abs] at hw
    exact normalized_wr hω hk hw
  refine ⟨H,G,hC,fun x y => ⟨?_,?_⟩⟩
  · exact kernel_same_end ha hb (axisQ_real M m E S ω) haJ hbJ hc hC y x
  · exact kernel_other_end ha hb (axisQ_real M m E S ω) haJ hbJ hc hC y x

end
end ExtremalKerr.Radial.Entire
