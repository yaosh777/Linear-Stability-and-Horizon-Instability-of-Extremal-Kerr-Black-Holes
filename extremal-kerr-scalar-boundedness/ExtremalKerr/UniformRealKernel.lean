import ExtremalKerr.HighSuperradiance

/-! A frequency-independent real-axis Wronskian bound for unit-flux scalar modes. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex

theorem superradiant_abs_frequency {M m ω : ℝ} (hM : 0 < M)
    (hs : ω*realKappa M m ω < 0) : 2*M*|ω| ≤ |m| := by
  rcases mul_neg_iff.mp hs with ⟨hω,hκ⟩|⟨hω,hκ⟩
  · have hh : 2*M*ω < m := by
      apply (mul_lt_mul_iff_right₀ hM).mp
      unfold realKappa at hκ
      nlinarith only [hκ]
    have hm := (mul_pos (mul_pos (by norm_num : 0 < (2:ℝ)) hM) hω).trans hh
    rw [abs_of_pos hω,abs_of_pos hm]
    exact hh.le
  · have hh : m < 2*M*ω := by
      apply (mul_lt_mul_iff_right₀ hM).mp
      unfold realKappa at hκ
      nlinarith only [hκ]
    have hm := hh.trans (mul_neg_of_pos_of_neg (mul_pos (by norm_num : 0 < (2:ℝ)) hM) hω)
    rw [abs_of_neg hω,abs_of_neg hm]
    linarith

theorem real_wronskian_uniform {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ m E S ω : ℝ, 0 ≤ E → 0 ≤ S → S ≤ 1 →
      ω ≠ 0 → realKappa M m ω ≠ 0 →
      (ω*realKappa M m ω < 0 → m^2/4 ≤ (angularValue M m E S (ω:ℂ)).re) →
      ∃ (H : HorizonEnd M m E S (ω:ℂ)) (G : InfinityEnd M m E S (ω:ℂ)),
        let a := fun y => unitFluxScale (realKappa M m ω)*(onAxis H.state y).1
        let da := fun y => unitFluxScale (realKappa M m ω)*(onAxis H.state y).2
        let b := fun y => unitFluxScale ω*(onAxis G.state y).1
        let db := fun y => unitFluxScale ω*(onAxis G.state y).2
        c ≤ ‖wr (a 0) (da 0) (b 0) (db 0)‖ ∧
        ∀ x y : ℝ,
          ‖greenKernel a b (wr (a 0) (da 0) (b 0) (db 0)) y x‖ ≤ (1+1/c)*‖a y‖*‖a x‖ ∧
          ‖greenKernel a b (wr (a 0) (da 0) (b 0) (db 0)) y x‖ ≤ (1+1/c)*‖b y‖*‖b x‖ := by
  let T := max (12:ℝ) (48*(840*Real.exp 4))
  let D : ℝ := (12*(840*Real.exp 4))⁻¹
  let K := max 1 (max (2*T) (max ((2*T)/(2*M)) (T^2)))
  have hT : 0 < T := (by norm_num : (0:ℝ) < 12).trans_le (le_max_left _ _)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨c₀,hc₀,hbd⟩ := bounded_parameter_wronskian hM (show 1 ≤ K from le_max_left _ _)
  let c := min c₀ (min 2 D)
  have hc : 0 < c := lt_min hc₀ (lt_min (by norm_num) hD)
  refine ⟨c,hc,?_⟩
  intro m E S ω hE hS₀ hS hω hk hAngular
  let κ := realKappa M m ω
  have hchoose : ∃ (H : HorizonEnd M m E S (ω:ℂ)) (G : InfinityEnd M m E S (ω:ℂ)),
      c ≤ ‖wr (unitFluxScale κ*(onAxis H.state 0).1) (unitFluxScale κ*(onAxis H.state 0).2)
        (unitFluxScale ω*(onAxis G.state 0).1) (unitFluxScale ω*(onAxis G.state 0).2)‖ := by
    rcases lt_or_gt_of_ne (mul_ne_zero hω hk) with hs|hn
    · let lam := E+M^2*ω^2*S-2*M*m*ω
      have hLam : angularValue M m E S (ω:ℂ) = (lam:ℂ) := by unfold angularValue lam; push_cast; ring
      have ha₀ := hAngular hs
      rw [hLam,ofReal_re] at ha₀
      have hLam₀ : 0 ≤ lam := (by positivity : 0 ≤ m^2/4).trans ha₀
      let μ := Real.sqrt (lam+1/4)
      have hμs : μ^2 = lam+1/4 := Real.sq_sqrt (by linarith)
      have hμ₀ : 0 ≤ μ := Real.sqrt_nonneg _
      by_cases hμ : T ≤ μ
      · obtain ⟨H,G⟩ := real_ends (E := E) (S := S) hω hk
        have hW := high_superradiant_wronskian hM hs hμs (by linarith) hμ H G 0
        have hG : 1 ≤ Real.exp (μ/12) := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by positivity)
        refine ⟨H,G,?_⟩
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans ((le_mul_of_one_le_right hD.le hG).trans hW)
      · have hm₂ : m^2 ≤ (2*T)^2 := by
          have hμ₂ := pow_le_pow_left₀ hμ₀ (le_of_not_ge hμ) 2
          nlinarith
        have hm : |m| ≤ 2*T := by
          simpa only [abs_of_pos (show 0 < 2*T by positivity)] using sq_le_sq.mp hm₂
        have hband := superradiant_abs_frequency hM hs
        have hωK : |ω| ≤ (2*T)/(2*M) := by
          apply (le_div_iff₀ (by positivity : 0 < 2*M)).mpr
          linarith
        have hLamK : lam ≤ T^2 := by
          have hμ₂ := pow_le_pow_left₀ hμ₀ (le_of_not_ge hμ) 2
          linarith
        have hkn : kappa M m (ω:ℂ) ≠ 0 := by rw [kappa_real]; exact ofReal_ne_zero.mpr hk
        have hK₁ : 2*T ≤ K := (le_max_left _ _).trans (le_max_right _ _)
        have hK₂ : (2*T)/(2*M) ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have hK₃ : T^2 ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        obtain ⟨H,G,hW⟩ := hbd m E S (ω:ℂ) hE hS₀ hS (by simp) (ofReal_ne_zero.mpr hω)
          hkn (hm.trans hK₁) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hωK.trans hK₂)
          (by rw [hLam,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hLam₀]; exact hLamK.trans hK₃)
        have hw := hW 0
        have hknorm : ‖kappa M m (ω:ℂ)‖ = |κ| := by rw [kappa_real,Complex.norm_real,Real.norm_eq_abs]
        rw [hknorm,Complex.norm_real,Real.norm_eq_abs] at hw
        exact ⟨H,G,(min_le_left _ _).trans (normalized_wr hω hk (by simpa only [onAxis,ofReal_zero] using hw))⟩
    · obtain ⟨H,G⟩ := real_ends (E := E) (S := S) hω hk
      have hW := real_wronskian_lower hn H G 0
      have hprod : |ω| * |κ| = ω*κ := by rw [← abs_mul,abs_of_pos hn]
      exact ⟨H,G,((min_le_right _ _).trans (min_le_left _ _)).trans
        (normalized_wr hω hk (by rw [hprod]; simpa only [onAxis,ofReal_zero] using hW))⟩
  obtain ⟨H,G,hW⟩ := hchoose
  let a := fun y => unitFluxScale κ*(onAxis H.state y).1
  let da := fun y => unitFluxScale κ*(onAxis H.state y).2
  let b := fun y => unitFluxScale ω*(onAxis G.state y).1
  let db := fun y => unitFluxScale ω*(onAxis G.state y).2
  have ha : Solves (axisQ M m E S (ω:ℂ)) a da := scaled_solves (axis_solves H) _
  have hb : Solves (axisQ M m E S (ω:ℂ)) b db := scaled_solves (axis_solves G) _
  obtain ⟨hH,hG⟩ := real_current_values hω hk H G 0
  have haJ : |current 1 (a 0) (da 0)| = 1 := unit_current hk (by rw [hH,abs_neg])
  have hbJ : |current 1 (b 0) (db 0)| = 1 := unit_current hω (by rw [hG])
  exact ⟨H,G,hW,fun x y => ⟨kernel_same_end ha hb (axisQ_real M m E S ω) haJ hbJ hc hW y x,
    kernel_other_end ha hb (axisQ_real M m E S ω) haJ hbJ hc hW y x⟩⟩

/-- The angular lower bound holds with either sign of the real frequency. -/
theorem angular_superradiant_lower_signed {M m ω : ℝ} {Λ : ℂ} {f df : ℝ → ℂ}
    (hM : 0 < M) (hs : ω*realKappa M m ω < 0)
    (h : Eigenfunction M m (ω:ℂ) Λ f df) :
    m^2/4 ≤ Λ.re := by
  have hval : Λ = ((energy m f df + M^2*ω^2*sineMoment f - 2*M*m*ω : ℝ):ℂ) := by
    rw [h.eigenvalue,angularValue]
    push_cast
    ring
  rw [hval,ofReal_re]
  have hFreq := superradiant_abs_frequency hM hs
  have hFreq' : 2*|M*ω| ≤ |m| := by rw [abs_mul,abs_of_pos hM]; linarith
  have hsq : (M*ω)^2 ≤ m^2 := sq_le_sq.mpr (by linarith [abs_nonneg (M*ω)])
  have hsum := abs_add_le (m-M*ω) (M*ω)
  rw [sub_add_cancel] at hsum
  have hgap : m^2/4 ≤ (m-M*ω)^2 := by
    have hle : |m/2| ≤ |m-M*ω| := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    nlinarith only [sq_le_sq.mpr hle]
  have hS := h.moment_bounds.2
  have hx := mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hS)
  nlinarith only [hgap,hx,energy_rel h]

/-- The uniform real-axis estimate with the angular parameters supplied by an eigenfunction. -/
theorem real_eigenmode_kernel_uniform {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m ω : ℝ} {Λ : ℂ} {f df : ℝ → ℂ},
      Eigenfunction M m (ω:ℂ) Λ f df → ω ≠ 0 → realKappa M m ω ≠ 0 →
      ∃ (H : HorizonEnd M m (energy m f df) (sineMoment f) (ω:ℂ))
        (G : InfinityEnd M m (energy m f df) (sineMoment f) (ω:ℂ)),
        let a := fun y => unitFluxScale (realKappa M m ω)*(onAxis H.state y).1
        let da := fun y => unitFluxScale (realKappa M m ω)*(onAxis H.state y).2
        let b := fun y => unitFluxScale ω*(onAxis G.state y).1
        let db := fun y => unitFluxScale ω*(onAxis G.state y).2
        c ≤ ‖wr (a 0) (da 0) (b 0) (db 0)‖ ∧
        ∀ x y : ℝ,
          ‖greenKernel a b (wr (a 0) (da 0) (b 0) (db 0)) y x‖ ≤ (1+1/c)*‖a y‖*‖a x‖ ∧
          ‖greenKernel a b (wr (a 0) (da 0) (b 0) (db 0)) y x‖ ≤ (1+1/c)*‖b y‖*‖b x‖ := by
  obtain ⟨c,hc,hu⟩ := real_wronskian_uniform hM
  refine ⟨c,hc,?_⟩
  intro m ω Λ f df h hω hκ
  obtain ⟨hS₀,hS⟩ := h.moment_bounds
  exact hu m (energy m f df) (sineMoment f) ω h.energy_nonneg hS₀ hS hω hκ
    (fun hs => by rw [← h.eigenvalue]; exact angular_superradiant_lower_signed hM hs h)

end
end ExtremalKerr.Radial.Entire
