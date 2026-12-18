import ExtremalKerr.AngularRieszProjection
import ExtremalKerr.AngularCompleteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite rank of the expanding projections and rank one on an isolated angular contour. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set
open scoped Classical

theorem projection_fixed {P : CoefficientEnd} (hP : P*P = P)
    {u : AngularCoefficients} (hu : u ∈ LinearMap.range P.toLinearMap) : P u = u := by
  obtain ⟨v,rfl⟩ := hu
  exact congrArg (fun T : CoefficientEnd => T v) hP

theorem projection_range_injective {P : CoefficientEnd} {s : Set ℕ}
    (hP : P*P = P) (hClose : ‖P-coordinateProjection s‖ < 1)
    {u : AngularCoefficients} (hu : u ∈ LinearMap.range P.toLinearMap)
    (hzero : ∀ j ∈ s, u j = 0) : u = 0 := by
  have hq : coordinateProjection s u = 0 := by
    apply lp.ext
    funext j
    rw [coordinateProjection_apply]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj,hzero j hj]
      rfl
    · rw [ite_eq_right hj]
      rfl
  have h := (P-coordinateProjection s).le_opNorm u
  change ‖P u-coordinateProjection s u‖ ≤ _ at h
  rw [projection_fixed hP hu,hq,sub_zero] at h
  by_contra hn
  exact ((mul_lt_mul_of_pos_right hClose (norm_pos_iff.mpr hn)).not_ge)
    (by simpa using h)

theorem projection_finiteDimensional {P : CoefficientEnd} {s : Finset ℕ}
    (hP : P*P = P) (hClose : ‖P-coordinateProjection (s:Set ℕ)‖ < 1) :
    FiniteDimensional ℂ (LinearMap.range P.toLinearMap) := by
  let F : LinearMap.range P.toLinearMap →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun u j => (u:AngularCoefficients) j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective F
  apply (injective_iff_map_eq_zero F).mpr
  intro u hu
  apply Subtype.ext
  exact projection_range_injective hP hClose u.property (fun j hj => congrFun hu ⟨j,hj⟩)

theorem projection_rank_one {P : CoefficientEnd} {n : ℕ} (hP : P*P = P)
    (hClose : ‖P-coordinateProjection {n}‖ < 1) :
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 := by
  let e : AngularCoefficients := lp.single 2 n 1
  let v := P e
  have he : e ≠ 0 := fun he => by
    have h := congrArg (fun w : AngularCoefficients => w n) he
    simp [e] at h
  have hq : coordinateProjection {n} e = e := by
    apply lp.ext
    funext j
    rw [coordinateProjection_apply]
    by_cases hj : j = n
    · simp [hj]
    · rw [ite_eq_right (fun h => hj (mem_singleton_iff.mp h))]
      simp [e,lp.single_apply,hj]
  have hv : v ≠ 0 := by
    intro hv
    have h := (P-coordinateProjection {n}).le_opNorm e
    change ‖v-coordinateProjection {n} e‖ ≤ _ at h
    rw [hv,hq,zero_sub,norm_neg] at h
    exact ((mul_lt_mul_of_pos_right hClose (norm_pos_iff.mpr he)).not_ge)
      (by simpa using h)
  have hvR : v ∈ LinearMap.range P.toLinearMap := ⟨e,rfl⟩
  have hvn : v n ≠ 0 := fun hz => hv (projection_range_injective hP hClose hvR (by simpa using hz))
  have hRange : LinearMap.range P.toLinearMap = Submodule.span ℂ {v} := by
    apply le_antisymm
    · intro u hu
      have hw : u-(u n/v n) • v ∈ LinearMap.range P.toLinearMap :=
        Submodule.sub_mem _ hu (Submodule.smul_mem _ _ hvR)
      have hz := projection_range_injective hP hClose hw (by
        intro j hj
        have heq := mem_singleton_iff.mp hj
        subst j
        rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hvn,sub_self])
      rw [sub_eq_zero.mp hz]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
    · exact Submodule.span_le.mpr (by simpa using hvR)
  rw [hRange]
  exact finrank_span_singleton hv

theorem isolatedModeContour_idempotent (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : 2*‖V‖ < isolationRadius m n) :
    isolatedModeContour m V n * isolatedModeContour m V n = isolatedModeContour m V n := by
  let r := isolationRadius m n
  have hr := isolationRadius_pos m n
  apply angularContour_idempotent (r := r/2) (half_pos hr) (half_lt_self hr)
  intro z hz
  have hzR : ‖z-(sphericalValue m n : ℂ)‖ ≤ r := by
    simpa only [mem_closedBall,dist_eq_norm] using hz.1
  have hzr : r/2 ≤ ‖z-(sphericalValue m n : ℂ)‖ := by
    simpa only [mem_ball,dist_eq_norm,not_lt] using hz.2
  have hGap (j : ℕ) : r/2 ≤ ‖z-(sphericalValue m j : ℂ)‖ := by
    by_cases hj : j = n
    · simpa only [hj] using hzr
    · have hh := norm_sub_le_norm_sub_add_norm_sub (sphericalValue m n : ℂ) z (sphericalValue m j : ℂ)
      rw [norm_sub_rev (sphericalValue m n : ℂ) z,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_sub_comm] at hh
      have hGap := sphericalValue_gap m n j hj
      change 2*r ≤ _ at hGap
      linarith
  refine ⟨⟨r/2,half_pos hr,hGap⟩,neumannFactor_unit ?_⟩
  apply (norm_mul_le _ _).trans_lt
  apply (mul_le_mul_of_nonneg_left (freeResolvent_bound (half_pos hr) hGap) (norm_nonneg _)).trans_lt
  rw [← div_eq_mul_inv,div_lt_iff₀ (half_pos hr),one_mul]
  linarith

theorem isolatedModeContour_rank_one (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : 2*‖V‖ < isolationRadius m n) :
    Module.finrank ℂ (LinearMap.range (isolatedModeContour m V n).toLinearMap) = 1 := by
  have hr := isolationRadius_pos m n
  have hHalf : ‖V‖*(isolationRadius m n)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hr]
    linarith
  apply projection_rank_one (isolatedModeContour_idempotent m V n hSmall)
  exact (isolatedModeContour_close m V n hHalf).trans_lt
    (by rw [div_lt_iff₀ hr,one_mul]; exact hSmall)

theorem cumulativeAngularContour_idempotent (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : 2*‖V‖ < midpointMargin m n) :
    cumulativeAngularContour m V n * cumulativeAngularContour m V n = cumulativeAngularContour m V n := by
  let s := midpointMargin m n
  let R := midpointRadius m n
  have hs : 0 < s := midpointMargin_pos m n
  have h₁ : 1 ≤ s := le_add_of_nonneg_left (by positivity)
  have hR : 0 < R-s/2 := by
    change 0 < s^2-s/2
    nlinarith
  apply angularContour_idempotent (r := R-s/2) hR (sub_lt_self _ (half_pos hs))
  intro z hz
  have hzR : ‖z‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hz.1
  have hzr : R-s/2 ≤ ‖z‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hz.2
  have hGap (j : ℕ) : s/2 ≤ ‖z-(sphericalValue m j : ℂ)‖ := by
    have hp := norm_sub_norm_le z (sphericalValue m j : ℂ)
    have hm := norm_sub_norm_le (sphericalValue m j : ℂ) z
    rw [Complex.norm_real,Real.norm_of_nonneg (sphericalValue_nonneg m j)] at hp hm
    rw [norm_sub_rev] at hm
    rcases le_or_gt j n with h|h
    · have hh : sphericalValue m j ≤ R-s := midpoint_before m h
      linarith
    · have hh : R+s ≤ sphericalValue m j := midpoint_after m h
      linarith
  refine ⟨⟨s/2,half_pos hs,hGap⟩,neumannFactor_unit ?_⟩
  apply (norm_mul_le _ _).trans_lt
  apply (mul_le_mul_of_nonneg_left (freeResolvent_bound (half_pos hs) hGap) (norm_nonneg _)).trans_lt
  rw [← div_eq_mul_inv,div_lt_iff₀ (half_pos hs),one_mul]
  change 2*‖V‖ < s at hSmall
  linarith

theorem cumulativeAngularContour_finiteDimensional (m : ℤ) (V : CoefficientEnd) (n : ℕ)
    (hSmall : 8*‖V‖ < midpointMargin m n) :
    FiniteDimensional ℂ (LinearMap.range (cumulativeAngularContour m V n).toLinearMap) := by
  have hs := midpointMargin_pos m n
  have hpos := norm_nonneg V
  have hHalf : ‖V‖*(midpointMargin m n)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hs]
    linarith
  apply projection_finiteDimensional (s := Finset.Iic n)
    (cumulativeAngularContour_idempotent m V n (by linarith))
  rw [Finset.coe_Iic]
  exact (cumulativeAngularContour_close m V n hHalf).trans_lt
    (by rw [div_lt_iff₀ hs,one_mul]; exact hSmall)

end
end ExtremalKerr.AngularSpectral
