import ExtremalKerr.ProfileRealGreen
import ExtremalKerr.UniformRealKernel
import ExtremalKerr.RealAngularSign

/-! The weighted Green bound at every real noncritical frequency of an extremal Kerr scalar mode. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter

theorem green_kernel_rescale {H G : ℝ → ℂ} {W α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (y x : ℝ) :
    greenKernel (fun t => α*H t) (fun t => β*G t) (α*β*W) y x = greenKernel H G W y x := by
  simp only [greenKernel]
  rw [show (α*H (min y x))*(β*G (max y x)) = (α*β)*(H (min y x)*G (max y x)) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hα hβ)]

theorem kerr_weighted_real_green {M : ℝ} (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m ω : ℝ} {Λ : ℂ} {f df : ℝ → ℂ},
      Eigenfunction M m (ω:ℂ) Λ f df → ω ≠ 0 → realKappa M m ω ≠ 0 →
      ∃ (H : HorizonEnd M m (energy m f df) (sineMoment f) (ω:ℂ))
        (G : InfinityEnd M m (energy m f df) (sineMoment f) (ω:ℂ)),
        let κ := realKappa M m ω
        let a := fun y => (onAxis H.state y).1
        let da := fun y => (onAxis H.state y).2
        let b := fun y => (onAxis G.state y).1
        let db := fun y => (onAxis G.state y).2
        let μ := Real.sqrt (Λ.re+1/4)
        let W := wr (a 0) (da 0) (b 0) (db 0)
        W ≠ 0 ∧ ∀ y x : ℝ,
          (1+Real.sqrt (radialWeight |ω| κ y)+Real.sqrt (radialWeight |ω| κ x))*
            ‖greenKernel a b W y x‖ ≤
          K*barrierLogFactor |ω| κ μ^2 := by
  obtain ⟨c,hc,hWr⟩ := real_eigenmode_kernel_uniform hM
  let T := max (12:ℝ) (48*(840*Real.exp 4))
  let d : ℝ := (12*(840*Real.exp 4))⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨K,hK,hker⟩ := profile_real_green_uniform (T := T) (C₀ := 1+1/c) hc hd
  refine ⟨K,hK,?_⟩
  intro m ω Λ f df hEig hω hκ
  obtain ⟨H,G,hW,hSame⟩ := hWr hEig hω hκ
  refine ⟨H,G,?_⟩
  let E := energy m f df
  let S := sineMoment f
  let κ := realKappa M m ω
  let A := |ω|
  let B := 2*M*A
  let C := if 0 < ω then κ else -κ
  let μ := Real.sqrt (Λ.re+1/4)
  let u := fun y => unitFluxScale κ*(onAxis H.state y).1
  let du := fun y => unitFluxScale κ*(onAxis H.state y).2
  let v := fun y => unitFluxScale ω*(onAxis G.state y).1
  let dv := fun y => unitFluxScale ω*(onAxis G.state y).2
  let W := wr (u 0) (du 0) (v 0) (dv 0)
  have hA : 0 < A := abs_pos.mpr hω
  have hB : 0 ≤ B := by positivity
  have hC : C ≠ 0 := by
    dsimp only [C]
    split
    · exact hκ
    · exact neg_ne_zero.mpr hκ
  have hCabs : |C| = |κ| := by
    dsimp only [C]
    split <;> simp
  have hAC : A*C = ω*κ := by
    by_cases hp : 0 < ω
    · simp [A,C,hp,abs_of_pos hp]
    · have hn : ω < 0 := lt_of_le_of_ne (le_of_not_gt hp) hω
      simp [A,C,hp,abs_of_neg hn]
  have hΛ : Λ.re = E+M^2*ω^2*S-2*M*m*ω := by
    have he : Λ = ((E+M^2*ω^2*S-2*M*m*ω:ℝ):ℂ) := by
      rw [hEig.eigenvalue,angularValue]
      push_cast
      ring
    rw [he,ofReal_re]
  have hΛ₀ := hEig.real_separation_nonneg
  have hμs : μ^2 = Λ.re+1/4 := Real.sq_sqrt (by linarith)
  have hμ : 1/2 ≤ μ := by
    have hh : (1/2:ℝ)^2 ≤ μ^2 := by linarith
    have hl := sq_le_sq.mp hh
    have hnμ : 0 ≤ μ := Real.sqrt_nonneg _
    simpa only [abs_of_pos (by norm_num : 0 < (1/2:ℝ)),abs_of_nonneg hnμ] using hl
  have hSuper (hneg : C < 0) : ω*κ < 0 := by rw [← hAC]; exact mul_neg_of_pos_of_neg hA hneg
  have hm₂ (hneg : C < 0) : m^2/4 ≤ μ^2 := by
    have h := angular_superradiant_lower_signed hM (hSuper hneg) hEig
    linarith
  have hNeg (hneg : C < 0) : B ≤ 2*μ ∧ -4*A*C ≤ 2*μ^2 := by
    have hFreq := superradiant_abs_frequency hM (hSuper hneg)
    have hm : |m| ≤ 2*μ := by
      have hh : m^2 ≤ (2*μ)^2 := by nlinarith [hm₂ hneg]
      simpa only [abs_of_pos (show 0 < 2*μ by linarith)] using sq_le_sq.mp hh
    have hGap : -4*ω*κ ≤ m^2/2 := by
      dsimp [κ,realKappa]
      nlinarith [sq_nonneg (4*M*ω-m)]
    exact ⟨hFreq.trans hm,by nlinarith only [hGap,hAC,hm₂ hneg]⟩
  have hq (t : ℝ) : axisQ M m E S (ω:ℂ) t = ((expProfile A B C t^2-μ^2:ℝ):ℂ) := by
    rw [axisQ_exp_profile (by rw [hμs,hΛ])]
    by_cases hp : 0 < ω
    · simp only [A,B,C,hp,ite_eq_left,abs_of_pos hp,κ]
    · have hn : ω < 0 := lt_of_le_of_ne (le_of_not_gt hp) hω
      have he : expProfile A B C t = -expProfile ω (2*M*ω) κ t := by
        have hC' : C = -κ := ite_eq_right hp
        rw [hC']
        simp only [A,B,abs_of_neg hn,expProfile]
        ring
      rw [he,neg_sq]
  have hu : Solves (axisQ M m E S (ω:ℂ)) u du := scaled_solves (axis_solves H) _
  have hv : Solves (axisQ M m E S (ω:ℂ)) v dv := scaled_solves (axis_solves G) _
  have hq' : axisQ M m E S (ω:ℂ) = (fun t => ((expProfile A B C t^2-μ^2:ℝ):ℂ)) := funext hq
  have hhU : Solves (fun t => ((expProfile A B C t^2-μ^2:ℝ):ℂ)) u du := hq' ▸ hu
  have hhV : Solves (fun t => ((expProfile A B C t^2-μ^2:ℝ):ℂ)) v dv := hq' ▸ hv
  have hbCast : 2*(M:ℂ)*(ω:ℂ) = ((2*M*ω:ℝ):ℂ) := by push_cast; ring
  have hFarH : ∀ᶠ t in atTop, ‖u (-t)‖^2 ≤ 4/(|C| * Real.exp t) ∧ ‖du (-t)‖^2 ≤ 4*(|C| * Real.exp t) := by
    have hh := unit_far_axis_envelope_of_real (by norm_num) hκ (kappa_real M m ω) hbCast H
    simpa only [u,du,hCabs,neg_one_mul] using hh
  have hFarG : ∀ᶠ t in atTop, ‖v t‖^2 ≤ 4/(A*Real.exp t) ∧ ‖dv t‖^2 ≤ 4*(A*Real.exp t) := by
    have hh := unit_far_axis_envelope_of_real (by norm_num) hω rfl hbCast G
    simpa only [v,dv,A,one_mul] using hh
  have hWc : ∀ t, wr (u t) (du t) (v t) (dv t) = W := fun t => wronskian_constant hu hv t 0
  have hWexp (hn : C < 0) (hT : T ≤ μ) : d*Real.exp (μ/12) ≤ ‖W‖ :=
    high_superradiant_wronskian hM (hSuper hn) (by rw [hμs,hΛ]) (hm₂ hn) hT H G 0
  let W₀ := wr (onAxis H.state 0).1 (onAxis H.state 0).2 (onAxis G.state 0).1 (onAxis G.state 0).2
  have hWeq : W = unitFluxScale κ*unitFluxScale ω*W₀ := by dsimp [W,W₀,u,du,v,dv,wr]; ring
  have hWP : 0 < ‖W‖ := hc.trans_le hW
  have hW₀ : W₀ ≠ 0 := by
    intro hz
    rw [hWeq,hz,mul_zero,norm_zero] at hWP
    exact (lt_irrefl 0) hWP
  have hUk (k : ℝ) (hk : k ≠ 0) : unitFluxScale k ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hk)).ne')
  change W₀ ≠ 0 ∧ ∀ y x : ℝ,
    (1+Real.sqrt (radialWeight A κ y)+Real.sqrt (radialWeight A κ x))*
      ‖greenKernel (fun y => (onAxis H.state y).1) (fun y => (onAxis G.state y).1) W₀ y x‖ ≤
      K*barrierLogFactor A κ μ^2
  refine ⟨hW₀,?_⟩
  intro y x
  have hh := hker hA hC hB hμ hNeg hhU hhV hFarH hFarG hW hWexp hWc
    (fun x y => (hSame x y).1) (fun x y => (hSame x y).2) x y
  have hEq : greenKernel u v W y x =
      greenKernel (fun y => (onAxis H.state y).1) (fun y => (onAxis G.state y).1) W₀ y x := by
    rw [hWeq]
    exact green_kernel_rescale (hUk κ hκ) (hUk ω hω) y x
  rw [hEq] at hh
  simpa only [radialWeight,barrierLogFactor,hCabs] using hh

end
end ExtremalKerr.Radial.Entire
