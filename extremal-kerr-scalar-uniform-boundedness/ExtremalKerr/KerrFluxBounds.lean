import ExtremalKerr.KerrTailBounds
import ExtremalKerr.RayFluxDensity

/-! Integrating the dissipative radial flux on the long and short segments. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter
open scoped Topology ComplexConjugate

theorem long_density {A X C α β R U V : ℝ}
    (hX : 0 < X) (hA : X ≤ A) (hC : 0 ≤ C) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hR : 0 ≤ R) (hU : C/X ≤ U) (hV : C/4*X ≤ V) :
    C/4*(α+β)*X ≤ α*V+(A^2*β+R)*U := by
  have hu : 0 ≤ U := (div_nonneg hC hX.le).trans hU
  have hA' := hX.le.trans hA
  have hβ' : β*C*X ≤ (A^2*β+R)*U := by
    calc
      _ = (X^2*β)*(C/X) := by field_simp
      _ ≤ (A^2*β+R)*U := mul_le_mul
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX.le hA 2) hβ).trans
          (le_add_of_nonneg_right hR)) hU (div_nonneg hC hX.le) (by positivity)
  have hα' := mul_le_mul_of_nonneg_left hV hα
  have hβ'' : C/4*β*X ≤ β*C*X := by
    nlinarith only [mul_nonneg (mul_nonneg hβ hC) hX.le]
  nlinarith only [hα',hβ',hβ'']

theorem short_density {A X C R U V D T : ℝ}
    (hX : 0 < X) (hA : X ≤ A) (hXT : X ≤ T) (hC : 0 ≤ C) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hD : 0 ≤ D) (hU : C/X ≤ U) :
    (D*C/T)*X ≤ V+(D*A+R)*U := by
  have hT := hX.trans_le hXT
  calc
    _ ≤ D*C := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hT]
      exact mul_le_mul_of_nonneg_left hXT (mul_nonneg hD hC)
    _ = (D*X)*(C/X) := by field_simp
    _ ≤ (D*A+R)*U := mul_le_mul
      ((mul_le_mul_of_nonneg_left hA hD).trans (le_add_of_nonneg_right hR))
      hU (div_nonneg hC hX.le) (by positivity [hX.le.trans hA])
    _ ≤ _ := le_add_of_nonneg_left hV

theorem end_flux_bounds {M m E S L s : ℝ} {ζ k c : ℂ}
    (hM : 0 < M) (hE : 0 ≤ E) (hS : S ≤ 1) (hζ : 0 ≤ ζ.im) (hζn : ζ ≠ 0)
    (hB : ParameterBounds M m E S ζ L) (hs : s^2 = 1) (hk : k ≠ 0)
    (hkL : ‖k‖ ≤ L) (hcL : ‖c‖ ≤ L) (hηk : ζ.im ≤ etaFactor M*‖k‖)
    (hangle : k.arg+s*angle ζ (kappa M m ζ) = meanAngle ζ (kappa M m ζ))
    (hψ : 0 < meanAngle ζ (kappa M m ζ)) (hψ' : meanAngle ζ (kappa M m ζ) < Real.pi)
    (hA : ∀ X > 0, X ≤ rayA ζ (kappa M m ζ) (outwardLog s ‖k‖ X))
    (F : LogEnd s (logQ M m E S ζ) k (2*M*ζ) c (angularValue M m E S ζ)) :
    let κ := kappa M m ζ
    let θ := angle ζ κ
    let a := F.state (line θ 0)
    let J := s*current (conj (Radial.phase ζ.arg)) a.1 a.2
    (tailConstant M L*‖k‖/2)*Real.cos θ ≤ J ∧
      4*M*‖ζ‖*height ζ κ*(tailConstant M L*‖k‖)/(tailStart L+1) ≤ J := by
  let κ := kappa M m ζ
  let θ := angle ζ κ
  let h := height ζ κ
  let γ := conj (Radial.phase ζ.arg)
  let q := rayQ M m E S ζ
  let w := fun y => (F.state (line θ y)).1
  let v := fun y => (F.state (line θ y)).2
  let J := fun y => current γ (w y) (v y)
  let dJ := currentRate γ q w v
  let A := rayA ζ κ
  let R := tailStart L
  let C := tailConstant M L*‖k‖
  let K := (4-S)*M^2*‖ζ‖^2+E+1/4
  let α := Real.sin ζ.arg
  let β := Real.sin κ.arg
  have hh : 0 < h := height_pos hψ hψ'
  have hh₁ : h ≤ 1 := height_le_one _ _
  have hκ : 0 ≤ κ.im := by unfold κ; rw [kappa_im]; positivity
  have hα : 0 ≤ α := arg_sin_nonneg hζ
  have hβ : 0 ≤ β := arg_sin_nonneg hκ
  have h₄ : 0 ≤ 4-S := by linarith
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := mul_nonneg (tailConstant_pos _ _).le (norm_nonneg _)
  have hp := norm_pos_iff.mpr hk
  have hpR : ‖k‖ ≤ R := hkL.trans (tailStart_gt hB.one).le
  have hQ : Solves q w v := end_along_solves F.equation θ
  have hdJ : ∀ y, HasDerivAt J (dJ y) y := has_currentRate hQ γ
  have hγ : γ.im ≤ 0 := by
    unfold γ Radial.phase
    rw [conj_im,exp_ofReal_mul_I_im]
    exact neg_nonpos.mpr hα
  have hdN (y) : dJ y ≤ 0 := by
    have hn := rotation_positive hM hE hS hζ hκ hζn hψ hψ' y
    unfold dJ currentRate
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hγ (sq_nonneg _)).trans
      (mul_nonneg hn.le (sq_nonneg _)))
  have hb : 0 ≤ (2*(M:ℂ)*ζ).im := by rw [b_im]; positivity
  have hlim : Tendsto (fun t : ℝ => J (s*t)) atTop (𝓝 0) :=
    ray_current_limit hs hk hb (by rwa [hangle]) (by rwa [hangle]) F
  have tail (X : ℝ) (hX : X ∈ Icc R (R+1/h)) :
      C/X ≤ ‖w (outwardLog s ‖k‖ X)‖^2 ∧
        C/4*X ≤ ‖v (outwardLog s ‖k‖ X)‖^2 := by
    have ht := tail_estimates hM hζ hB hs hk hkL hcL hηk hangle hψ hψ' hX F
    exact ⟨ht.1, (le_of_eq (by unfold C; ring)).trans ht.2⟩
  have hexp (y : ℝ) : -dJ y =
      α*‖v y‖^2 + (A y^2*β+4*M*‖ζ‖*A y*h+K*α)*‖w y‖^2 := ray_density M m E S ζ w v y
  change C/2*Real.cos θ ≤ s*J 0 ∧ 4*M*‖ζ‖*h*C/(R+1) ≤ s*J 0
  constructor
  · have hdrop := segment_current_lower (L := R) (R := R+1/h) (C := C/4*(α+β))
      hs hp hpR (le_add_of_nonneg_right (by positivity)) hdJ hdN hlim ?_
    · have hsum : α+β = 2*h*Real.cos θ := sin_sum ζ κ
      apply le_trans _ hdrop
      rw [hsum,add_sub_cancel_left]
      apply le_of_eq
      field_simp
      ring
    · intro X hX
      have hXp := (hp.trans_le hpR).trans hX.1
      let y := outwardLog s ‖k‖ X
      have hAX : X ≤ A y := hA X hXp
      obtain ⟨hu,hv⟩ := tail X (Ioo_subset_Icc_self hX)
      apply (le_div_iff₀ hXp).mpr
      rw [show outwardLog s ‖k‖ X = y from rfl,hexp]
      have hnon : 0 ≤ 4*M*‖ζ‖*A y*h+K*α := by positivity [hXp.le.trans hAX]
      refine (long_density hXp hAX hC hα hβ hnon hu hv).trans_eq ?_
      ring
  · have hdrop := segment_current_lower (L := R) (R := R+1) (C := 4*M*‖ζ‖*h*C/(R+1))
      hs hp hpR (le_add_of_nonneg_right (by norm_num)) hdJ hdN hlim ?_
    · simpa only [add_sub_cancel_left,mul_one] using hdrop
    · intro X hX
      have hXp := (hp.trans_le hpR).trans hX.1
      let y := outwardLog s ‖k‖ X
      have hAX : X ≤ A y := hA X hXp
      have hseg : X ∈ Icc R (R+1/h) :=
        ⟨hX.1.le,hX.2.le.trans (add_le_add le_rfl ((one_le_div hh).mpr hh₁))⟩
      obtain ⟨hu,_⟩ := tail X hseg
      apply (le_div_iff₀ hXp).mpr
      rw [show outwardLog s ‖k‖ X = y from rfl,hexp]
      have hD : 0 ≤ 4*M*‖ζ‖*h := by positivity
      have hR' : 0 ≤ A y^2*β+K*α := by positivity
      refine (short_density hXp hAX hX.2.le hC hR' (by positivity : 0 ≤ α*‖v y‖^2)
        hD hu).trans_eq ?_
      ring

end
end ExtremalKerr.Radial.Entire
