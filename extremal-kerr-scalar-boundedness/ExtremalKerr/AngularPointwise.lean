import ExtremalKerr.AngularSphericalModes
import ExtremalKerr.Pairing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Pointwise control of the normalized spherical basis, including the poles. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Real ComplexConjugate Topology

private theorem polarMass_upper_at_max {g d D : ℝ → ℝ} {Λ x : ℝ}
    (hΛ : 0 ≤ Λ) (hx : x ∈ Icc 0 π) (hxmid : x ≤ π/2)
    (hc : ContinuousOn g (Icc 0 π)) (hd : ContinuousOn d (Icc 0 π))
    (hg : ∀ t ∈ Ioo 0 π, HasDerivAt g (d t) t)
    (hD : ∀ t ∈ Ioo 0 π, HasDerivAt (fun s => Real.sin s * d s) (D t) t)
    (hDle : ∀ t ∈ Ioo 0 π, -2*Λ*(Real.sin t*g t) ≤ D t)
    (h0 : ∀ t ∈ Icc 0 π, 0 ≤ g t)
    (hmax : ∀ t ∈ Icc 0 π, g t ≤ g x)
    (hMass : (∫ t in (0:ℝ)..π, Real.sin t*g t) = 1) :
    g x ≤ 16*π*(Λ+1) := by
  let A := g x
  let h := (2*Real.sqrt (Λ+1))⁻¹
  have hA : 0 ≤ A := h0 _ hx
  have hroot : 0 < Real.sqrt (Λ+1) := Real.sqrt_pos.2 (by linarith)
  have hrootSq : (Real.sqrt (Λ+1))^2 = Λ+1 := Real.sq_sqrt (by linarith)
  have hh : 0 < h := by dsimp [h]; positivity
  have hh2 : h^2 = (4*(Λ+1))⁻¹ := by
    dsimp [h]
    rw [inv_pow,mul_pow,hrootSq]
    norm_num
  have hhalf : h ≤ 1/2 := by
    apply (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num : 0 ≤ (1:ℝ)/2))
    rw [hh2,inv_le_iff_one_le_mul₀ (by linarith : 0 < 4*(Λ+1))]
    nlinarith
  have hxend : x+h ≤ 3*π/4 := by linarith [Real.pi_gt_three]
  have hπ : x+h < π := by linarith [Real.pi_pos]
  have hsub : Icc x (x+h) ⊆ Icc 0 π := Icc_subset_Icc hx.1 hπ.le
  have hsub' : Ioo x (x+h) ⊆ Ioo 0 π := Ioo_subset_Ioo hx.1 hπ.le
  have hq0 : Real.sin x*d x = 0 := by
    rcases hx.1.eq_or_lt with he|hp
    · simp [← he]
    have hxi : x ∈ Ioo 0 π := ⟨hp,lt_of_le_of_lt hxmid (by linarith [Real.pi_pos])⟩
    have hLoc : IsLocalMax g x :=
      (show IsMaxOn g (Icc 0 π) x from hmax).isLocalMax
        (mem_of_superset (Ioo_mem_nhds hxi.1 hxi.2) Ioo_subset_Icc_self)
    rw [hLoc.hasDerivAt_eq_zero (hg _ hxi),mul_zero]
  have hQ : MonotoneOn (fun t => Real.sin t*d t-2*Λ*A*Real.cos t) (Icc x (x+h)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x (x+h))
      (((Real.continuous_sin.continuousOn.mul hd).sub
        (continuousOn_const.mul Real.continuous_cos.continuousOn)).mono hsub)
      (f' := fun t => D t+2*Λ*A*Real.sin t)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hD _ (hsub' ht)).sub ((Real.hasDerivAt_cos t).const_mul (2*Λ*A))).hasDerivWithinAt.congr_deriv
        (by ring)
    · intro t ht
      rw [interior_Icc] at ht
      have hti := hsub' ht
      have hsin := (Radial.sin_range hti).1.le
      have hm := mul_le_mul_of_nonneg_left (hmax _ (Ioo_subset_Icc_self hti))
        (show 0 ≤ 2*Λ*Real.sin t by positivity)
      linarith [hDle _ hti]
  have hSinLe {t s : ℝ} (ht : t ∈ Ioo x (x+h)) (hs : s ∈ Ioo x t) :
      Real.sin s ≤ 2*Real.sin t := by
    rcases le_or_gt t (π/2) with ht'|ht'
    · have hle := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hx.1,hs.1,Real.pi_pos]) ht' hs.2.le
      linarith [(Radial.sin_range (hsub' ht)).1]
    · have ht'' : π-t ≤ π/2 := by linarith
      have hs' := Real.mul_le_sin (by linarith [ht.2,hπ]) ht''
      rw [Real.sin_pi_sub] at hs'
      have hle : 1/2 ≤ 2/π*(π-t) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
        linarith [ht.2,hxend]
      linarith [Real.sin_le_one s]
  have hG : MonotoneOn (fun t => g t+2*Λ*A*(t-x)^2) (Icc x (x+h)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x (x+h))
      ((hc.mono hsub).add (by fun_prop))
      (f' := fun t => d t+4*Λ*A*(t-x))
    · intro t ht
      rw [interior_Icc] at ht
      have hpol := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (2*Λ*A)
      exact ((hg _ (hsub' ht)).add hpol).hasDerivWithinAt.congr_deriv (by simp; ring)
    · intro t ht
      rw [interior_Icc] at ht
      have htI := Ioo_subset_Icc_self ht
      have hSin := (Radial.sin_range (hsub' ht)).1
      have hcos : Real.cos x-Real.cos t ≤ 2*Real.sin t*(t-x) := by
        have hMono : MonotoneOn (fun s => Real.cos s+2*Real.sin t*(s-x)) (Icc x t) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x t) (by fun_prop)
            (f' := fun s => -Real.sin s+2*Real.sin t)
          · intro s _
            exact ((Real.hasDerivAt_cos s).add (((hasDerivAt_id s).sub_const x).const_mul
              (2*Real.sin t))).hasDerivWithinAt.congr_deriv (by simp)
          · intro s hs
            rw [interior_Icc] at hs
            linarith [hSinLe ht hs]
        have he := hMono (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1.le
        dsimp only at he
        linarith
      have hq := hQ (left_mem_Icc.mpr (by linarith)) htI ht.1.le
      dsimp only at hq
      rw [hq0] at hq
      apply nonneg_of_mul_nonneg_left _ hSin
      have he := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2*Λ*A by positivity)
      linarith
  have hlower (t : ℝ) (ht : t ∈ Icc x (x+h)) : A/2 ≤ g t := by
    have he := hG (left_mem_Icc.mpr (by linarith)) ht ht.1
    change g x+2*Λ*A*(x-x)^2 ≤ g t+2*Λ*A*(t-x)^2 at he
    have hsq : (t-x)^2 ≤ h^2 := pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
    have hlim : 4*Λ*h^2 ≤ 1 := by rw [hh2,← div_eq_mul_inv,div_le_one (by linarith)]; linarith
    have hle := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*Λ*A by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hlim hA]
  have hsinLower (t : ℝ) (ht : t ∈ Icc x (x+h)) : (t-x)/π ≤ Real.sin t := by
    rcases le_or_gt t (π/2) with ht'|ht'
    · have hs := Real.mul_le_sin (le_trans hx.1 ht.1) ht'
      have he : (t-x)/π ≤ 2/π*t := by
        rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right Real.pi_pos]
        linarith [ht.1,hx.1]
      exact he.trans hs
    · have hs := Real.mul_le_sin (by linarith [ht.2,hπ]) (by linarith : π-t ≤ π/2)
      rw [Real.sin_pi_sub] at hs
      have he : (t-x)/π ≤ 2/π*(π-t) := by
        rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right Real.pi_pos]
        linarith [ht.2,hxend,Real.pi_gt_three,hhalf]
      exact he.trans hs
  have hC : ContinuousOn (fun t => Real.sin t*g t) (Icc 0 π) := Real.continuous_sin.continuousOn.mul hc
  have hInt := hC.intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le
  have hlocal := (hC.mono hsub).intervalIntegrable_of_Icc (μ := volume) (by linarith : x ≤ x+h)
  have hsmall : (∫ t in x..x+h, Real.sin t*g t) ≤ 1 := by
    rw [← hMass]
    apply intervalIntegral.integral_mono_interval hx.1 (by linarith) hπ.le
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) (h0 _ ⟨ht.1.le,ht.2⟩)
    · exact hInt
  have hm : (∫ t in x..x+h, A/(2*π)*(t-x)) ≤ ∫ t in x..x+h, Real.sin t*g t := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((show Continuous (fun t : ℝ => A/(2*π)*(t-x)) by fun_prop).intervalIntegrable _ _) hlocal
    intro t ht
    calc
      _ = ((t-x)/π)*(A/2) := by ring
      _ ≤ Real.sin t*g t := mul_le_mul (hsinLower _ ht) (hlower _ ht)
        (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (hsub ht).1 (hsub ht).2)
  have hEval : (∫ t in x..x+h, A/(2*π)*(t-x)) = A*h^2/(4*π) := by
    rw [intervalIntegral.integral_const_mul]
    have he : (∫ t in x..x+h, t-x) = h^2/2 := by
      have hf (t : ℝ) : HasDerivAt (fun s : ℝ => (s-x)^2/2) (t-x) t := by
        convert ((((hasDerivAt_id t).sub_const x).pow 2).div_const (2:ℝ)) using 1
        · rfl
        · change t-x = (2:ℝ)*(t-x)^1*1/2
          ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
        ((show Continuous (fun t : ℝ => t-x) by fun_prop).intervalIntegrable _ _)]
      ring
    rw [he]
    ring
  rw [hEval,hh2] at hm
  have hv := hm.trans hsmall
  rw [div_le_one (by positivity),← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 4*(Λ+1))] at hv
  change A ≤ 16*π*(Λ+1)
  convert hv using 1
  ring

/-- A uniform pointwise estimate for every normalized spherical angular mode. -/
theorem sphericalPolarMode_pointwise_sq (m : ℤ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    ‖sphericalPolarMode m n θ‖^2 ≤ 16*π*(sphericalValue m n+1) := by
  let f := sphericalPolarMode m n
  let df := sphericalPolarSlope m n
  let Λ := sphericalValue m n
  let g := fun t => Complex.normSq (f t)
  let d := fun t => 2*(conj (f t)*df t).re
  let D := fun t => 2*Radial.density (m:ℝ) f df t-2*Λ*(Real.sin t*g t)
  have he := sphericalPolarMode_eigenfunction 0 m n
  have hc : ContinuousOn g (Icc 0 π) := Complex.continuous_normSq.comp_continuousOn he.cont
  have hd : ContinuousOn d (Icc 0 π) := continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn he.cont).mul he.dcont))
  have hg (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt g (d t) t := by
    have hf := he.first t ht
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.star.mul hf)
    convert hh using 1
    · funext s
      change Complex.normSq (f s) = (conj (f s)*f s).re
      rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    · change 2*(conj (f t)*df t).re = (conj (df t)*f t+conj (f t)*df t).re
      simp [Complex.mul_re]
      ring
  have hD (t : ℝ) (ht : t ∈ Ioo 0 π) :
      HasDerivAt (fun s => Real.sin s*d s) (D t) t := by
    have hh := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (Radial.boundary_deriv he t ht)).const_mul 2
    convert hh using 1
    · funext s
      change Real.sin s*(2*(conj (f s)*df s).re) = 2*(Radial.boundary f df s).re
      rw [Radial.boundary,Radial.angularMomentum,
        show conj (f s)*((Real.sin s:ℂ)*df s) = (Real.sin s:ℂ)*(conj (f s)*df s) by ring,
        Complex.re_ofReal_mul]
      ring
    · simp [D,Radial.paired,Radial.mass,g,Λ,f,df,Complex.mul_re,-Complex.ofReal_sin]
      ring
  have hDle (t : ℝ) (ht : t ∈ Ioo 0 π) : -2*Λ*(Real.sin t*g t) ≤ D t := by
    have hs := (Radial.sin_range ht).1
    have hg₀ := Complex.normSq_nonneg (f t)
    have hd₀ := Complex.normSq_nonneg (df t)
    have h : 0 ≤ Radial.density (m:ℝ) f df t := by unfold Radial.density; positivity
    dsimp [D]
    linarith
  have h0 (t : ℝ) (_ : t ∈ Icc 0 π) : 0 ≤ g t := Complex.normSq_nonneg _
  have hm : (∫ t in (0:ℝ)..π, Real.sin t*g t) = 1 := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo]
    exact he.normalized
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr Real.pi_pos.le⟩ hc
  have hΛ := sphericalValue_nonneg m n
  rw [← Complex.normSq_eq_norm_sq]
  apply (hmax hθ).trans
  rcases le_or_gt x (π/2) with hmid|hmid
  · exact polarMass_upper_at_max hΛ hx hmid hc hd hg hD hDle h0 (fun t ht => hmax ht) hm
  · let R : ℝ → ℝ := fun t => π-t
    have hR : Continuous R := continuous_const.sub continuous_id
    have hR₁ : MapsTo R (Icc 0 π) (Icc 0 π) :=
      fun t ht => ⟨by dsimp [R]; linarith [ht.2],by dsimp [R]; linarith [ht.1]⟩
    have hR₂ : MapsTo R (Ioo 0 π) (Ioo 0 π) :=
      fun t ht => ⟨by dsimp [R]; linarith [ht.2],by dsimp [R]; linarith [ht.1]⟩
    have hRi (t : ℝ) : R (R t) = t := by dsimp [R]; ring
    have hRs (t : ℝ) : Real.sin (R t) = Real.sin t := Real.sin_pi_sub _
    have hRd (t : ℝ) : HasDerivAt R (-1) t := by simpa [R] using (hasDerivAt_id t).const_sub π
    have hgR (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt (g ∘ R) (-d (R t)) t := by
      simpa only [mul_neg_one] using (hg (R t) (hR₂ ht)).comp t (hRd t)
    have hDR (t : ℝ) (ht : t ∈ Ioo 0 π) :
        HasDerivAt (fun s => Real.sin s*(-d (R s))) (D (R t)) t := by
      have hh := ((hD (R t) (hR₂ ht)).comp t (hRd t)).neg
      have hEq : (fun s => Real.sin s*(-d (R s))) = -(fun s => Real.sin s*d s) ∘ R := by
        funext s
        change Real.sin s*(-d (R s)) = -(Real.sin (R s)*d (R s))
        rw [hRs,mul_neg]
      rw [hEq]
      simpa only [mul_neg_one,neg_neg] using hh
    have hmR : (∫ t in (0:ℝ)..π, Real.sin t*g (R t)) = 1 := by
      calc
        _ = ∫ t in (0:ℝ)..π, Real.sin (R t)*g (R t) := by simp only [hRs]
        _ = 1 := by
          change (∫ t in (0:ℝ)..π, (fun u => Real.sin u*g u) (π-t)) = 1
          have he := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π)
            (fun t => Real.sin t*g t) π
          rw [sub_self,sub_zero] at he
          exact he.trans hm
    have hle := polarMass_upper_at_max (g := g ∘ R) (d := fun t => -d (R t))
      (D := D ∘ R) hΛ (hR₁ hx) (show R x ≤ π/2 by dsimp [R]; linarith)
      (hc.comp hR.continuousOn hR₁) (hd.neg.comp hR.continuousOn hR₁) hgR hDR
      (fun t ht => by simpa only [Function.comp_apply,hRs] using hDle (R t) (hR₂ ht))
      (fun t ht => h0 (R t) (hR₁ ht)) (fun t ht => by
        change g (R t) ≤ g (R (R x))
        rw [hRi]
        exact hmax (hR₁ ht))
      hmR
    simpa only [Function.comp_apply,hRi] using hle


def polarModeContinuous (m : ℤ) (n : ℕ) : C(Icc (0:ℝ) π,ℂ) :=
  ⟨fun θ => sphericalPolarMode m n θ,
    continuousOn_iff_continuous_domRestrict.1 (sphericalPolarMode_eigenfunction 0 m n).cont⟩

private def polarObservationWeights (m : ℤ) : lp (fun _ : ℕ => ℂ) 2 := by
  let w := fun n => ((Real.sqrt (16*π/(sphericalValue m n+1)) : ℝ) : ℂ)
  refine ⟨w,memℓp_gen ?_⟩
  have hSum : Summable (fun n : ℕ => (32*π)*(((n:ℝ)+1)^2)⁻¹) := by
    have hs := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add,Nat.cast_one] using hs.mul_left (32*π)
  apply hSum.of_nonneg_of_le (fun _ => by positivity)
  intro n
  have hs : 0 ≤ sphericalValue m n := sphericalValue_nonneg m n
  have hπ := Real.pi_pos
  have hcmp : ((n:ℝ)+1)^2 ≤ 2*(sphericalValue m n+1) := by
    unfold sphericalValue
    have hmn := Nat.cast_nonneg (α := ℝ) m.natAbs
    nlinarith [sq_nonneg (n:ℝ),sq_nonneg (m.natAbs:ℝ),mul_nonneg hmn (Nat.cast_nonneg (α := ℝ) n)]
  have hpow : (2:ENNReal).toReal = 2 := by norm_num
  rw [hpow,Real.rpow_two]
  change ‖(Real.sqrt (16*π/(sphericalValue m n+1)):ℂ)‖^2 ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 16*π by positivity)]

private def polarObservationTerm (m : ℤ) (u : AngularCoefficients) (n : ℕ) : C(Icc (0:ℝ) π,ℂ) :=
  (u n/((sphericalValue m n+1:ℝ):ℂ)) • polarModeContinuous m n

private theorem polarObservationTerm_norm (m : ℤ) (u : AngularCoefficients) (n : ℕ) :
    ‖polarObservationTerm m u n‖ ≤ ‖u n‖*‖polarObservationWeights m n‖ := by
  let L := sphericalValue m n+1
  let w := Real.sqrt (16*π/L)
  have hL : 0 < L := by dsimp [L]; linarith [sphericalValue_nonneg m n]
  have hw := Real.sqrt_nonneg (16*π/L)
  have hwSq := Real.sq_sqrt (by positivity : 0 ≤ 16*π/L)
  have hBound : ‖polarModeContinuous m n‖ ≤ L*w := by
    apply ((polarModeContinuous m n).norm_le (mul_nonneg hL.le hw)).2
    intro θ
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hL.le hw)
    rw [mul_pow,show w^2 = 16*π/L from hwSq]
    have he : L^2*(16*π/L) = 16*π*L := by field_simp
    rw [he]
    exact sphericalPolarMode_pointwise_sq m n θ.property
  change ‖(u n/(L:ℂ)) • polarModeContinuous m n‖ ≤ ‖u n‖*‖(w:ℂ)‖
  rw [norm_smul,norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le,
    Complex.norm_real,Real.norm_of_nonneg hw]
  calc
    _ ≤ (‖u n‖/L)*(L*w) := mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by
      field_simp
      rfl

private theorem polarObservationTerm_summable (m : ℤ) (u : AngularCoefficients) :
    Summable (fun n => polarObservationTerm m u n) :=
  (lp.summable_mul (by simpa using Real.HolderConjugate.two_two) u
    (polarObservationWeights m)).of_norm_bounded (polarObservationTerm_norm m u)

/-- Continuous polar reconstruction in the coordinate `(1+S)u` of the spherical graph domain. -/
def polarGraphObservation (m : ℤ) : AngularCoefficients →L[ℂ] C(Icc (0:ℝ) π,ℂ) := by
  let A : AngularCoefficients →ₗ[ℂ] C(Icc (0:ℝ) π,ℂ) :=
    { toFun := fun u => ∑' n, polarObservationTerm m u n
      map_add' := fun u v => by
        rw [← (polarObservationTerm_summable m u).tsum_add (polarObservationTerm_summable m v)]
        apply tsum_congr
        intro n
        simp only [polarObservationTerm,lp.coeFn_add,Pi.add_apply,add_div]
        exact add_smul (u n/((sphericalValue m n+1:ℝ):ℂ))
          (v n/((sphericalValue m n+1:ℝ):ℂ)) (polarModeContinuous m n)
      map_smul' := fun c u => by
        rw [RingHom.id_apply,← (polarObservationTerm_summable m u).tsum_const_smul c]
        apply tsum_congr
        intro n
        simp [polarObservationTerm,smul_smul,mul_div_assoc] }
  refine A.mkContinuous ‖polarObservationWeights m‖ (fun u => ?_)
  change ‖∑' n, polarObservationTerm m u n‖ ≤ _
  have h := lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two)
    u (polarObservationWeights m)
  exact (tsum_of_norm_bounded h.1.hasSum (polarObservationTerm_norm m u)).trans (h.2.trans_eq (mul_comm _ _))

/-- Bounded coordinatewise continuous families are continuous after
reconstructing the polar graph profile. -/
theorem polarGraphObservation_continuous_of_coordinates
    {X : Type*} [TopologicalSpace X] (m : ℤ) {u : X → AngularCoefficients}
    {B : ℝ} (hu : ∀ x, ‖u x‖ ≤ B)
    (hCoord : ∀ j, Continuous (fun x => u x j)) :
    Continuous (fun x => polarGraphObservation m (u x)) := by
  let w := polarObservationWeights m
  let app (n : ℕ) (x : X) := ∑ j ∈ Finset.range n, polarObservationTerm m (u x) j
  let buf (n : ℕ) : AngularCoefficients :=
    w-∑ j ∈ Finset.range n, lp.single 2 j (w j)
  have hApp (n : ℕ) : Continuous (app n) :=
    continuous_finsetSum _ fun j _ => ((hCoord j).div_const _).smul continuous_const
  have hBuf : Tendsto buf atTop (𝓝 0) := by
    have h := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) w).tendsto_sum_nat
    simpa only [buf,sub_self] using (tendsto_const_nhds (x := w)).sub h
  have hBufPoint (n j : ℕ) : buf n j = if j ∈ Finset.range n then 0 else w j := by
    let L := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
    change L (buf n) = _
    dsimp only [buf]
    rw [map_sub,map_sum]
    change w j-∑ k ∈ Finset.range n, lp.single 2 k (w k) j = _
    simp only [lp.single_apply,Pi.single_apply,Finset.mem_range]
    split <;> simp_all
  have hBound (n : ℕ) (x : X) :
      ‖polarGraphObservation m (u x)-app n x‖ ≤ B*‖buf n‖ := by
    let q (j : ℕ) := if j ∈ Finset.range n then 0 else polarObservationTerm m (u x) j
    have hq (j : ℕ) : ‖q j‖ ≤ ‖u x j‖*‖buf n j‖ := by
      by_cases hj : j ∈ Finset.range n
      · simp only [q,ite_eq_left hj,hBufPoint,norm_zero,mul_zero,le_refl]
      · simpa only [q,hBufPoint,ite_eq_right hj,w] using polarObservationTerm_norm m (u x) j
    have hW := lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two) (u x) (buf n)
    have hN := tsum_of_norm_bounded hW.1.hasSum hq
    have hs := polarObservationTerm_summable m (u x)
    let a := fun j => polarObservationTerm m (u x) j
    let aₙ := (Finset.range n : Set ℕ).indicator a
    have hOutside (j : ℕ) (hj : j ∉ Finset.range n) : aₙ j = 0 := indicator_of_notMem hj _
    have hFinite : Summable aₙ := summable_of_ne_finset_zero hOutside
    have hSum : (∑' j, aₙ j) = app n x := by
      rw [tsum_eq_sum hOutside]
      exact Finset.sum_congr rfl (fun j hj => indicator_of_mem hj _)
    have hSeries : (∑' j, q j) = polarGraphObservation m (u x)-app n x := by
      rw [show q = fun j => a j-aₙ j by
        funext j
        by_cases hj : j ∈ Finset.range n
        · rw [show q j = 0 from ite_eq_left hj,show aₙ j = a j from indicator_of_mem hj _,sub_self]
        · rw [show q j = a j from ite_eq_right hj,show aₙ j = 0 from indicator_of_notMem hj _,sub_zero],
        hs.tsum_sub hFinite,hSum]
      rfl
    rw [← hSeries]
    exact hN.trans (hW.2.trans (mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _)))
  have hSmall : Tendsto (fun n => B*‖buf n‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hBuf.norm.const_mul B
  have hUniform : TendstoUniformly app (fun x => polarGraphObservation m (u x)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hSmall.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_eq_norm]
    exact (hBound n x).trans_lt hn
  exact hUniform.continuous (Eventually.of_forall hApp).frequently

/-- The observation norm has a single bound for all azimuthal indices. -/
theorem polarGraphObservation_uniform_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, ‖polarGraphObservation m‖ ≤ C := by
  refine ⟨‖polarObservationWeights 0‖,norm_nonneg _,fun m => ?_⟩
  calc
    _ ≤ ‖polarObservationWeights m‖ := by
      unfold polarGraphObservation
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
    _ ≤ _ := by
      apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
      intro n
      change ‖(Real.sqrt (16*π/(sphericalValue m n+1)):ℂ)‖ ≤
        ‖(Real.sqrt (16*π/(sphericalValue 0 n+1)):ℂ)‖
      rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      have hn : (n:ℝ) ≤ (m.natAbs:ℝ)+n := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hS : sphericalValue 0 n ≤ sphericalValue m n := by
        unfold sphericalValue
        simp only [Int.natAbs_zero,Nat.cast_zero,zero_add]
        exact mul_le_mul hn (add_le_add hn le_rfl) (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity)
        (by linarith [sphericalValue_nonneg 0 n]) (add_le_add hS le_rfl)

/-- On the graph domain the reconstruction is the uniformly convergent spherical series. -/
theorem polarGraphObservation_hasSum (m : ℤ) (u : AngularCoefficients) (hu : SphericalDomain m u) :
    HasSum (fun n => u n • polarModeContinuous m n)
      (polarGraphObservation m (u+sphericalOperator m u hu)) := by
  have h := (polarObservationTerm_summable m (u+sphericalOperator m u hu)).hasSum
  change HasSum _ (∑' n, polarObservationTerm m (u+sphericalOperator m u hu) n)
  convert h using 1
  funext n
  unfold polarObservationTerm
  rw [lp.coeFn_add,Pi.add_apply,sphericalOperator_apply]
  congr 1
  have hne : ((sphericalValue m n+1:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [sphericalValue_nonneg m n])
  apply (eq_div_iff hne).2
  push_cast
  ring

end
end ExtremalKerr.AngularSpectral
