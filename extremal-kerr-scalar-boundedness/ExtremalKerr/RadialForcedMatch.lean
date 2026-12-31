import ExtremalKerr.RadialFiniteUniqueness
import ExtremalKerr.RadialGreenVector
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Identification of weighted solutions of the forced radial equation. -/

namespace ExtremalKerr.Radial
noncomputable section
open Filter MeasureTheory Set
open scoped Topology

private theorem forced_wronskian_primitive {q h dh u v p A : ℝ → ℂ} {w : ℝ → ℝ}
    (hh : Solves q h dh) (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (p t-q t*u t) t)
    (hA : ∀ t, HasDerivAt A (h t*p t) t)
    (hw : ∀ t, 0 < w t) (hi : Integrable fun t => ‖(w t:ℂ)*u t‖^2)
    {l : Filter ℝ} (hl : l = atBot ∨ l = atTop)
    (he : Tendsto A l (𝓝 0))
    (h₁ : Tendsto (fun t => ‖h t‖ / w t) l (𝓝 0))
    (h₂ : Tendsto (fun t => ‖dh t‖ / w t) l (𝓝 0)) (y : ℝ) :
    wr (h y) (dh y) (u y) (v y) = A y := by
  let B := fun t => wr (h t) (dh t) (u t) (v t)
  have hB (t : ℝ) : HasDerivAt B (h t*p t) t := by
    convert ((hh.first t).mul (hv t)).sub ((hh.second t).mul (hu t)) using 1
    · rfl
    · ring
  have hD (t : ℝ) : HasDerivAt (fun x => B x-A x) 0 t := by
    change HasDerivAt (B - A) 0 t
    simpa using (hB t).sub (hA t)
  let W := B y-A y
  have hC (t : ℝ) : B t - A t = W :=
    is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt) (fun x => (hD x).deriv) t y
  have hlim : Tendsto B l (𝓝 W) := by
    have hT := tendsto_const_nhds (x := W) (f := l) |>.add he
    rw [add_zero] at hT
    refine hT.congr fun t => ?_
    rw [← hC t]
    ring
  have hW : W = 0 := wronskian_limit_zero_of_weighted_end hh.first
    (continuous_iff_continuousAt.mpr fun t => (hh.second t).continuousAt)
    hu (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)
    hw hi hl h₁ h₂ hlim
  exact sub_eq_zero.mp hW

theorem radialInverse_eq_weighted {q H dH G dG u v p : ℝ → ℂ} {w : ℝ → ℝ} {W : ℂ}
    (hH : Solves q H dH) (hG : Solves q G dG) (hW : W ≠ 0)
    (hWG : ∀ t, wr (H t) (dH t) (G t) (dG t) = W)
    (hw : ∀ t, 0 < w t) (hi : Integrable fun t => ‖(w t:ℂ)*u t‖^2)
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (p t-q t*u t) t)
    (hp : Continuous p)
    (hL : ∀ y, IntegrableOn (H*p) (Iio y)) (hR : ∀ y, IntegrableOn (G*p) (Ioi y))
    (hH₁ : Tendsto (fun t => ‖H t‖/w t) atBot (𝓝 0))
    (hH₂ : Tendsto (fun t => ‖dH t‖/w t) atBot (𝓝 0))
    (hG₁ : Tendsto (fun t => ‖G t‖/w t) atTop (𝓝 0))
    (hG₂ : Tendsto (fun t => ‖dG t‖/w t) atTop (𝓝 0)) (y : ℝ) :
    radialInverse H G p W y = u y := by
  have hHC : Continuous H := continuous_iff_continuousAt.mpr fun t => (hH.first t).continuousAt
  have hGC : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG.first t).continuousAt
  have hLeft : wr (H y) (dH y) (u y) (v y) = leftIntegral (H*p) y :=
    forced_wronskian_primitive hH hu hv (leftIntegral_deriv (hHC.mul hp) hL) hw hi
      (Or.inl rfl) (tendsto_integral_Iio_zero tendsto_id) hH₁ hH₂ y
  have hZero : Tendsto (rightIntegral (G*p)) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hZeroNeg := hZero.neg
  rw [neg_zero] at hZeroNeg
  have hRight : wr (G y) (dG y) (u y) (v y) = -rightIntegral (G*p) y :=
    forced_wronskian_primitive (A := fun t => -(rightIntegral (G*p) t)) hG hu hv
      (fun t => by
        change HasDerivAt (-rightIntegral (G*p)) _ t
        simpa using (rightIntegral_deriv (hGC.mul hp) hR t).neg)
      hw hi (Or.inr rfl) hZeroNeg hG₁ hG₂ y
  have hR' : rightIntegral (G*p) y = -wr (G y) (dG y) (u y) (v y) :=
    by linear_combination hRight
  rw [radialInverse,div_eq_iff hW,← hLeft,hR',← hWG y]
  unfold wr
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

theorem radialInverseVector_eq_weighted {q H dH G dG : ℝ → ℂ} {u v p : ℝ → E}
    {w : ℝ → ℝ} {W : ℂ} (hH : Solves q H dH) (hG : Solves q G dG) (hW : W ≠ 0)
    (hWG : ∀ t, wr (H t) (dH t) (G t) (dG t) = W)
    (hwc : Continuous w) (hw : ∀ t, 0 < w t) (hi : Integrable fun t => ‖(w t:ℂ) • u t‖^2)
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (p t-q t • u t) t)
    (hp : Continuous p)
    (hL : ∀ y, IntegrableOn (fun x => H x • p x) (Iio y))
    (hR : ∀ y, IntegrableOn (fun x => G x • p x) (Ioi y))
    (hH₁ : Tendsto (fun t => ‖H t‖/w t) atBot (𝓝 0))
    (hH₂ : Tendsto (fun t => ‖dH t‖/w t) atBot (𝓝 0))
    (hG₁ : Tendsto (fun t => ‖G t‖/w t) atTop (𝓝 0))
    (hG₂ : Tendsto (fun t => ‖dG t‖/w t) atTop (𝓝 0)) (y : ℝ) :
    (∫ x, greenKernel H G W y x • p x) = u y := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  by_contra h
  obtain ⟨L,hLne⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (sub_ne_zero.mpr h)
  apply hLne
  rw [map_sub,sub_eq_zero]
  let Lr := L.restrictScalars ℝ
  have hLs (t : ℝ) : IntegrableOn (H*(fun x => L (p x))) (Iio t) := by
    change Integrable (fun x => H x*L (p x)) (volume.restrict (Iio t))
    simpa only [Function.comp_def,Lr,ContinuousLinearMap.coe_restrictScalars', map_smul,
      smul_eq_mul,Pi.mul_apply] using Lr.integrable_comp (hL t)
  have hRs (t : ℝ) : IntegrableOn (G*(fun x => L (p x))) (Ioi t) := by
    change Integrable (fun x => G x*L (p x)) (volume.restrict (Ioi t))
    simpa only [Function.comp_def,Lr,ContinuousLinearMap.coe_restrictScalars', map_smul,
      smul_eq_mul,Pi.mul_apply] using Lr.integrable_comp (hR t)
  have hV (t : ℝ) : HasDerivAt (fun x => L (v x)) (L (p t)-q t*L (u t)) t := by
    change HasDerivAt (⇑L ∘ v) _ t
    simpa only [Lr,ContinuousLinearMap.coe_restrictScalars',map_sub,map_smul,smul_eq_mul] using
      Lr.hasFDerivAt.comp_hasDerivAt t (hv t)
  have hU (t : ℝ) : HasDerivAt (fun x => L (u x)) (L (v t)) t :=
    Lr.hasFDerivAt.comp_hasDerivAt t (hu t)
  have hI : Integrable (fun t => ‖(w t:ℂ)*L (u t)‖^2) := by
    simpa only [smul_eq_mul] using weighted_sq_map hwc huc L hi
  have hInv := radialInverse_eq_weighted hH hG hW hWG hw hI hU hV
    (L.continuous.comp hp) hLs hRs hH₁ hH₂ hG₁ hG₂ y
  have hMap : L (∫ x, greenKernel H G W y x • p x) =
      ∫ x, greenKernel H G W y x * L (p x) := by
    simpa only [Lr,ContinuousLinearMap.coe_restrictScalars',map_smul, smul_eq_mul] using
      (Lr.integral_comp_comm (radialInverseVector_integral (W := W) hL hR y).1).symm
  exact hMap.trans ((inverse_integral hLs hRs y).2.trans hInv)

end
end ExtremalKerr.Radial
