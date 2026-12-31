import ExtremalKerr.KerrCauchyStrong
import ExtremalKerr.KerrSourceWeight
import ExtremalKerr.KerrWeightedResponse

/-! Identification of the high-line Cauchy transform for forcing reaching the horizon. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter Set MeasureTheory Metric Radial Radial.Entire
open scoped Topology

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

/-- The difference of two continuous weighted square-integrable profiles
is admissible for the same radial Green estimate. -/
theorem weighted_sq_sub {w : ℝ → ℝ} {u v : ℝ → AngularCoefficients}
    (hw : Continuous w) (hu : Continuous u) (hv : Continuous v)
    (hU : Integrable fun x => ‖(w x:ℂ) • u x‖^2)
    (hV : Integrable fun x => ‖(w x:ℂ) • v x‖^2) :
    Integrable (fun x => ‖(w x:ℂ) • (u x-v x)‖^2) := by
  have hC : Continuous (fun x => ‖(w x:ℂ) • (u x-v x)‖^2) :=
    ((Complex.continuous_ofReal.comp hw).smul (hu.sub hv)).norm.pow 2
  apply ((hU.add hV).const_mul 2).mono' hC.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _),smul_sub]
  let a : AngularCoefficients := (w x:ℂ) • u x
  let b : AngularCoefficients := (w x:ℂ) • v x
  change ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖-‖b‖)])

set_option maxHeartbeats 650000 in
/-- Every regular angular contour of the strong weighted solution agrees
with the projected Green response of its source. -/
theorem kerrContourSource_matches_weighted {M : ℝ} (hM : 0 < M) (m : ℤ)
    {c ζ : ℂ} {r : ℝ} (hr : 0 < r) (hζ : 0 < ζ.im)
    (hReg : ∀ z ∈ closedBall c r, (ζ,z) ∈ kerrModeRegular hM (m:ℝ))
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    {J u v : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hDom : ∀ x, SphericalDomain m (u x))
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v (J x-kerrModeAxisQ M (m:ℝ) (ζ,0) x • u x +
      (sphericalOperator m (u x) (hDom x) + kerrModePotential M m ζ (u x))) x)
    (hJw : Integrable fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2)
    (hUw : Integrable fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • u x‖^2) (y : ℝ) :
    normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r (u y) =
      kerrContourSource hM m c r ζ J y := by
  let V := kerrModePotential M m ζ
  let R := angularResolvent m V
  let w := kerrAxisWeight M ζ.im
  let B := fun z => kerrModeResponse hM (m:ℝ) (ζ,z) J y
  let D := fun z => kerrModeResponse hM (m:ℝ) (ζ,z) u y
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hw : Continuous w := continuous_kerrAxisWeight M ζ.im
  have hEq : EqOn (fun z => R z (u y)) (fun z => R z (B z)-D z) (sphere c r) := by
    intro z hz
    let T := R z
    let Tr := T.restrictScalars ℝ
    let Jz := fun x => T (J x)-u x
    have hRc : (ζ,z) ∈ kerrModeRegular hM (m:ℝ) := hReg z (sphere_subset_closedBall hz)
    have hJzc : Continuous Jz := (T.continuous.comp hJ).sub huc
    have hJzw : Integrable (fun x => ‖(w x:ℂ) • Jz x‖^2) :=
      weighted_sq_sub hw (T.continuous.comp hJ) huc (weighted_sq_map hw hJ T hJw) hUw
    have hUzw : Integrable (fun x => ‖(w x:ℂ) • T (u x)‖^2) := weighted_sq_map hw huc T hUw
    have hU (x : ℝ) : HasDerivAt (fun t => T (u t)) (T (v x)) x :=
      Tr.hasFDerivAt.comp_hasDerivAt x (hu x)
    have hV (x : ℝ) : HasDerivAt (fun t => T (v t))
        (Jz x - kerrModeAxisQ M (m:ℝ) (ζ,z) x • T (u x)) x := by
      apply (Tr.hasFDerivAt.comp_hasDerivAt x (hv x)).congr_deriv
      have he := angularResolvent_left (hSep z hz) (hUnit z hz) (u x) (hDom x)
      change T (z • u x - sphericalOperator m (u x) (hDom x) - V (u x)) = u x at he
      rw [map_sub,map_sub,map_smul] at he
      have hAction : T (sphericalOperator m (u x) (hDom x) + V (u x)) =
          z • T (u x) - u x := calc
        _ = z • T (u x) - (z • T (u x) - T (sphericalOperator m (u x) (hDom x)) - T (V (u x))) := by
          rw [map_add]
          abel
        _ = _ := congrArg (fun a => z • T (u x)-a) he
      change T (J x-kerrModeAxisQ M (m:ℝ) (ζ,0) x • u x +
        (sphericalOperator m (u x) (hDom x) + V (u x))) = _
      rw [map_add,map_sub,map_smul,hAction,kerrModeAxisQ_sub M (m:ℝ) ζ z x,sub_smul]
      dsimp only [Jz]
      abel
    have hMatch := kerrModeResponse_matches_weighted hM (m:ℝ) hζ hRc
      hJzc hJzw hUzw hU hV y
    let K := fun x => kerrModeGreen hM (m:ℝ) y x (ζ,z)
    have hIB : Integrable (fun x => K x • J x) :=
      kerrModeResponse_weighted_integrable hM (m:ℝ) y hζ hRc hJ hJw
    have hID : Integrable (fun x => K x • u x) :=
      kerrModeResponse_weighted_integrable hM (m:ℝ) y hζ hRc huc hUw
    have hIT : Integrable (fun x => K x • T (J x)) := by
      have ht := Tr.integrable_comp hIB
      change Integrable (fun x => T (K x • J x)) at ht
      simpa only [map_smul] using ht
    have hMap : (∫ x, K x • T (J x)) = T (∫ x, K x • J x) := by
      have ht := Tr.integral_comp_comm hIB
      change (∫ x, T (K x • J x)) = T (∫ x, K x • J x) at ht
      simpa only [map_smul] using ht
    change T (u y) = T (B z)-D z
    rw [← hMatch]
    change (∫ x, K x • Jz x) = T (∫ x, K x • J x) - ∫ x, K x • u x
    simp only [Jz,smul_sub,integral_sub hIT hID,hMap]
  have hB : DiffContOnCl ℂ B (ball c r) := kerrModeResponse_weighted_holomorphicDisk hM (m:ℝ)
    y hζ hReg hJ hJw
  have hD : DiffContOnCl ℂ D (ball c r) := kerrModeResponse_weighted_holomorphicDisk hM (m:ℝ)
    y hζ hReg huc hUw
  have hsc : sphere c r ⊆ closure (ball c r) := by
    rw [closure_ball _ hr.ne']
    exact sphere_subset_closedBall
  have hR : ContinuousOn R (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const V) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hD₀ : normalizedCircle D c r = 0 := by
    unfold normalizedCircle
    rw [hD.circleIntegral_eq_zero hr.le,smul_zero]
  let L := ContinuousLinearMap.apply ℂ AngularCoefficients (u y)
  change L (normalizedCircle R c r) = normalizedCircle (fun z => R z (B z)) c r
  rw [normalizedCircle_map L (hR.circleIntegrable hr.le)]
  change normalizedCircle (fun z => R z (u y)) c r = _
  rw [normalizedCircle_congr hr.le hEq,← normalizedCircle_sub ((hR.clm_apply (hB.continuousOn.mono hsc)).circleIntegrable hr.le)
      ((hD.continuousOn.mono hsc).circleIntegrable hr.le),hD₀,sub_zero]

end
end ExtremalKerr.AngularSpectral

namespace ExtremalKerr
noncomputable section
open Complex Filter Set MeasureTheory Metric AngularSpectral Radial.Entire Chart
open scoped Topology
attribute [local instance] positivePeriod

/-- The actual high imaginary-frequency transform agrees with the continued
Green contour for its weighted source, including sources reaching the horizon. -/
theorem CauchyEstimates.highLine_matchesGreen_horizon {M R₀ v γ b : ℝ} {χ : ℝ → ℂ}
    {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℤ) (c : ℂ) (r : ℝ),
      let ζ : ℂ := (s:ℂ)*I
      let L := logarithmicSourceCoefficients M b s (h.components.continuous 0) m
      let V := kerrModePotential M m ζ
      let P := normalizedCircle (angularResolvent m V) c r
      0 < r →
      (∀ z ∈ closedBall c r, (ζ,z) ∈ kerrModeRegular hM (m:ℝ)) →
      (∀ z ∈ sphere c r, uniformlySeparated m z) →
      (∀ z ∈ sphere c r, IsUnit (neumannFactor m V z)) →
      ∀ y, P (kerrLaplaceState M h.cont χ ζ m y) = kerrContourSource hM m c r ζ L y := by
  filter_upwards [h.highLineStrong hM] with s hs
  intro m c r
  dsimp only
  intro hr hReg hSep hUnit
  obtain ⟨hI,V₁,hDom,hR,hV⟩ := hs.2 m
  let ζ : ℂ := (s:ℂ)*I
  have hIm : ζ.im = s := by simp [ζ,mul_im]
  have hζ : 0 < ζ.im := hIm.symm ▸ hs.1
  have hL := logarithmicSourceCoefficients_continuous M b s (h.components.continuous 0) m
  exact kerrContourSource_matches_weighted hM m hr hζ hReg hSep hUnit hL hDom hR hV
    (by simpa only [hIm] using h.logarithmicSource_weighted hM s m)
    (by simpa only [hIm] using hI)

end
end ExtremalKerr
