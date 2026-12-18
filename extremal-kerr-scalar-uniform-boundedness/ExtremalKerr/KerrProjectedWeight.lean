import ExtremalKerr.KerrProjectedEquation
import ExtremalKerr.KerrWeightedEnds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The compactly forced contour response lies in the physical radial weighted space. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set MeasureTheory
open Radial Radial.Entire

local instance kerrWeightAmbientNormed : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance kerrWeightAmbientTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

/-- A uniform estimate of the compact radial source integral on each tail. -/
private theorem kerrModeResponse_weight_tail {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ : ℂ}
    (hζ : 0 < ζ.im) {K : Set ℂ} (hK : IsCompact K)
    (hReg : ∀ ν ∈ K, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) :
    ∃ D Cleft Cright : ℝ, 0 ≤ D ∧ 0 ≤ Cleft ∧ 0 ≤ Cright ∧
      (∀ ν ∈ K, ∀ y ≤ -D,
        kerrAxisWeight M ζ.im y * ‖kerrModeResponse hM (m:ℝ) (ζ,ν) J y‖ ≤
          Cleft * Real.exp (y/2)) ∧
      (∀ ν ∈ K, ∀ y ≥ D,
        kerrAxisWeight M ζ.im y * ‖kerrModeResponse hM (m:ℝ) (ζ,ν) J y‖ ≤
          Cright * Real.exp (-y/2)) := by
  let H := fun ν x => (kerrHorizonAxis hM (m:ℝ) (ζ,ν) x).1
  let G := fun ν x => (kerrInfinityAxis hM (m:ℝ) (ζ,ν) x).1
  let W := fun ν => kerrModeWronskian hM (m:ℝ) (ζ,ν)
  let w := kerrAxisWeight M ζ.im
  let S := K ×ˢ Icc a b
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let v := μ.real univ
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hSK : IsCompact S := hK.prod isCompact_Icc
  have hP : MapsTo (fun p : ℂ × ℝ => ((ζ,p.1),p.2)) S
      (kerrModeParameters M (m:ℝ) ×ˢ univ) :=
    fun p hp => ⟨(hReg p.1 hp.1).1,mem_univ _⟩
  have hMap : Continuous (fun p : ℂ × ℝ => ((ζ,p.1),p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  obtain ⟨hH,hG⟩ := kerrModeAxis_joint hM (m:ℝ)
  have hW : ContinuousOn (fun p : ℂ × ℝ => W p.1) S :=
    (kerrModeWronskian_joint hM (m:ℝ)).comp
      (continuous_const.prodMk continuous_fst).continuousOn (fun p hp => (hReg p.1 hp.1).1)
  have hInv : ContinuousOn (fun p : ℂ × ℝ => (W p.1)⁻¹) S :=
    hW.inv₀ (fun p hp => (hReg p.1 hp.1).2)
  have hBJ : ContinuousOn (fun p : ℂ × ℝ => J p.2) S := (hJ.comp continuous_snd).continuousOn
  have hHl : ContinuousOn (fun p : ℂ × ℝ => (H p.1 p.2 / W p.1) • J p.2) S :=
    ((hH.fst.comp hMap.continuousOn hP).mul hInv).smul hBJ
  have hGr : ContinuousOn (fun p : ℂ × ℝ => (G p.1 p.2 / W p.1) • J p.2) S :=
    ((hG.fst.comp hMap.continuousOn hP).mul hInv).smul hBJ
  obtain ⟨Bleft,hBleft⟩ := hSK.exists_bound_of_continuousOn hGr
  obtain ⟨Bright,hBright⟩ := hSK.exists_bound_of_continuousOn hHl
  have hIntLeft (ν : ℂ) (hν : ν ∈ K) :
      ‖∫ x, (G ν x / W ν) • J x ∂μ‖ ≤ max 0 Bleft * v := by
    apply norm_integral_le_of_norm_le_const
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (hBleft (ν,x) ⟨hν,hx⟩).trans (le_max_right ..)
  have hIntRight (ν : ℂ) (hν : ν ∈ K) :
      ‖∫ x, (H ν x / W ν) • J x ∂μ‖ ≤ max 0 Bright * v := by
    apply norm_integral_le_of_norm_le_const
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (hBright (ν,x) ⟨hν,hx⟩).trans (le_max_right ..)
  have hresp (ν : ℂ) (y : ℝ) :
      kerrModeResponse hM (m:ℝ) (ζ,ν) J y =
        ∫ x, (H ν (min y x) * G ν (max y x) / W ν) • J x ∂μ := by
    change (∫ x, (H ν (min y x) * G ν (max y x) / W ν) • J x) = _
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hSupport x hx,smul_zero])).symm
  obtain ⟨D₀,Cleft,Cright,hD₀,hCL,hCR,hLeft,hRight⟩ := kerrModeAxis_weighted_tailBounds hM (m:ℝ) hζ hK
  let D := max D₀ (max (-a) b)
  have hDD : D₀ ≤ D := le_max_left _ _
  have hDa : -a ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDb : b ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,Cleft*(max 0 Bleft*v),Cright*(max 0 Bright*v),hD₀.trans hDD,
    by positivity,by positivity,?_,?_⟩
  · intro ν hν y hy
    have hResp : kerrModeResponse hM (m:ℝ) (ζ,ν) J y =
        H ν y • (∫ x, (G ν x/W ν) • J x ∂μ) := by
      rw [hresp,← integral_smul]
      apply integral_congr_ae
      refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
      have hxy : y ≤ x := by linarith [hx.1]
      dsimp only
      rw [min_eq_left hxy,max_eq_right hxy,smul_smul,mul_div_assoc]
    rw [hResp,norm_smul,← mul_assoc]
    calc
      _ ≤ (Cleft*Real.exp (y/2))*(max 0 Bleft*v) :=
        mul_le_mul (hLeft ν hν y (by linarith)) (hIntLeft ν hν) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · intro ν hν y hy
    have hResp : kerrModeResponse hM (m:ℝ) (ζ,ν) J y =
        G ν y • (∫ x, (H ν x/W ν) • J x ∂μ) := by
      rw [hresp,← integral_smul]
      apply integral_congr_ae
      refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
      have hxy : x ≤ y := by linarith [hx.2]
      dsimp only
      rw [min_eq_right hxy,max_eq_left hxy,smul_smul,mul_comm (H ν x) (G ν y),mul_div_assoc]
    rw [hResp,norm_smul,← mul_assoc]
    calc
      _ ≤ (Cright*Real.exp (-y/2))*(max 0 Bright*v) :=
        mul_le_mul (hRight ν hν y (hDD.trans hy)) (hIntRight ν hν) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The actual compact-source contour response satisfies the same weighted
square-integrability condition as a Laplace transformed exterior solution. -/
theorem kerrContourSource_integrable_weighted {M : ℝ} (hM : 0 < M) (m : ℤ)
    {c ζ : ℂ} {r : ℝ} (hr : 0 < r) (hζ : 0 < ζ.im)
    (hReg : ∀ ν ∈ closedBall c r, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) :
    Integrable fun y => ‖(kerrAxisWeight M ζ.im y:ℂ) • kerrContourSource hM m c r ζ J y‖^2 := by
  let w := kerrAxisWeight M ζ.im
  let R := angularResolvent m (kerrModePotential M m ζ)
  let u := kerrContourSource hM m c r ζ J
  let f := fun y => ‖(w y:ℂ) • u y‖^2
  have hw : Continuous w := by unfold w kerrAxisWeight; fun_prop
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun y =>
    (kerrContourSource_equation hM m hr hζ hReg hSep hUnit hJ hSupport y).1.continuousAt
  have hf : Continuous f := ((Complex.continuous_ofReal.comp hw).smul hu).norm.pow 2
  have hRc : ContinuousOn R (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => kerrModePotential M m ζ)
      differentiableAt_id (differentiableAt_const _) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hRc
  obtain ⟨D,Cleft,Cright,hD,hCL,hCR,hLeft,hRight⟩ :=
    kerrModeResponse_weight_tail hM m hζ (isCompact_sphere c r)
      (fun ν hν => hReg ν (sphere_subset_closedBall hν)) hJ hSupport
  have hCircle (y C : ℝ)
      (hbound : ∀ z ∈ sphere c r, w y * ‖kerrModeResponse hM (m:ℝ) (ζ,z) J y‖ ≤ C) :
      ‖(w y:ℂ) • u y‖ ≤ r * (max 0 B*C) := by
    change ‖(w y:ℂ) • normalizedCircle (fun z => R z (kerrModeResponse hM (m:ℝ) (ζ,z) J y)) c r‖ ≤ _
    unfold normalizedCircle
    rw [smul_comm (w y:ℂ),← circleIntegral.integral_smul]
    apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
    intro z hz
    rw [norm_smul,norm_real,Real.norm_of_nonneg (kerrAxisWeight_pos hM _ _).le]
    calc
      _ ≤ w y * (‖R z‖ * ‖kerrModeResponse hM (m:ℝ) (ζ,z) J y‖) :=
        mul_le_mul_of_nonneg_left ((R z).le_opNorm _) (kerrAxisWeight_pos hM _ _).le
      _ = ‖R z‖ * (w y * ‖kerrModeResponse hM (m:ℝ) (ζ,z) J y‖) := by ring
      _ ≤ max 0 B*C := mul_le_mul ((hB z hz).trans (le_max_right ..))
        (hbound z hz) (mul_nonneg (kerrAxisWeight_pos hM _ _).le (norm_nonneg _)) (le_max_left ..)
  have hSquare (y C s : ℝ)
      (hbound : ∀ z ∈ sphere c r, w y * ‖kerrModeResponse hM (m:ℝ) (ζ,z) J y‖ ≤ C*Real.exp (s/2)) :
      f y ≤ (r*(max 0 B*C))^2 * Real.exp s := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hCircle y _ hbound) 2
    change f y ≤ _ at hh
    have hE : Real.exp (s/2)^2 = Real.exp s := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [show r * (max 0 B*(C*Real.exp (s/2))) = (r*(max 0 B*C))*Real.exp (s/2) by ring,
      mul_pow,hE] at hh
    exact hh
  have hLeftI : IntegrableOn f (Iic (-D)) := by
    have hE : IntegrableOn Real.exp (Iic (-D)) := by
      simpa only [one_mul] using integrableOn_exp_mul_Iic (a := 1) zero_lt_one (-D)
    apply (hE.const_mul ((r*(max 0 B*Cleft))^2)).mono' hf.aestronglyMeasurable
    refine (ae_restrict_mem measurableSet_Iic).mono fun y hy => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hSquare y Cleft y (fun z hz => hLeft z hz y hy)
  have hRightI : IntegrableOn f (Ioi D) := by
    apply ((integrableOn_exp_neg_Ioi D).const_mul ((r*(max 0 B*Cright))^2)).mono' hf.aestronglyMeasurable
    refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hSquare y Cright (-y) (fun z hz => hRight z hz y (le_of_lt hy))
  have hMid : IntegrableOn f (Icc (-D) D) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hCover : Iic (-D) ∪ Icc (-D) D ∪ Ioi D = univ := by
    ext y
    simp only [mem_union,mem_Iic,mem_Icc,mem_Ioi,mem_univ,iff_true]
    rcases le_or_gt y (-D) with h|h
    · exact Or.inl (Or.inl h)
    rcases le_or_gt y D with hy|hy
    · exact Or.inl (Or.inr ⟨h.le,hy⟩)
    · exact Or.inr hy
  exact integrableOn_univ.mp (hCover ▸ (hLeftI.union hMid).union hRightI)

end
end ExtremalKerr.AngularSpectral
