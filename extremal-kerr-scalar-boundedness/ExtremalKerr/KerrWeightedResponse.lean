import ExtremalKerr.KerrWeightedEnds
import ExtremalKerr.KerrModeSource
import ExtremalKerr.RadialForcedMatch
import ExtremalKerr.HolomorphicIntegral

/-! The positive imaginary frequency Green response on weighted sources. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Metric Filter MeasureTheory
open scoped Topology

theorem continuous_kerrAxisWeight (M η : ℝ) : Continuous (kerrAxisWeight M η) := by
  unfold kerrAxisWeight
  fun_prop

private theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ,← union_compl_self (Iic (0:ℝ)),compl_Iic,integrableOn_union]
  constructor
  · have h : IntegrableOn Real.exp (Iic (0:ℝ)) := by
      simpa only [one_mul] using integrableOn_exp_mul_Iic (a := 1) zero_lt_one 0
    apply (integrableOn_congr_fun (f := Real.exp) (g := fun x => Real.exp (-|x|))
      (fun x hx => by
        change Real.exp x = Real.exp (-|x|)
        rw [abs_of_nonpos (show x ≤ 0 from hx),neg_neg]) measurableSet_Iic).mp h
  · exact (integrableOn_congr_fun
      (f := fun x => Real.exp (-x)) (g := fun x => Real.exp (-|x|))
      (fun x hx => by
        change Real.exp (-x) = Real.exp (-|x|)
        rw [abs_of_nonneg (show 0 ≤ x from (show 0 < x from hx).le)]) measurableSet_Ioi).mp
      (integrableOn_exp_neg_Ioi 0)

private theorem reciprocalBound {K : Set ℂ} {f : ℂ → ℝ → ℂ} {w : ℝ → ℝ}
    (hK : IsCompact K) (hC : ContinuousOn (fun p : ℂ × ℝ => f p.1 p.2) (K ×ˢ univ))
    (hw : Continuous w) (hw₀ : ∀ x, 0 < w x) {S : Set ℝ} (hS : IsClosed S)
    {D a : ℝ} (hD : 0 ≤ D)
    (hL : ∀ z ∈ K, ∀ x ∈ S, x ≤ -D → ‖f z x‖ / w x ≤ a*Real.exp (x/2))
    (hR : ∀ z ∈ K, ∀ x ∈ S, x ≥ D → ‖f z x‖ / w x ≤ a*Real.exp (-x/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ x ∈ S, ‖f z x‖/w x ≤ C*Real.exp (-|x|/2) := by
  have hCompact : IsCompact (K ×ˢ (Icc (-D) D ∩ S)) := hK.prod (isCompact_Icc.inter_right hS)
  have hF : ContinuousOn (fun p : ℂ × ℝ => ‖f p.1 p.2‖/w p.2) (K ×ˢ (Icc (-D) D ∩ S)) :=
    ((hC.mono (prod_mono_right (subset_univ _))).norm).div
      (hw.comp continuous_snd).continuousOn (fun p _ => (hw₀ p.2).ne')
  obtain ⟨B,hB⟩ := hCompact.exists_bound_of_continuousOn hF
  let C := max (max 0 a) (max 0 B * Real.exp (D/2))
  have hCa : a ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro z hz x hxS
  by_cases hl : x ≤ -D
  · rw [abs_of_nonpos (by linarith)]
    simpa only [neg_neg] using (hL z hz x hxS hl).trans
      (mul_le_mul_of_nonneg_right hCa (Real.exp_pos _).le)
  by_cases hr : D ≤ x
  · rw [abs_of_nonneg (hD.trans hr)]
    exact (hR z hz x hxS hr).trans (mul_le_mul_of_nonneg_right hCa (Real.exp_pos _).le)
  have hx : x ∈ Icc (-D) D := ⟨le_of_not_ge hl,le_of_not_ge hr⟩
  have hM : ‖f z x‖ / w x ≤ max 0 B := by
    have hb := hB (z,x) ⟨hz,hx,hxS⟩
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hw₀ x).le)] at hb
    exact hb.trans (le_max_right _ _)
  calc
    _ ≤ max 0 B := hM
    _ ≤ (max 0 B)*(Real.exp (D/2)*Real.exp (-|x|/2)) := by
      rw [← Real.exp_add]
      apply le_mul_of_one_le_right (le_max_left _ _)
      exact Real.one_le_exp_iff.mpr (by linarith [abs_le.mpr hx])
    _ ≤ C*Real.exp (-|x|/2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem weighted_product_bound {w : ℝ} (hw : 0 < w) {f : ℂ} {J : E} {C x : ℝ}
    (hC : 0 ≤ C) (hf : ‖f‖/w ≤ C*Real.exp (-|x|/2)) :
    ‖f • J‖ ≤ C*(Real.exp (-|x|)+‖(w:ℂ) • J‖^2) := by
  have he : Real.exp (-|x|/2)^2 = Real.exp (-|x|) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hProd : Real.exp (-|x|/2)*‖(w:ℂ) • J‖ ≤ Real.exp (-|x|)+‖(w:ℂ) • J‖^2 := by
    nlinarith [sq_nonneg (Real.exp (-|x|/2)-‖(w:ℂ) • J‖),sq_nonneg (Real.exp (-|x|/2)),
      sq_nonneg (‖(w:ℂ) • J‖)]
  calc
    ‖f • J‖ = (‖f‖/w)*‖(w:ℂ) • J‖ := by
      rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hw.le]
      field_simp
    _ ≤ (C*Real.exp (-|x|/2))*‖(w:ℂ) • J‖ :=
      mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hProd hC

private theorem kerrModeGreen_slice_joint {M : ℝ} (hM : 0 < M) (m y : ℝ)
    {ζ : ℂ} {K : Set ℂ} (hReg : ∀ z ∈ K, (ζ,z) ∈ kerrModeRegular hM m) :
    ContinuousOn (fun p : ℂ × ℝ => kerrModeGreen hM m y p.2 (ζ,p.1)) (K ×ˢ univ) := by
  let e := fun p : ℂ × ℝ => ((ζ,p.1),y,p.2)
  have hMap : Continuous e :=
    (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  have hE : MapsTo e (K ×ˢ univ) (kerrModeRegular hM m ×ˢ (univ : Set (ℝ × ℝ))) :=
    fun _ hp => ⟨hReg _ hp.1,mem_univ _⟩
  change ContinuousOn
    ((fun q : (ℂ × ℂ) × ℝ × ℝ => kerrModeGreen hM m q.2.1 q.2.2 q.1) ∘ e) (K ×ˢ univ)
  exact (kerrModeGreen_joint_spatial hM m).comp hMap.continuousOn hE

set_option maxHeartbeats 480000 in
private theorem kernel_reciprocalBound {M : ℝ} (hM : 0 < M) (m y : ℝ)
    {ζ : ℂ} (hζ : 0 < ζ.im) {K : Set ℂ} (hK : IsCompact K)
    (hReg : ∀ z ∈ K, (ζ,z) ∈ kerrModeRegular hM m) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ x,
      ‖kerrModeGreen hM m y x (ζ,z)‖/kerrAxisWeight M ζ.im x ≤ C*Real.exp (-|x|/2) := by
  let H := fun z => (kerrHorizonAxis hM m (ζ,z) y).1
  let G := fun z => (kerrInfinityAxis hM m (ζ,z) y).1
  let W := fun z => kerrModeWronskian hM m (ζ,z)
  have hg := kerrModeGreen_slice_joint hM m y hReg
  have hH : ContinuousOn H K := (kerrModeAxis_joint hM m).1.fst.comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
    (fun z hz => ⟨(hReg z hz).1,mem_univ _⟩)
  have hG : ContinuousOn G K := (kerrModeAxis_joint hM m).2.fst.comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
    (fun z hz => ⟨(hReg z hz).1,mem_univ _⟩)
  have hW : ContinuousOn W K := (kerrModeWronskian_joint hM m).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun z hz => (hReg z hz).1)
  obtain ⟨BL,hBL⟩ := hK.exists_bound_of_continuousOn (hG.div hW (fun z hz => (hReg z hz).2))
  obtain ⟨BR,hBR⟩ := hK.exists_bound_of_continuousOn (hH.div hW (fun z hz => (hReg z hz).2))
  obtain ⟨D,L,R,hD,hL,hR,hLeft,hRight⟩ := kerrModeAxis_reciprocal_tailBounds hM m hζ hK
  let A := max D |y|
  let a := max (max 0 BL * L) (max 0 BR * R)
  suffices h : ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ x ∈ (univ : Set ℝ),
      ‖kerrModeGreen hM m y x (ζ,z)‖/kerrAxisWeight M ζ.im x ≤ C*Real.exp (-|x|/2) by
    obtain ⟨C,hC,h⟩ := h
    exact ⟨C,hC,fun z hz x => h z hz x (mem_univ _)⟩
  apply reciprocalBound hK hg (continuous_kerrAxisWeight M ζ.im) (kerrAxisWeight_pos hM _)
    isClosed_univ (D := A) (hD.trans (le_max_left D |y|)) (a := a)
  · intro z hz x _ hx
    change x ≤ -A at hx
    dsimp only [A] at hx
    have hxy : x ≤ y := by
      linarith [neg_abs_le y,le_max_right D |y|]
    change ‖(kerrHorizonAxis hM m (ζ,z) (min y x)).1 *
        (kerrInfinityAxis hM m (ζ,z) (max y x)).1 / W z‖ / _ ≤ _
    rw [min_eq_right hxy,max_eq_left hxy,mul_div_assoc,norm_mul]
    calc
      _ = ‖G z/W z‖ * (‖(kerrHorizonAxis hM m (ζ,z) x).1‖/kerrAxisWeight M ζ.im x) := by ring
      _ ≤ (max 0 BL) * (L*Real.exp (x/2)) :=
        mul_le_mul ((hBL z hz).trans (le_max_right _ _))
          (hLeft z hz x (by linarith [le_max_left D |y|]))
          (div_nonneg (norm_nonneg _) (kerrAxisWeight_pos hM _ _).le) (le_max_left _ _)
      _ ≤ a * Real.exp (x/2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · intro z hz x _ hx
    change A ≤ x at hx
    dsimp only [A] at hx
    have hxy : y ≤ x := by
      linarith [le_abs_self y,le_max_right D |y|]
    change ‖(kerrHorizonAxis hM m (ζ,z) (min y x)).1 *
        (kerrInfinityAxis hM m (ζ,z) (max y x)).1 / W z‖ / _ ≤ _
    rw [min_eq_left hxy,max_eq_right hxy,mul_comm,mul_div_assoc,norm_mul]
    calc
      _ = ‖H z/W z‖ * (‖(kerrInfinityAxis hM m (ζ,z) x).1‖/kerrAxisWeight M ζ.im x) := by ring
      _ ≤ (max 0 BR) * (R*Real.exp (-x/2)) :=
        mul_le_mul ((hBR z hz).trans (le_max_right _ _))
          (hRight z hz x (by linarith [le_max_left D |y|]))
          (div_nonneg (norm_nonneg _) (kerrAxisWeight_pos hM _ _).le) (le_max_left _ _)
      _ ≤ a * Real.exp (-x/2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private theorem kerrModeResponse_dominated {M : ℝ} (hM : 0 < M) (m y : ℝ)
    {ζ : ℂ} (hζ : 0 < ζ.im) {K : Set ℂ} (hK : IsCompact K)
    (hReg : ∀ z ∈ K, (ζ,z) ∈ kerrModeRegular hM m)
    {J : ℝ → E} (hJ : Continuous J)
    (hI : Integrable fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2) :
    ∃ ρ : ℝ → ℝ, Integrable ρ ∧
      (∀ z ∈ K, Continuous fun x => kerrModeGreen hM m y x (ζ,z) • J x) ∧
      (∀ z ∈ K, ∀ x, ‖kerrModeGreen hM m y x (ζ,z) • J x‖ ≤ ρ x) ∧
      ∀ x, ContinuousOn (fun z => kerrModeGreen hM m y x (ζ,z) • J x) K := by
  obtain ⟨C,hC,hB⟩ := kernel_reciprocalBound hM m y hζ hK hReg
  let g := fun p : ℂ × ℝ => kerrModeGreen hM m y p.2 (ζ,p.1)
  have hg : ContinuousOn g (K ×ˢ univ) := kerrModeGreen_slice_joint hM m y hReg
  refine ⟨_,(integrable_exp_neg_abs.add hI).const_mul C,?_,?_,?_⟩
  · intro z hz
    let e := fun x : ℝ => (z,x)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hE : MapsTo e (univ : Set ℝ) (K ×ˢ univ) := fun _ _ => ⟨hz,mem_univ _⟩
    have hgx : Continuous (g ∘ e) := continuousOn_univ.mp (hg.comp he.continuousOn hE)
    exact hgx.smul hJ
  · exact fun z hz x => weighted_product_bound (kerrAxisWeight_pos hM _ _) hC (hB z hz x)
  · intro x
    let e := fun z : ℂ => (z,x)
    have he : Continuous e := continuous_id.prodMk continuous_const
    have hE : MapsTo e K (K ×ˢ univ) := fun _ hz => ⟨hz,mem_univ _⟩
    exact (hg.comp he.continuousOn hE).smul continuousOn_const

theorem kerrModeResponse_weighted_integrable {M : ℝ} (hM : 0 < M) (m y : ℝ)
    {ζ z : ℂ} (hζ : 0 < ζ.im) (hReg : (ζ,z) ∈ kerrModeRegular hM m)
    {J : ℝ → E} (hJ : Continuous J)
    (hI : Integrable fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2) :
    Integrable (fun x => kerrModeGreen hM m y x (ζ,z) • J x) := by
  obtain ⟨ρ,hρ,hC,hB,_⟩ := kerrModeResponse_dominated hM m y hζ
    (isCompact_singleton (x := z))
    (fun ν hν => (mem_singleton_iff.mp hν).symm ▸ hReg) hJ hI
  exact hρ.mono' (hC z (mem_singleton _)).aestronglyMeasurable
    (Eventually.of_forall (hB z (mem_singleton _)))

theorem kerrModeResponse_weighted_holomorphicDisk [CompleteSpace E] {M : ℝ}
    (hM : 0 < M) (m y : ℝ) {ζ c : ℂ} {r : ℝ} (hζ : 0 < ζ.im)
    (hReg : ∀ z ∈ closedBall c r, (ζ,z) ∈ kerrModeRegular hM m)
    {J : ℝ → E} (hJ : Continuous J)
    (hI : Integrable fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2) :
    DiffContOnCl ℂ (fun z => kerrModeResponse hM m (ζ,z) J y) (ball c r) := by
  let K := closedBall c r
  let F := fun z x => kerrModeGreen hM m y x (ζ,z) • J x
  obtain ⟨ρ,hρ,hC,hB,hZ⟩ := kerrModeResponse_dominated hM m y hζ (isCompact_closedBall c r) hReg hJ hI
  constructor
  · let f := fun z => K.indicator F z
    have hMble (z : ℂ) : AEStronglyMeasurable (f z) volume := by
      by_cases hz : z ∈ K
      · simpa only [f,indicator_of_mem hz] using (hC z hz).aestronglyMeasurable
      · change AEStronglyMeasurable (K.indicator F z) volume
        rw [indicator_of_notMem hz]
        exact aestronglyMeasurable_zero
    have hDiffer (x : ℝ) : DifferentiableOn ℂ (F · x) (ball c r) :=
      (kerrModeGreen_hol_path hM m y x isOpen_ball (differentiableOn_const ζ)
        differentiableOn_id (fun _ _ => hζ)
        (fun z hz => hReg z (ball_subset_closedBall hz))).smul (differentiableOn_const (J x))
    refine (Endpoint.differentiable_integral (F := f) isOpen_ball hMble hρ
      (Eventually.of_forall fun x => ⟨?_,?_⟩)).congr ?_
    · refine (hDiffer x).congr (fun z hz => ?_)
      exact congrFun (indicator_of_mem (ball_subset_closedBall hz) F) x
    · intro z hz
      change ‖K.indicator F z x‖ ≤ ρ x
      rw [indicator_of_mem (ball_subset_closedBall hz)]
      exact hB z (ball_subset_closedBall hz) x
    · intro z hz
      show (∫ x, F z x) = ∫ x, f z x
      change (∫ x, F z x) = ∫ x, K.indicator F z x
      rw [indicator_of_mem (ball_subset_closedBall hz)]
  · change ContinuousOn (fun z => ∫ x, F z x) (closure (ball c r))
    refine (continuousOn_of_dominated (bound := ρ)
      (fun z hz => (hC z hz).aestronglyMeasurable)
      (fun z hz => Eventually.of_forall (hB z hz)) hρ
      (Eventually.of_forall hZ)).mono ?_
    exact fun _ hx => closure_ball_subset_closedBall hx

private theorem kerrWeighted_endProducts {M : ℝ} (hM : 0 < M) (m : ℝ)
    {p : ℂ × ℂ} (hζ : 0 < p.1.im) (hp : p ∈ kerrModeParameters M m)
    {J : ℝ → E} (hJ : Continuous J)
    (hI : Integrable fun x => ‖(kerrAxisWeight M p.1.im x:ℂ) • J x‖^2) (y : ℝ) :
    IntegrableOn (fun x => (kerrHorizonAxis hM m p x).1 • J x) (Iio y) ∧
    IntegrableOn (fun x => (kerrInfinityAxis hM m p x).1 • J x) (Ioi y) := by
  let ζ := p.1
  let z := p.2
  let H := fun ν x => (kerrHorizonAxis hM m (ζ,ν) x).1
  let G := fun ν x => (kerrInfinityAxis hM m (ζ,ν) x).1
  let w := kerrAxisWeight M ζ.im
  have hK : IsCompact ({z} : Set ℂ) := isCompact_singleton
  have hParam (ν : ℂ) (hν : ν ∈ ({z} : Set ℂ)) : (ζ,ν) ∈ kerrModeParameters M m := by
    rw [mem_singleton_iff.mp hν]
    exact hp
  have hMap : Continuous (fun q : ℂ × ℝ => ((ζ,q.1),q.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  obtain ⟨hHC,hGC⟩ := kerrModeAxis_joint hM m
  have hH : ContinuousOn (fun q : ℂ × ℝ => H q.1 q.2) ({z} ×ˢ univ) :=
    hHC.fst.comp hMap.continuousOn (fun q hq => ⟨hParam _ hq.1,mem_univ _⟩)
  have hG : ContinuousOn (fun q : ℂ × ℝ => G q.1 q.2) ({z} ×ˢ univ) :=
    hGC.fst.comp hMap.continuousOn (fun q hq => ⟨hParam _ hq.1,mem_univ _⟩)
  obtain ⟨hHs,hGs⟩ := kerrModeAxis_solves hM m hp
  have hHc : Continuous (H z) := continuous_iff_continuousAt.mpr fun x => (hHs.first x).continuousAt
  have hGc : Continuous (G z) := continuous_iff_continuousAt.mpr fun x => (hGs.first x).continuousAt
  obtain ⟨D,L,R,hD,_,_,hLeft,hRight⟩ := kerrModeAxis_reciprocal_tailBounds hM m hζ hK
  let A := max D (|y|+1)
  have hDA : D ≤ A := le_max_left _ _
  have hA : 0 ≤ A := hD.trans hDA
  have hAy : |y|+1 ≤ A := le_max_right _ _
  have hW := continuous_kerrAxisWeight M ζ.im
  have hwx := kerrAxisWeight_pos hM ζ.im
  obtain ⟨CL,hCL,hL⟩ := reciprocalBound hK hH hW hwx isClosed_Iic (D := A) hA
    (fun ν hν x _ hx => hLeft ν hν x (by linarith))
    (fun ν hν x (hx : x ≤ y) hAx => by linarith [le_abs_self y])
  obtain ⟨CR,hCR,hR⟩ := reciprocalBound hK hG hW hwx isClosed_Ici (D := A) hA
    (fun ν hν x (hx : y ≤ x) hxA => by linarith [neg_abs_le y])
    (fun ν hν x _ hx => hRight ν hν x (hDA.trans hx))
  have hρ (C : ℝ) : Integrable (fun x => C*(Real.exp (-|x|)+‖(w x:ℂ) • J x‖^2)) :=
    (integrable_exp_neg_abs.add hI).const_mul C
  constructor
  · apply (hρ CL).integrableOn.mono' (hHc.smul hJ).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iio] with x hx
    exact weighted_product_bound (hwx _) hCL (hL z (mem_singleton z) x (show x ∈ Iic y from (show x < y from hx).le))
  · apply (hρ CR).integrableOn.mono' (hGc.smul hJ).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact weighted_product_bound (hwx _) hCR (hR z (mem_singleton z) x (show x ∈ Ici y from (show y < x from hx).le))

theorem kerrModeResponse_matches_weighted
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {M : ℝ} (hM : 0 < M) (m : ℝ) {p : ℂ × ℂ} (hζ : 0 < p.1.im)
    (hp : p ∈ kerrModeRegular hM m) {J u v : ℝ → E} (hJ : Continuous J)
    (hJw : Integrable fun x => ‖(kerrAxisWeight M p.1.im x:ℂ) • J x‖^2)
    (hUw : Integrable fun x => ‖(kerrAxisWeight M p.1.im x:ℂ) • u x‖^2)
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v (J x-kerrModeAxisQ M m p x • u x) x) (y : ℝ) :
    kerrModeResponse hM m p J y = u y := by
  obtain ⟨hH,hG⟩ := kerrModeAxis_solves hM m hp.1
  obtain ⟨⟨hH₁,hH₂⟩,hG₁,hG₂⟩ := kerrModeAxis_weightedEnds hM m hp.1 hζ
  have hS := kerrWeighted_endProducts hM m hζ hp.1 hJ hJw
  exact radialInverseVector_eq_weighted hH hG hp.2 (kerrModeAxis_wronskian hM m hp.1)
    (continuous_kerrAxisWeight M p.1.im) (kerrAxisWeight_pos hM _) hUw hu hv hJ
    (fun x => (hS x).1) (fun x => (hS x).2) hH₁ hH₂ hG₁ hG₂ y

end
end ExtremalKerr.Radial.Entire
