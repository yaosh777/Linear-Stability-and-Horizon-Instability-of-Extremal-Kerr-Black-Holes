import ExtremalKerr.KerrProjectedSource
import ExtremalKerr.RadialContourDerivative

/-! The contour response solves the coupled radial and angular equation with projected forcing. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Metric Set MeasureTheory Polynomial
open Radial.Entire
open scoped Real ENNReal

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

private theorem normalizedCircle_add_coefficients {f g : ℂ → AngularCoefficients} {c : ℂ} {r : ℝ}
    (hf : CircleIntegrable f c r) (hg : CircleIntegrable g c r) :
    normalizedCircle (fun z => f z+g z) c r = normalizedCircle f c r + normalizedCircle g c r := by
  unfold normalizedCircle
  rw [circleIntegral.integral_add hf hg,smul_add]

private theorem normalizedCircle_smul_coefficients (a : ℂ) (f : ℂ → AngularCoefficients) (c : ℂ) (r : ℝ) :
    normalizedCircle (fun z => a • f z) c r = a • normalizedCircle f c r := by
  unfold normalizedCircle
  rw [circleIntegral.integral_smul,smul_comm]

/-- The closed spherical operator acts coordinatewise under contour integration. -/
theorem sphericalOperator_normalizedCircle {m : ℤ} {f g : ℂ → AngularCoefficients} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hf : CircleIntegrable f c r) (hg : CircleIntegrable g c r)
    (h : ∀ z ∈ sphere c r, ∀ j, g z j = (sphericalValue m j:ℂ)*f z j) :
    ∃ hDom : SphericalDomain m (normalizedCircle f c r),
      sphericalOperator m (normalizedCircle f c r) hDom = normalizedCircle g c r := by
  have hCoord (j : ℕ) : normalizedCircle g c r j = (sphericalValue m j:ℂ)*normalizedCircle f c r j := by
    let L := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
    have he : EqOn (fun z => L (g z)) (fun z => (sphericalValue m j:ℂ) • L (f z)) (sphere c r) := by
      exact fun z hz => h z hz j
    change L (normalizedCircle g c r) = (sphericalValue m j:ℂ) • L (normalizedCircle f c r)
    rw [normalizedCircle_map L hg,normalizedCircle_congr hr he,normalizedCircle_map L hf]
    unfold normalizedCircle
    rw [circleIntegral.integral_smul,smul_comm]
  have hDom : SphericalDomain m (normalizedCircle f c r) := by
    unfold SphericalDomain
    rw [show (fun j => (sphericalValue m j:ℂ)*normalizedCircle f c r j) =
      (normalizedCircle g c r : AngularCoefficients) from funext fun j => (hCoord j).symm]
    exact lp.memℓp _
  exact ⟨hDom,lp.ext (funext fun j => (hCoord j).symm)⟩

/-- Holomorphy of the unprojected vector response cancels the identity term of the resolvent. -/
theorem angularContour_holomorphicSource_action {m : ℤ} {V : CoefficientEnd}
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m V z))
    {B : ℂ → AngularCoefficients} (hB : DiffContOnCl ℂ B (ball c r)) :
    let F := fun z => angularResolvent m V z (B z)
    ∃ hDom : SphericalDomain m (normalizedCircle F c r),
      sphericalOperator m (normalizedCircle F c r) hDom + V (normalizedCircle F c r) =
        normalizedCircle (fun z => z • F z) c r := by
  let F := fun z => angularResolvent m V z (B z)
  let g := fun z => z • F z
  let j := fun z => V (F z)
  let H := fun z => g z-j z-B z
  have hBc : ContinuousOn B (sphere c r) :=
    hB.continuousOn.mono (by rw [closure_ball _ hr.ne']; exact sphere_subset_closedBall)
  have hR : ContinuousOn (angularResolvent m V) (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const _) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  have hf : ContinuousOn F (sphere c r) := hR.clm_apply hBc
  have hg : CircleIntegrable g c r := (continuousOn_id.smul hf).circleIntegrable hr.le
  have hj : CircleIntegrable j c r := (V.continuous.comp_continuousOn hf).circleIntegrable hr.le
  have hgj : CircleIntegrable (fun z => g z-j z) c r := hg.sub hj
  have hi : CircleIntegrable H c r := hgj.sub (hBc.circleIntegrable hr.le)
  have hDiag (z : ℂ) (hz : z ∈ sphere c r) (n : ℕ) : H z n = (sphericalValue m n:ℂ)*F z n := by
    have hh := congrArg (fun (v : AngularCoefficients) => v n)
      (angularResolvent_right (hSep z hz) (hUnit z hz) (B z))
    change angularPencil m V z (F z) _ n = B z n at hh
    change (z • F z-V (F z)-B z : AngularCoefficients) n = _
    simp only [angularPencil,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      sphericalOperator_apply] at hh ⊢
    linear_combination hh
  obtain ⟨hDom,h⟩ := sphericalOperator_normalizedCircle hr.le (hf.circleIntegrable hr.le) hi hDiag
  have hb0 : normalizedCircle B c r = 0 := by
    unfold normalizedCircle
    rw [hB.circleIntegral_eq_zero hr.le,smul_zero]
  refine ⟨hDom,?_⟩
  rw [h,← normalizedCircle_sub hgj (hBc.circleIntegrable hr.le),hb0,sub_zero,
    ← normalizedCircle_sub hg hj,normalizedCircle_map V (hf.circleIntegrable hr.le)]
  change normalizedCircle g c r - normalizedCircle j c r + normalizedCircle j c r = normalizedCircle g c r
  exact sub_add_cancel _ _

set_option maxHeartbeats 600000 in
theorem kerrModeResponse_holomorphicDisk {M : ℝ} (hM : 0 < M) (m : ℤ) {c ζ : ℂ} {r : ℝ}
    (hζ : 0 < ζ.im)
    (hReg : ∀ ν ∈ closedBall c r, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) (y : ℝ) :
    DiffContOnCl ℂ (fun ν => kerrModeResponse hM (m:ℝ) (ζ,ν) J y) (ball c r) := by
  refine ⟨?_,?_⟩
  · exact kerrModeResponse_hol_path hM (m:ℝ) y (isCompact_closedBall c r) isOpen_ball
      ball_subset_closedBall continuousOn_const continuousOn_id (differentiableOn_const ζ)
      differentiableOn_id (fun _ _ => hζ) hReg
      (hJ.comp continuous_snd).continuousOn (fun x => differentiableOn_const (J x))
      (fun _ _ => hSupport)
  · let K := {ζ} ×ˢ closedBall c r
    have hKR : K ⊆ kerrModeRegular hM (m:ℝ) := by
      rintro ⟨p,z⟩ ⟨hp,hz⟩
      have hp' : p = ζ := mem_singleton_iff.mp (show p ∈ {ζ} from hp)
      rw [hp']
      exact hReg z hz
    have hjoint : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => J p.2) (K ×ˢ univ) :=
      (hJ.comp continuous_snd).continuousOn
    have hh : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => kerrModeResponse hM (m:ℝ) p.1 J p.2)
        (K ×ˢ {y}) := kerrModeResponse_joint (E := AngularCoefficients) hM (m:ℝ)
      (K := K) (L := {y}) (isCompact_singleton.prod (isCompact_closedBall _ _))
      isCompact_singleton hKR (J := fun _ => J) hjoint (a := a) (b := b) (fun _ _ => hSupport)
    let atY := fun z : ℂ => ((ζ,z),y)
    have hAtY : Continuous atY := (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hAtYMaps : MapsTo atY (closure (ball c r)) (K ×ˢ {y}) :=
      fun _ hz => ⟨⟨mem_singleton _,closure_ball_subset_closedBall hz⟩,mem_singleton y⟩
    change ContinuousOn ((fun p : (ℂ × ℂ) × ℝ => kerrModeResponse hM (m:ℝ) p.1 J p.2) ∘ atY)
      (closure (ball c r))
    exact hh.comp hAtY.continuousOn hAtYMaps

set_option maxHeartbeats 600000 in
/-- For fixed positive imaginary frequency the local contour solves the coupled radial equation. -/
theorem kerrContourSource_equation {M : ℝ} (hM : 0 < M) (m : ℤ) {c ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hζ : 0 < ζ.im)
    (hReg : ∀ ν ∈ closedBall c r, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) (y : ℝ) :
    let V := kerrModePotential M m ζ
    let P := normalizedCircle (angularResolvent m V) c r
    let u := kerrContourSource hM m c r ζ J
    let v := kerrContourSourceDeriv hM m c r ζ J
    HasDerivAt u (v y) y ∧ ∃ hy : SphericalDomain m (u y),
      HasDerivAt v (P (J y) - kerrModeAxisQ M (m:ℝ) (ζ,0) y • u y +
        (sphericalOperator m (u y) hy + V (u y))) y := by
  let V := kerrModePotential M m ζ
  let R := angularResolvent m V
  let P := normalizedCircle R c r
  let B := fun (s : ℝ) (z : ℂ) => kerrModeResponse hM (m:ℝ) (ζ,z) J s
  let C := fun (s : ℝ) (z : ℂ) => kerrModeResponseDeriv hM (m:ℝ) (ζ,z) J s
  let F := fun (s : ℝ) (z : ℂ) => R z (B s z)
  let G := fun (s : ℝ) (z : ℂ) => R z (C s z)
  let q := fun (s : ℝ) (z : ℂ) => kerrModeAxisQ M (m:ℝ) (ζ,z) s
  let D := fun (s : ℝ) (z : ℂ) => R z (J s) - q s z • F s z
  let K := {ζ} ×ˢ closedBall c r
  let I := Icc (y-1) (y+1)
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hKR : K ⊆ kerrModeRegular hM (m:ℝ) := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    have he : p = ζ := mem_singleton_iff.mp (show p ∈ {ζ} from hp)
    rw [he]
    exact hReg z hz
  have hc : HasCompactSupport J := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx => by by_contra hn; exact hx (hSupport x hn))
  have hjoint : ContinuousOn (fun z : (ℂ × ℂ) × ℝ => J z.2) (K ×ˢ univ) :=
    (hJ.comp continuous_snd).continuousOn
  have hI : IsCompact I := isCompact_Icc
  have hSupport' : ∀ p ∈ K, ∀ x ∉ Icc a b, (fun _ : ℂ × ℂ => J) p x = 0 := fun _ _ => hSupport
  have hB : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => kerrModeResponse hM (m:ℝ) p.1 J p.2)
      (K ×ˢ I) :=
    kerrModeResponse_joint (E := AngularCoefficients) hM (m:ℝ) (K := K) (L := I)
      hK hI hKR (J := fun _ => J) hjoint (a := a) (b := b) hSupport'
  have hC : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => kerrModeResponseDeriv hM (m:ℝ) p.1 J p.2)
      (K ×ˢ I) :=
    kerrModeResponseDeriv_joint (E := AngularCoefficients) hM (m:ℝ) (K := K) (L := I)
      hK hI hKR (J := fun _ => J) hjoint (a := a) (b := b) hSupport'
  have hSwap : Continuous (fun p : ℝ × ℂ => ((ζ,p.2),p.1)) :=
    (continuous_const.prodMk continuous_snd).prodMk continuous_fst
  have hMove : MapsTo (fun p : ℝ × ℂ => ((ζ,p.2),p.1)) (I ×ˢ sphere c r) (K ×ˢ I) :=
    fun p hp => ⟨⟨mem_singleton _,sphere_subset_closedBall hp.2⟩,hp.1⟩
  have hR : ContinuousOn R (sphere c r) := fun z hz =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => V) differentiableAt_id
      (differentiableAt_const _) (hSep z hz) (hUnit z hz)).continuousAt.continuousWithinAt
  let swap := fun p : ℝ × ℂ => ((ζ,p.2),p.1)
  have hB' : ContinuousOn (fun p : ℝ × ℂ => B p.1 p.2) (I ×ˢ sphere c r) := by
    change ContinuousOn ((fun p : (ℂ × ℂ) × ℝ => kerrModeResponse hM (m:ℝ) p.1 J p.2) ∘ swap)
      (I ×ˢ sphere c r)
    exact hB.comp hSwap.continuousOn hMove
  have hC' : ContinuousOn (fun p : ℝ × ℂ => C p.1 p.2) (I ×ˢ sphere c r) := by
    change ContinuousOn ((fun p : (ℂ × ℂ) × ℝ => kerrModeResponseDeriv hM (m:ℝ) p.1 J p.2) ∘ swap)
      (I ×ˢ sphere c r)
    exact hC.comp hSwap.continuousOn hMove
  have hR' : ContinuousOn (fun p : ℝ × ℂ => R p.2) (I ×ˢ sphere c r) :=
    hR.comp continuous_snd.continuousOn (fun p hp => hp.2)
  have hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (I ×ˢ sphere c r) :=
    hR'.clm_apply hB'
  have hG : ContinuousOn (fun p : ℝ × ℂ => G p.1 p.2) (I ×ˢ sphere c r) :=
    hR'.clm_apply hC'
  have hq : Continuous (fun p : ℝ × ℂ => q p.1 p.2) := by
    unfold q kerrModeAxisQ kerrSeparatedQ separatedQ endpointPosition radialSeparation
    simp_rw [div_eq_mul_inv,← exp_neg]
    fun_prop
  have hD : ContinuousOn (fun p : ℝ × ℂ => D p.1 p.2) (I ×ˢ sphere c r) :=
    (hR'.clm_apply (hJ.comp continuous_fst).continuousOn).sub (hq.continuousOn.smul hF)
  have hpt (s : ℝ) (z : ℂ) (hz : z ∈ sphere c r) :
      HasDerivAt (F · z) (G s z) s ∧ HasDerivAt (G · z) (D s z) s := by
    obtain ⟨_,hb,hc'⟩ := kerrModeResponse_equation hM (m:ℝ) (hReg z (sphere_subset_closedBall hz)) hJ hc s
    let T := (R z).restrictScalars ℝ
    constructor
    · exact T.hasFDerivAt.comp_hasDerivAt s hb
    · have h := T.hasFDerivAt.comp_hasDerivAt s hc'
      change HasDerivAt (G · z) (R z (J s - q s z • B s z)) s at h
      simpa only [D,F,map_sub,map_smul] using h
  have hFirst := normalizedCircle_radial_deriv (F := F) (D := G) (y := y) hr.le hF hG (fun s _ z hz => (hpt s z hz).1)
  have hSecond := normalizedCircle_radial_deriv (F := G) (D := D) (y := y) hr.le hG hD (fun s _ z hz => (hpt s z hz).2)
  have hHol : DiffContOnCl ℂ (B y) (ball c r) :=
    kerrModeResponse_holomorphicDisk hM m hζ hReg hJ hSupport y

  obtain ⟨hy,hA⟩ := angularContour_holomorphicSource_action (m := m) (V := V) (B := B y) hr hSep hUnit hHol
  change SphericalDomain m (normalizedCircle (F y) c r) at hy
  change sphericalOperator m (normalizedCircle (F y) c r) hy+V (normalizedCircle (F y) c r) =
    normalizedCircle (fun z => z • F y z) c r at hA
  refine ⟨hFirst,hy,hSecond.congr_deriv ?_⟩
  change normalizedCircle (D y) c r =
    P (J y)-q y 0 • normalizedCircle (F y) c r +
      (sphericalOperator m (normalizedCircle (F y) c r) hy+V (normalizedCircle (F y) c r))
  have hj : CircleIntegrable (fun z => R z (J y)) c r :=
    (hR.clm_apply continuousOn_const).circleIntegrable hr.le
  let atY := fun z : ℂ => (y,z)
  have hAtY : Continuous atY := continuous_const.prodMk continuous_id
  have hAtYMaps : MapsTo atY (sphere c r) (I ×ˢ sphere c r) :=
    fun z hz => ⟨⟨by linarith,by linarith⟩,hz⟩
  have hf : ContinuousOn (F y) (sphere c r) := by
    change ContinuousOn ((fun p : ℝ × ℂ => F p.1 p.2) ∘ atY) (sphere c r)
    exact hF.comp hAtY.continuousOn hAtYMaps
  have hz : CircleIntegrable (fun z => z • F y z) c r :=
    (continuousOn_id.smul hf).circleIntegrable hr.le
  have hqF : CircleIntegrable (fun z => q y 0 • F y z) c r :=
    (hf.const_smul (q y 0)).circleIntegrable hr.le
  have hSplit : (D y) = fun z => (R z (J y)-q y 0 • F y z)+z • F y z := by
    funext z
    dsimp [D,q]
    rw [kerrModeAxisQ_sub,sub_smul]
    abel
  have hP : normalizedCircle (fun z => R z (J y)) c r = P (J y) :=
    (normalizedCircle_map (ContinuousLinearMap.apply ℂ AngularCoefficients (J y))
      (hR.circleIntegrable hr.le)).symm
  have hSub : CircleIntegrable (fun z => R z (J y)-q y 0 • F y z) c r := hj.sub hqF
  calc
    _ = normalizedCircle (fun z => (R z (J y)-q y 0 • F y z)+z • F y z) c r :=
      congrArg (fun g => normalizedCircle g c r) hSplit
    _ = normalizedCircle (fun z => R z (J y)-q y 0 • F y z) c r +
        normalizedCircle (fun z => z • F y z) c r := normalizedCircle_add_coefficients hSub hz
    _ = _ := by
      rw [← normalizedCircle_sub hj hqF,normalizedCircle_smul_coefficients (q y 0) (F y) c r,hP,← hA]

end
end ExtremalKerr.AngularSpectral
