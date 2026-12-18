import ExtremalKerr.AngularSimpleNeighborhood
import ExtremalKerr.KerrClusterResponse
import ExtremalKerr.KerrCriticalResponse

/-! The actual cumulative Green response on the simple angular branches
near a real frequency, including either radial threshold. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set Metric MeasureTheory Radial Radial.Entire
open scoped BigOperators

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

variable {M : ℝ} {m : ℤ} {hM : 0 < M} {ζ : ℂ}

private theorem KerrGreenCircle.response_at_eigenvalue (C : KerrGreenCircle hM m ζ)
    (hζ : 0 < ζ.im) {ν : ℂ} (hν : ν ∈ ball C.center C.radius)
    (hEig : ∀ u ∈ LinearMap.range C.projection.toLinearMap, ∃ hd : SphericalDomain m u,
        sphericalOperator m u hd + kerrModePotential M m ζ u = ν • u)
    {J : ℝ → AngularCoefficients} (hJ : Continuous J)
    (hI : Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2))
    {Y : ℝ} (hY : ∀ x, Y < x → J x = 0) (y : ℝ) :
    C.response J y = kerrModeResponse hM (m:ℝ) (ζ,ν) (fun x => C.projection (J x)) y := by
  obtain ⟨hInt,hHol⟩ := kerrModeResponse_radial_diffContOnCl hM (m:ℝ) y hζ C.regular hJ hI hY
  have h := angularContour_rankOne_vector_response C.positive C.separated C.unit hν hHol hEig
  change C.response J y = C.projection (kerrModeResponse hM (m:ℝ) (ζ,ν) J y) at h
  rw [h]
  unfold kerrModeResponse
  rw [← C.projection.integral_comp_comm (hInt ν (ball_subset_closedBall hν))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => C.projection.map_smul _ _)

private theorem KerrGreenCircle.exists_in_simple_angular_circle (hζ : 0 < ζ.im)
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) z))
    (hRank : Module.finrank ℂ (LinearMap.range
      (normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r).toLinearMap) = 1) :
    let P := normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) c r
    ∃ C : KerrGreenCircle hM m ζ, C.projection = P ∧
      closedBall C.center C.radius ⊆ ball c r ∧
      (∃ f df, Radial.Eigenfunction M (m:ℝ) ζ (radialSeparation M (m:ℝ) ζ C.center) f df) ∧
      ∀ u ∈ LinearMap.range C.projection.toLinearMap, ∃ hd : SphericalDomain m u,
        sphericalOperator m u hd + kerrModePotential M m ζ u = C.center • u := by
  classical
  intro P
  let V := kerrModePotential M m ζ
  let S := LinearMap.range P.toLinearMap
  let : FiniteDimensional ℂ S := FiniteDimensional.of_finrank_eq_succ hRank
  let : Nontrivial S := Module.nontrivial_of_finrank_eq_succ hRank
  have hP : P*P = P := angularContour_projection hr hSep hUnit
  obtain ⟨ν,hν,hEig⟩ := angularContour_rankOne_eigenvalue hr hSep hUnit hRank
  obtain ⟨w,hw⟩ := exists_ne (0:S)
  have hw' : (w:AngularCoefficients) ≠ 0 := fun h => hw (Subtype.ext h)
  let u : AngularCoefficients := (‖(w:AngularCoefficients)‖:ℂ)⁻¹ • (w:AngularCoefficients)
  have hu : u ∈ S := S.smul_mem _ w.property
  have huN : ‖u‖ = 1 := by
    change ‖((‖(w:AngularCoefficients)‖:ℂ)⁻¹ • (w:AngularCoefficients))‖ = 1
    rw [norm_smul,norm_inv,Complex.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw')]
  have hFun := angularContour_kerrEigenfunction M m ζ ν hr.le hSep hUnit hP u huN hu (hEig u hu).1
  have hp : (ζ,ν) ∈ kerrModeParameters M (m:ℝ) := kerrModeParameters_of_pos_im hM hζ
  have hReg := kerrModeRegular_of_eigenfunction hM (m:ℝ) hp hFun
  obtain ⟨b,hb,hB⟩ := kerrModeRegular_product hM (m:ℝ) hReg
  let ε := min b (r-dist ν c)
  have hε : 0 < ε := lt_min hb (sub_pos.mpr (mem_ball.mp hν))
  obtain ⟨s,hs,hsε,hS,hU⟩ := angularContour_interior_small_circle hν hε hSep hUnit hP
    (show FiniteDimensional ℂ S from inferInstance)
  have hsB := hsε.trans_le (min_le_left _ _)
  have hsR := hsε.trans_le (min_le_right _ _)
  have hNested : closedBall ν s ⊆ ball c r := closedBall_subset_ball' (by linarith)
  let C : KerrGreenCircle hM m ζ :=
    { center := ν
      radius := s
      positive := hs
      separated := hS
      unit := hU
      regular := fun z hz => hB ζ (mem_closedBall_self hb.le) z (closedBall_subset_closedBall hsB.le hz) hζ.le }
  have hCov (lam : ℂ) (x : AngularCoefficients) (hx : SphericalDomain m x)
      (hxS : x ∈ S) (hx₀ : x ≠ 0) (he : sphericalOperator m x hx+V x = lam • x) :
      ∃ i ∈ Finset.univ (α := Unit), lam ∈ ball ν s := by
    obtain ⟨hx',h⟩ := (hEig x hxS).2
    have heq : lam • x = ν • x := he.symm.trans h
    have hn : lam = ν := by
      apply sub_eq_zero.mp
      apply (smul_eq_zero.mp (show (lam-ν) • x = 0 by rw [sub_smul,heq,sub_self])).resolve_right hx₀
    exact ⟨(),Finset.mem_univ _,hn.symm ▸ mem_ball_self hs⟩
  have hQ := angularContour_sum_of_eigenvalue_cover hr hSep hUnit
    (show FiniteDimensional ℂ S from inferInstance) (Finset.univ (α := Unit))
    (fun _ => ν) (fun _ => s) (fun _ _ => hs) (fun _ _ => hNested)
    (fun _ _ => hS) (fun _ _ => hU) (fun i _ j _ h => (h (Subsingleton.elim i j)).elim) hCov
  have hC : C.projection = P := by
    change normalizedCircle (angularResolvent m V) ν s = P
    simpa only [Finset.univ_unique,Finset.sum_singleton] using hQ
  refine ⟨C,hC,hNested,⟨_,_,hFun⟩,?_⟩
  intro x hx
  rw [hC] at hx
  exact (hEig x hx).2

/-- On the regular positive-height portion of a simple angular
neighborhood the cumulative response is the sum of separated radial
responses on the rank-one projections. The source may reach the horizon. -/
theorem KerrSimpleAngularNeighborhood.cumulative_response_modes
    {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ) {ω₀ : ℝ}
    (N : KerrSimpleAngularNeighborhood M m ω₀ 0 (midpointRadius m n))
    {ζ : ℂ} (hζN : ζ ∈ closedBall (ω₀:ℂ) N.width) (hζ : 0 < ζ.im)
    (hSmall : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n) :
    let P := fun i => normalizedCircle (angularResolvent m (kerrModePotential M m ζ))
      (N.center i) (N.radius i)
    ∃ ν : Fin N.count → ℂ,
      (∀ i, ν i ∈ ball (N.center i) (N.radius i)) ∧
      (∀ i, ∃ f df, Radial.Eigenfunction M (m:ℝ) ζ (radialSeparation M (m:ℝ) ζ (ν i)) f df) ∧
      ∀ {J : ℝ → AngularCoefficients}, Continuous J →
        Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2) →
        ∀ {Y : ℝ}, (∀ x, Y < x → J x = 0) → ∀ y,
          kerrCumulativeResponse hM m n ζ J y =
            ∑ i, kerrModeResponse hM (m:ℝ) (ζ,ν i) (fun x => P i (J x)) y := by
  classical
  intro P
  have hs (i : Fin N.count) := KerrGreenCircle.exists_in_simple_angular_circle (hM := hM)
    hζ (N.radius_pos i) (N.separated i) (N.unit ζ hζN i) (N.rankOne ζ hζN i)
  choose C hC hNested hFun hEig using hs
  refine ⟨fun i => (C i).center,fun i => hNested i (mem_closedBall_self (C i).positive.le),hFun,?_⟩
  intro J hJ hI Y hY y
  let K := Classical.choice (kerrCumulativeContourNeighborhood_exists hM m hζ n hSmall)
  have hK : ζ ∈ closedBall ζ K.width := mem_closedBall_self K.width_pos.le
  let D : {ν // ν ∈ K.centers} → KerrGreenCircle hM m ζ := fun j =>
    { center := j.val
      radius := K.radius j.val
      positive := K.radius_pos j.val j.property
      separated := K.separated j.val j.property
      unit := K.unit ζ hK j.val j.property
      regular := K.regular ζ hK j.val j.property }
  have hDsum : (∑ i ∈ K.centers.attach, (D i).projection) =
      normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) 0 (midpointRadius m n) := by
    change (∑ j ∈ K.centers.attach, normalizedCircle (angularResolvent m (kerrModePotential M m ζ))
      j.val (K.radius j.val)) = _
    rw [Finset.sum_attach K.centers (fun j : ℂ => normalizedCircle
      (angularResolvent m (kerrModePotential M m ζ)) j (K.radius j))]
    exact K.projection_sum ζ hK
  have hCsum : (∑ i, (C i).projection) =
      normalizedCircle (angularResolvent m (kerrModePotential M m ζ)) 0 (midpointRadius m n) := by
    simp only [hC]
    exact N.projection_sum ζ hζN
  have hDisj (i j : Fin N.count) (hne : i ≠ j) :
      Disjoint (closedBall (C i).center (C i).radius) (closedBall (C j).center (C j).radius) :=
    Disjoint.mono (hNested i |>.trans ball_subset_closedBall) (hNested j |>.trans ball_subset_closedBall)
      (N.disjoint hne)
  have hSame := kerrContourFamilies_agree K.centers.attach Finset.univ D C
    (fun i _ j _ h => K.disjoint i.val i.property j.val j.property (fun he => h (Subtype.ext he)))
    (fun i _ j _ h => hDisj i j h) (hDsum.trans hCsum.symm) hζ hJ hI hY y
  have hL : kerrCumulativeResponse hM m n ζ J y = ∑ i ∈ K.centers.attach, (D i).response J y := by
    rw [kerrCumulativeResponse,dite_eq_left ⟨hζ,hSmall⟩]
    change K.response ζ J y = _
    unfold KerrClusterNeighborhood.response
    change (∑ ν ∈ K.centers, kerrContourSource hM m ν (K.radius ν) ζ J y) =
      ∑ i ∈ K.centers.attach, kerrContourSource hM m i.val (K.radius i.val) ζ J y
    rw [Finset.sum_attach K.centers (fun j : ℂ => kerrContourSource hM m j (K.radius j) ζ J y)]
  calc
    _ = ∑ i ∈ K.centers.attach, (D i).response J y := hL
    _ = ∑ i, (C i).response J y := hSame
    _ = _ := Finset.sum_congr rfl fun i _ => by
      rw [(C i).response_at_eigenvalue hζ (mem_ball_self (C i).positive) (hEig i) hJ hI hY y,hC i]

set_option maxHeartbeats 950000 in
/-- On a fixed finite simple angular neighborhood the actual complex
cumulative response has at most polynomial growth at the two critical
frequencies. The estimate is uniform in the observation shell and
applies to radially integrable sources that reach the horizon. -/
theorem KerrSimpleAngularNeighborhood.cumulative_realShell_polynomial
    {M : ℝ} (hM : 0 < M) (m : ℤ) (n : ℕ) {ω₀ B : ℝ} (hB : 0 ≤ B)
    (N : KerrSimpleAngularNeighborhood M m ω₀ 0 (midpointRadius m n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ q : ℕ, ∀ {ζ : ℂ} (_ : ζ ∈ closedBall (ω₀:ℂ) N.width),
      0 < ζ.im → 8*‖kerrModePotential M m ζ‖ < midpointMargin m n →
      ∀ {J : ℝ → AngularCoefficients}, Continuous J → Integrable J →
        Integrable (fun x => ‖(kerrAxisWeight M ζ.im x:ℂ) • J x‖^2) →
        ∀ {Y : ℝ}, (∀ x, Y < x → J x = 0) → ∀ {y : ℝ}, |y| ≤ B →
          ‖kerrCumulativeResponse hM m n ζ J y‖ ≤
            (C / ((‖ζ‖*‖kappa M (m:ℝ) ζ‖)^q*Real.sqrt (‖ζ‖*‖kappa M (m:ℝ) ζ‖))) *
              ∫ x, ‖J x‖ := by
  classical
  let U := closedBall (ω₀:ℂ) N.width
  let P := fun ζ i => normalizedCircle (angularResolvent m (kerrModePotential M m ζ))
    (N.center i) (N.radius i)
  let F := |ω₀| + N.width
  let r := midpointRadius m n
  let L := r+M^2*F^2+2*M*|(m:ℝ)| * F
  let K := 1 + |(m:ℝ)| + F + L
  have hF : 0 ≤ F := add_nonneg (abs_nonneg _) N.width_pos.le
  have hL : 0 ≤ L := add_nonneg (add_nonneg (midpointRadius_pos m n).le (by positivity)) (by positivity)
  have hK : 1 ≤ K := by dsimp only [K]; linarith [abs_nonneg (m:ℝ)]
  have hK_m : |(m:ℝ)| ≤ K := by dsimp only [K]; linarith
  have hFζ (ζ : ℂ) (hζ : ζ ∈ U) : ‖ζ‖ ≤ F := by
    calc
      ‖ζ‖ = ‖(ω₀:ℂ)+(ζ-(ω₀:ℂ))‖ := congrArg norm (by ring)
      _ ≤ _ := norm_add_le _ _
      _ ≤ F := by
        rw [Complex.norm_real,Real.norm_eq_abs,← dist_eq_norm]
        change |ω₀| + dist ζ (ω₀:ℂ) ≤ |ω₀| + N.width
        linarith [mem_closedBall.mp hζ]
  have hProj (i : Fin N.count) : ∃ a : ℝ, ∀ ζ ∈ U, ‖P ζ i‖ ≤ a := by
    have hC : ContinuousOn (fun ζ => P ζ i) U := fun ζ hζ =>
      (angularContour_parameter_continuousAt (kerrAngularPerturbation_hol M _)
        (N.radius_pos i).le (N.separated i) (N.unit ζ hζ i)).continuousWithinAt
    exact (isCompact_closedBall (ω₀:ℂ) N.width).exists_bound_of_continuousOn hC
  choose a ha using hProj
  let b := fun i => max 0 (a i)
  obtain ⟨D,hD,q,hRadial⟩ := kerrModeResponse_realShell_polynomial hM hK hB
  refine ⟨D*(∑ i, b i),mul_nonneg hD (Finset.sum_nonneg (fun i _ => le_max_left _ _)),q,?_⟩
  intro ζ hζN hζ hSmall J hJ hJ₁ hI Y hY y hy
  obtain ⟨ν,hν,hFun,hEq⟩ := N.cumulative_response_modes hM m n hζN hζ hSmall
  let E := (‖ζ‖*‖kappa M (m:ℝ) ζ‖)^q*Real.sqrt (‖ζ‖*‖kappa M (m:ℝ) ζ‖)
  let J₁ := ∫ x, ‖J x‖
  have hOuter (i : Fin N.count) : ‖ν i‖ ≤ r := by
    have h := N.nested i (ball_subset_closedBall (hν i))
    exact (by simpa only [mem_ball,dist_zero_right] using h : ‖ν i‖ < r).le
  have hSepBound (i : Fin N.count) : ‖radialSeparation M (m:ℝ) ζ (ν i)‖ ≤ L := by
    unfold radialSeparation
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM,norm_ofNat]
    exact add_le_add (add_le_add (hOuter i) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hFζ ζ hζN) 2) (sq_nonneg M)))
      (mul_le_mul_of_nonneg_left (hFζ ζ hζN) (by positivity))
  have hEstimate (i : Fin N.count) :
      ‖kerrModeResponse hM (m:ℝ) (ζ,ν i) (fun x => P ζ i (J x)) y‖ ≤ (D/E)*(b i*J₁) := by
    obtain ⟨f,df,hEig⟩ := hFun i
    have hJp := (P ζ i).integrable_comp hJ₁
    have hWeight : ‖angularValue M (m:ℝ) (energy (m:ℝ) f df) (sineMoment f) ζ‖ ≤ K := by
      rw [← hEig.eigenvalue]
      exact (hSepBound i).trans (by dsimp only [K]; linarith [abs_nonneg (m:ℝ)])
    have hJpB : (∫ x, ‖P ζ i (J x)‖) ≤ b i*J₁ := by
      rw [← integral_const_mul]
      exact integral_mono hJp.norm (hJ₁.norm.const_mul _) fun x =>
        (P ζ i).le_of_opNorm_le ((ha i ζ hζN).trans (le_max_right _ _)) (J x)
    exact (hRadial hEig.energy_nonneg hEig.moment_bounds.1 hEig.moment_bounds.2 hζ hK_m
      ((hFζ ζ hζN).trans (by dsimp only [K]; linarith [abs_nonneg (m:ℝ)]))
      hEig.eigenvalue hWeight hJp hy).trans (mul_le_mul_of_nonneg_left hJpB (by positivity))
  rw [hEq hJ hI hY y]
  calc
    _ ≤ ∑ i, ‖kerrModeResponse hM (m:ℝ) (ζ,ν i) (fun x => P ζ i (J x)) y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, (D/E)*(b i*J₁) := Finset.sum_le_sum (fun i _ => hEstimate i)
    _ = (D/E)*((∑ i, b i)*J₁) := by rw [Finset.sum_mul,Finset.mul_sum]
    _ = _ := by dsimp only [E,J₁]; ring

end
end ExtremalKerr.AngularSpectral
