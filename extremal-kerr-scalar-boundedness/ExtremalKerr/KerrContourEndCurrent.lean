import ExtremalKerr.KerrProjectedEquation
import ExtremalKerr.KerrWeightedEnds

/-! Vanishing radial currents of the compactly forced Kerr Green contours. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set Filter MeasureTheory Metric Radial Radial.Entire
open scoped Topology InnerProductSpace

local instance endCurrentNormedSpace : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance endCurrentScalarTower : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

private theorem kerrModeResponse_compact_state_bound {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ : ℂ}
    (hζ : 0 < ζ.im) {K : Set ℂ} (hK : IsCompact K)
    (hReg : ∀ ν ∈ K, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) :
    let B := fun ν y => (kerrModeResponse hM (m:ℝ) (ζ,ν) J y,
      kerrModeResponseDeriv hM (m:ℝ) (ζ,ν) J y)
    ∃ D C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ ν ∈ K, ∀ y ≤ -D, ‖B ν y‖ ≤
        C₁*(Real.exp (-y)*Real.exp (-(Radial.kappa M (m:ℝ) ζ).im*Real.exp (-y)))) ∧
      (∀ ν ∈ K, ∀ y ≥ D, ‖B ν y‖ ≤ C₂*(Real.exp y*Real.exp (-ζ.im*Real.exp y))) := by
  let H := fun ν x => kerrHorizonAxis hM (m:ℝ) (ζ,ν) x
  let G := fun ν x => kerrInfinityAxis hM (m:ℝ) (ζ,ν) x
  let W := fun ν => kerrModeWronskian hM (m:ℝ) (ζ,ν)
  let B := fun ν y => (kerrModeResponse hM (m:ℝ) (ζ,ν) J y,
    kerrModeResponseDeriv hM (m:ℝ) (ζ,ν) J y)
  let I := Icc a b
  let A := fun (F : ℂ → ℝ → State) ν => ∫ x in I, ((F ν x).1 / W ν) • J x
  let μ : Measure ℝ := volume.restrict I
  have hP : MapsTo (fun p : ℂ × ℝ => ((ζ,p.1),p.2)) (K ×ˢ I)
      (kerrModeParameters M (m:ℝ) ×ˢ univ) := fun p hp =>
    ⟨(hReg p.1 hp.1).1,mem_univ _⟩
  have hMap : Continuous (fun p : ℂ × ℝ => ((ζ,p.1),p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hW : ContinuousOn (fun p : ℂ × ℝ => W p.1) (K ×ˢ I) :=
    (kerrModeWronskian_joint hM (m:ℝ)).comp (continuous_const.prodMk continuous_fst).continuousOn
      (fun p hp => (hReg p.1 hp.1).1)
  have hAJ (F : ℂ → ℝ → State) (hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (K ×ˢ I)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ν ∈ K, ‖A F ν‖ ≤ C := by
    have hc := (hF.fst.div hW (fun p hp => (hReg p.1 hp.1).2)).smul
      (hJ.comp continuous_snd).continuousOn
    obtain ⟨C,hC⟩ := (hK.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hc
    refine ⟨max 0 C*μ.real univ,by positivity,fun ν hν => ?_⟩
    apply norm_integral_le_of_norm_le_const
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (hC (ν,x) ⟨hν,hx⟩).trans (le_max_right _ _)
  obtain ⟨C₁,hC₁,hB₁⟩ := hAJ G ((kerrModeAxis_joint hM (m:ℝ)).2.comp hMap.continuousOn hP)
  obtain ⟨C₂,hC₂,hB₂⟩ := hAJ H ((kerrModeAxis_joint hM (m:ℝ)).1.comp hMap.continuousOn hP)
  have hfact (ν : ℂ) (hν : ν ∈ K) (y : ℝ) :
      let h := fun x => (H ν x).1
      let g := fun x => (G ν x).1
      B ν y =
        (radialInverseVector h g J (W ν) y,radialInverseVectorDeriv h
          (fun x => (H ν x).2) g (fun x => (G ν x).2) J (W ν) y) := by
    obtain ⟨hH,hG⟩ := kerrModeAxis_solves hM (m:ℝ) (hReg ν hν).1
    have hComp : HasCompactSupport J := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun x hx => by by_contra hn; exact hx (hSupport x hn))
    have hI (f : ℝ → ℂ) (hf : Continuous f) (s : Set ℝ) : IntegrableOn (fun x => f x • J x) s :=
      ((hf.smul hJ).integrable_of_hasCompactSupport hComp.smul_left).integrableOn
    refine Prod.ext ?_ rfl
    exact (radialInverseVector_integral
      (fun t => hI _ (continuous_iff_continuousAt.2 fun s => (hH.first s).continuousAt) (Iio t))
      (fun t => hI _ (continuous_iff_continuousAt.2 fun s => (hG.first s).continuousAt) (Ioi t)) y).2
  have hzero (f : ℝ → ℂ) {s : Set ℝ} (hs : Disjoint s I) : ∫ x in s, f x • J x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by
      rw [hSupport x (fun hI => Set.disjoint_left.mp hs hx hI),smul_zero])
  have hfull (f : ℝ → ℂ) {s : Set ℝ} (hs : I ⊆ s) :
      ∫ x in s, f x • J x = ∫ x in I, f x • J x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
          (fun x hx => by rw [hSupport x (fun hi => hx (hs hi)),smul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := I) (fun x hx => by rw [hSupport x hx,smul_zero])]
  have hInv (F : ℂ → ℝ → State) (ν : ℂ) :
      (W ν)⁻¹ • (∫ x in I, (F ν x).1 • J x) = A F ν := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Icc (fun x _ => by rw [smul_smul,div_eq_mul_inv,mul_comm])
  have hBLeft (ν : ℂ) (hν : ν ∈ K) (y : ℝ) (hy : y < a) :
      B ν y = ((H ν y).1 • A G ν,(H ν y).2 • A G ν) := by
    have hI : I ⊆ Ioi y := fun _ hx => hy.trans_le hx.1
    have hd : Disjoint (Iio y) I := Set.disjoint_left.mpr fun _ hx hxa => (hx.trans hy).not_ge hxa.1
    rw [hfact ν hν y]
    apply Prod.ext <;>
      simp only [radialInverseVector,radialInverseVectorDeriv,leftIntegral,rightIntegral,
        hzero _ hd,hfull _ hI,← hInv] <;> rw [smul_zero,zero_add,smul_comm (W ν)⁻¹]
  have hBRight (ν : ℂ) (hν : ν ∈ K) (y : ℝ) (hy : b < y) :
      B ν y = ((G ν y).1 • A H ν,(G ν y).2 • A H ν) := by
    have hI : I ⊆ Iio y := fun _ hx => hx.2.trans_lt hy
    have hd : Disjoint (Ioi y) I := Set.disjoint_left.mpr fun _ hx hxb => (hy.trans hx).not_ge hxb.2
    rw [hfact ν hν y]
    apply Prod.ext <;>
      simp only [radialInverseVector,radialInverseVectorDeriv,leftIntegral,rightIntegral,
        hzero _ hd,hfull _ hI,← hInv] <;> rw [smul_zero,add_zero,smul_comm (W ν)⁻¹]
  have hNorm (q : State) (u : AngularCoefficients) : ‖(q.1 • u,q.2 • u)‖ = ‖q‖*‖u‖ := by
    rw [Prod.norm_def,Prod.norm_def,norm_smul,norm_smul,max_mul_of_nonneg _ _ (norm_nonneg _)]
  obtain ⟨D,E₁,E₂,_,hE₁,hE₂,hEnd₁,hEnd₂⟩ := kerrModeAxis_compact_state_decay hM (m:ℝ) hζ hK
  let d := max D (max (1-a) (b+1))
  have hd₀ : D ≤ d := le_max_left _ _
  have hd₁ : 1-a ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hd₂ : b+1 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨d,E₁*C₁,E₂*C₂,mul_nonneg hE₁ hC₁,mul_nonneg hE₂ hC₂,?_,?_⟩
  · intro ν hν y hy
    change ‖B ν y‖ ≤ _
    rw [hBLeft ν hν y (by linarith only [hy,hd₁]),hNorm]
    exact (mul_le_mul (hEnd₁ ν hν y (by linarith only [hd₀,hy])) (hB₁ ν hν)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · intro ν hν y hy
    change ‖B ν y‖ ≤ _
    rw [hBRight ν hν y (by linarith only [hy,hd₂]),hNorm]
    exact (mul_le_mul (hEnd₂ ν hν y (hd₀.trans hy)) (hB₂ ν hν)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- A compactly forced contour response and its radial derivative vanish
at both ends of the axis whenever the imaginary frequency is positive. -/
theorem kerrContourSource_tendsto_ends {M : ℝ} (hM : 0 < M) (m : ℤ)
    {c ζ : ℂ} {r : ℝ} (hr : 0 < r) (hζ : 0 < ζ.im)
    (hReg : ∀ ν ∈ closedBall c r, (ζ,ν) ∈ kerrModeRegular hM (m:ℝ))
    (hSep : ∀ ν ∈ sphere c r, uniformlySeparated m ν)
    (hUnit : ∀ ν ∈ sphere c r, IsUnit (neumannFactor m (kerrModePotential M m ζ) ν))
    {J : ℝ → AngularCoefficients} (hJ : Continuous J) {a b : ℝ}
    (hSupport : ∀ x ∉ Icc a b, J x = 0) :
    let U := fun y => (kerrContourSource hM m c r ζ J y,kerrContourSourceDeriv hM m c r ζ J y)
    Tendsto U atBot (𝓝 0) ∧ Tendsto U atTop (𝓝 0) := by
  let R := angularResolvent m (kerrModePotential M m ζ)
  let B := fun ν y => (kerrModeResponse hM (m:ℝ) (ζ,ν) J y,
    kerrModeResponseDeriv hM (m:ℝ) (ζ,ν) J y)
  let U := fun y => (kerrContourSource hM m c r ζ J y,kerrContourSourceDeriv hM m c r ζ J y)
  have hRc : ContinuousOn R (sphere c r) := fun ν hν =>
    (angularResolvent_differentiableAt (ν := id) (V := fun _ => kerrModePotential M m ζ)
      differentiableAt_id (differentiableAt_const _) (hSep ν hν) (hUnit ν hν)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hRc
  have hNorm (y d : ℝ) (h : ∀ ν ∈ sphere c r, ‖B ν y‖ ≤ d) : ‖U y‖ ≤ r*(max 0 C*d) := by
    have hB (ν : ℂ) (hν : ν ∈ sphere c r) (z : AngularCoefficients) (hz : ‖z‖ ≤ ‖B ν y‖) :
        ‖R ν z‖ ≤ max 0 C*d :=
      ((R ν).le_opNorm z).trans (mul_le_mul ((hC ν hν).trans (le_max_right _ _))
        (hz.trans (h ν hν)) (norm_nonneg _) (le_max_left _ _))
    change ‖(kerrContourSource hM m c r ζ J y,kerrContourSourceDeriv hM m c r ζ J y)‖ ≤ _
    rw [Prod.norm_def]
    apply max_le
    · unfold kerrContourSource normalizedCircle
      exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le (fun ν hν =>
        hB ν hν _ (le_max_left _ _))
    · unfold kerrContourSourceDeriv normalizedCircle
      exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le (fun ν hν =>
        hB ν hν _ (le_max_right _ _))
  obtain ⟨D,C₁,C₂,_,_,hLeft,hRight⟩ := kerrModeResponse_compact_state_bound hM m hζ
    (isCompact_sphere c r) (fun ν hν => hReg ν (sphere_subset_closedBall hν)) hJ hSupport
  have hLimit {t : ℝ} (ht : 0 < t) :
      Tendsto (fun y : ℝ => Real.exp y*Real.exp (-t*Real.exp y)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x*Real.exp (-t*x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 t ht
    exact h.comp Real.tendsto_exp_atTop
  have hκ : 0 < (Radial.kappa M (m:ℝ) ζ).im := by rw [kappa_im]; positivity
  have hleft : Tendsto (fun y : ℝ => Real.exp (-y)*
      Real.exp (-(Radial.kappa M (m:ℝ) ζ).im*Real.exp (-y))) atBot (𝓝 0) :=
    (hLimit hκ).comp (show Tendsto (fun y : ℝ => -y) atBot atTop from tendsto_neg_atBot_atTop)
  have hright := hLimit hζ
  change Tendsto U atBot (𝓝 0) ∧ Tendsto U atTop (𝓝 0)
  refine ⟨?_,?_⟩
  · have ht : Tendsto (fun y : ℝ => r*(max 0 C*(C₁*(Real.exp (-y)*
        Real.exp (-(Radial.kappa M (m:ℝ) ζ).im*Real.exp (-y)))))) atBot (𝓝 0) := by
      simpa only [mul_zero] using (((hleft.const_mul C₁).const_mul (max 0 C)).const_mul r)
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_le_atBot (-D)] with y hy
    exact hNorm y _ (fun ν hν => hLeft ν hν y hy)
  · have ht : Tendsto (fun y : ℝ => r*(max 0 C*(C₂*(Real.exp y*
        Real.exp (-ζ.im*Real.exp y))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (((hright.const_mul C₂).const_mul (max 0 C)).const_mul r)
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_ge_atTop D] with y hy
    exact hNorm y _ (fun ν hν => hRight ν hν y hy)

end
end ExtremalKerr.AngularSpectral
