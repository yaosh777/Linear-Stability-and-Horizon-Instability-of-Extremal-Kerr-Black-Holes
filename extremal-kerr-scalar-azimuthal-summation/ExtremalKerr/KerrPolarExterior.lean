import ExtremalKerr.KerrPolarBoundary

/-! Uniform exterior bounds for the actual finite Green response on
ordinary compact frequency sets. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter Metric Set MeasureTheory AngularSpectral Radial.Entire Chart
open scoped Topology BigOperators
attribute [local instance] positivePeriod

set_option maxHeartbeats 600000 in
private theorem closedCluster_polar_exterior_bound
    {M : ℝ} {hM : 0 < M} {m : ℤ} {ζ₀ c : ℂ} {r : ℝ}
    (N : KerrClosedClusterNeighborhood hM m ζ₀ c r) (a : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hSub : K ⊆ closedUpperFrequencyDisk ζ₀ N.width)
    {J : ℂ → ℝ → AngularCoefficients}
    (hJ : ContinuousOn (fun p : ℂ × ℝ => J p.1 p.2) (K ×ˢ univ))
    {Y B : ℝ} (hY : ∀ ζ ∈ K, ∀ x > Y, J ζ x = 0) (hB : 0 ≤ B)
    (hJB : ∀ ζ ∈ K, ∀ x, ‖(kerrAxisWeight M ζ.im x:ℂ) • J ζ x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ K, ∀ y ≥ a,
      ‖sphericalPolarSeries m (N.response ζ (J ζ) y)‖ ≤ C*Real.exp (-y/2) := by
  classical
  have hLocal (ν : ℂ) (hν : ν ∈ N.centers) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ K, ∀ y ≥ a,
        let W := kerrContourSource hM m ν (N.radius ν) ζ (J ζ) y
        ∃ hDom : SphericalDomain m W,
          ‖W‖+‖sphericalOperator m W hDom‖ ≤ C*Real.exp (-y/2) :=
    kerrContourSource_exterior_graph_bound hM m a (N.radius_pos ν hν).le hK
      (N.separated ν hν) (fun ζ hζ => N.unit ζ (hSub hζ) ν hν)
      (fun p hp => N.regular p.1 (hSub hp.1) ν hν p.2 (sphere_subset_closedBall hp.2))
      hJ hY hB hJB
  let C := fun ν => if hν : ν ∈ N.centers then (hLocal ν hν).choose else 0
  have hC (ν : ℂ) (hν : ν ∈ N.centers) : 0 ≤ C ν := by
    rw [show C ν = (hLocal ν hν).choose from dite_eq_left hν]
    exact (hLocal ν hν).choose_spec.1
  let T := ∑ ν ∈ N.centers, C ν
  have hT : 0 ≤ T := Finset.sum_nonneg hC
  refine ⟨‖polarGraphObservation m‖*T,by positivity,?_⟩
  intro ζ hζ y hy
  let W := fun ν => kerrContourSource hM m ν (N.radius ν) ζ (J ζ) y
  have hD (ν : ℂ) (hν : ν ∈ N.centers) :
      ∃ hDom : SphericalDomain m (W ν),
        ‖W ν‖+‖sphericalOperator m (W ν) hDom‖ ≤ C ν*Real.exp (-y/2) := by
    rw [show C ν = (hLocal ν hν).choose from dite_eq_left hν]
    exact (hLocal ν hν).choose_spec.2 ζ hζ y hy
  let A := fun ν => if hν : ν ∈ N.centers then sphericalOperator m (W ν) (hD ν hν).choose else 0
  have hOp (ν : ℂ) (hν : ν ∈ N.centers) :
      ∃ hDom : SphericalDomain m (W ν), sphericalOperator m (W ν) hDom = A ν :=
    ⟨(hD ν hν).choose,by
      change sphericalOperator m (W ν) (hD ν hν).choose =
        (if k : ν ∈ N.centers then sphericalOperator m (W ν) (hD ν k).choose else 0)
      rw [dite_eq_left hν]⟩
  obtain ⟨hDom,hAct⟩ := sphericalOperator_finset_sum N.centers hOp
  have hT₀ : ‖∑ ν ∈ N.centers, W ν‖+‖∑ ν ∈ N.centers, A ν‖ ≤ T*Real.exp (-y/2) := by
    calc
      _ ≤ (∑ ν ∈ N.centers, ‖W ν‖)+(∑ ν ∈ N.centers, ‖A ν‖) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ = ∑ ν ∈ N.centers, (‖W ν‖+‖A ν‖) := Finset.sum_add_distrib.symm
      _ ≤ ∑ ν ∈ N.centers, C ν*Real.exp (-y/2) := by
        apply Finset.sum_le_sum
        intro ν hν
        rw [show A ν = sphericalOperator m (W ν) (hD ν hν).choose from dite_eq_left hν]
        exact (hD ν hν).choose_spec
      _ = _ := (Finset.sum_mul N.centers C _).symm
  have hObs := (polarGraphObservation m).le_opNorm
    ((∑ ν ∈ N.centers, W ν)+sphericalOperator m (∑ ν ∈ N.centers, W ν) hDom)
  have hEq : sphericalPolarSeries m (N.response ζ (J ζ) y) =
      polarGraphObservation m ((∑ ν ∈ N.centers, W ν)+
        sphericalOperator m (∑ ν ∈ N.centers, W ν) hDom) :=
    (polarGraphObservation_hasSum m (∑ ν ∈ N.centers, W ν) hDom).tsum_eq
  rw [hEq]
  calc
    _ ≤ _ := hObs
    _ ≤ ‖polarGraphObservation m‖*(‖∑ ν ∈ N.centers, W ν‖+‖∑ ν ∈ N.centers, A ν‖) := by
      rw [hAct]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖polarGraphObservation m‖*(T*Real.exp (-y/2)) :=
      mul_le_mul_of_nonneg_left hT₀ (norm_nonneg _)
    _ = _ := by rw [mul_assoc]

/-- Return the polar profile to the future regular chart. -/
def exteriorPolarProfile (M : ℝ) (m : ℤ) (ζ : ℂ) (y : ℝ) (u : AngularCoefficients) :
    C(PolarInterval,ℂ) :=
  (kerrRadialFactor M (m:ℝ) ζ y)⁻¹ • sphericalPolarSeries m u

private theorem exteriorPolarProfile_weighted_bound {M a : ℝ} (hM : 0 < M)
    {m : ℤ} {ζ : ℂ} (hi : 0 ≤ ζ.im) (hi' : ζ.im ≤ 1) {y : ℝ} (hy : a ≤ y)
    {u : AngularCoefficients} {C : ℝ} (hC : 0 ≤ C)
    (hU : ‖sphericalPolarSeries m u‖ ≤ C*Real.exp (-y/2)) :
    (M+Real.exp y)*‖exteriorPolarProfile M m ζ y u‖ ≤
      (1+M*Real.exp (-a))*Real.exp (2*M*|a|+2*M^2*Real.exp (-a))*C := by
  let z := kerrRadialFactor M (m:ℝ) ζ y
  let w := kerrAxisWeight M ζ.im y
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hW : w*‖z‖ = (M+Real.exp y)*Real.exp (y/2) := by
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (kerrAxisWeight_pos hM _ _).le]
      using kerrRadialFactor_weighted_norm hM (m:ℝ) ζ y
  have hArg : -(2*M*ζ.im)*y+2*M^2*ζ.im*Real.exp (-y) ≤ 2*M*|a|+2*M^2*Real.exp (-a) := by
    have hya : -y ≤ |a| := (neg_le_neg hy).trans (neg_le_abs _)
    have h₁ : -(2*M*ζ.im)*y ≤ 2*M*|a| := by
      calc
        _ = (2*M*ζ.im)*(-y) := by ring
        _ ≤ (2*M*ζ.im)*|a| := mul_le_mul_of_nonneg_left hya (by positivity)
        _ = (2*M*|a|)*ζ.im := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hi'
    have h₂ : 2*M^2*ζ.im*Real.exp (-y) ≤ 2*M^2*Real.exp (-a) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr (neg_le_neg hy)) (Real.exp_pos _).le (by positivity)
      exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 2*M^2)).trans_eq (mul_one _)
    linarith
  have hRatio : (M+Real.exp y)*‖z‖⁻¹*(Real.exp (-y/2)) = w*Real.exp (-y) := by
    have he : (M+Real.exp y)*‖z‖⁻¹ = w*Real.exp (-y/2) := by
      rw [← div_eq_mul_inv,div_eq_iff hz.ne']
      symm
      calc
        _ = (w*‖z‖)*Real.exp (-y/2) := mul_right_comm _ _ _
        _ = _ := by
          rw [hW,mul_assoc,← Real.exp_add,show y/2 + -y/2 = 0 by ring,Real.exp_zero,mul_one]
    rw [he,mul_assoc,← Real.exp_add,show -y/2 + -y/2 = -y by ring]
  have hWb : w*Real.exp (-y) ≤ (1+M*Real.exp (-a))*Real.exp (2*M*|a|+2*M^2*Real.exp (-a)) := by
    have hrad : (M+Real.exp y)*Real.exp (-y) ≤ 1+M*Real.exp (-a) := by
      rw [add_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero]
      exact (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hy)) hM.le) le_rfl).trans_eq
        (add_comm _ _)
    unfold w kerrAxisWeight
    rw [mul_right_comm]
    exact mul_le_mul hrad (Real.exp_le_exp.mpr hArg) (Real.exp_pos _).le (by positivity)
  change (M+Real.exp y)*‖z⁻¹ • sphericalPolarSeries m u‖ ≤ _
  rw [norm_smul,norm_inv,← mul_assoc]
  calc
    _ ≤ ((M+Real.exp y)*‖z‖⁻¹)*(C*Real.exp (-y/2)) :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = (((M+Real.exp y)*‖z‖⁻¹)*Real.exp (-y/2))*C := by ring
    _ = (w*Real.exp (-y))*C := by rw [hRatio]
    _ ≤ _ := mul_le_mul_of_nonneg_right hWb hC


set_option maxHeartbeats 500000 in
private theorem CauchyEstimates.exteriorProfile_bound_near_ordinary_real
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0)
    (hSmall : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (a : ℝ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ ζ ∈ ball (ω:ℂ) d, 0 < ζ.im → ∀ y ≥ a,
      (M+Real.exp y)*‖exteriorPolarProfile M m ζ y
        (kerrCumulativeResponse hM m n ζ (L ζ) y)‖ ≤ C := by
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let z₀ : ℂ := (ω:ℂ)
  let N : KerrClosedClusterNeighborhood hM m z₀ 0 (midpointRadius m n) :=
    Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
    (kerrModeParameters_real_noncritical hω hκ) n hSmall)
  have hLc : Continuous (fun p : ℂ × ℝ => L p.1 p.2) :=
    logarithmicFrequencySource_continuous M b (h.components.continuous 0) m
  have hV : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hSize : Continuous (fun ζ => 8*‖kerrModePotential M m ζ‖) := hV.continuous.norm.const_mul _
  obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hSize continuous_const).mem_nhds hSmall)
  let d := min N.width (min (s/2) 1)
  have hd : 0 < d := lt_min N.width_pos (lt_min (half_pos hs) zero_lt_one)
  have hdN : d ≤ N.width := min_le_left _ _
  have hdMin : d ≤ min (s/2) 1 := min_le_right N.width _
  have hdS : d < s := (hdMin.trans (min_le_left (s/2) 1)).trans_lt (half_lt_self hs)
  have hd₁ : d ≤ 1 := hdMin.trans (min_le_right (s/2) 1)
  let K := closedUpperFrequencyDisk z₀ d
  have hK : IsCompact K := isCompact_closedUpperFrequencyDisk z₀ d
  have hSub : K ⊆ closedUpperFrequencyDisk z₀ N.width :=
    fun _ hz => ⟨closedBall_subset_closedBall hdN hz.1,hz.2⟩
  obtain ⟨Y,B,hB,hY,hJB,hI⟩ := h.logarithmicFrequencySource_bounds hM m hK
  have hLcont : ContinuousOn (fun p : ℂ × ℝ => L p.1 p.2) (K ×ˢ univ) := hLc.continuousOn
  obtain ⟨D,hD,hDbd⟩ := closedCluster_polar_exterior_bound (J := L) N a hK hSub hLcont hY hB hJB
  have hC : 0 ≤ (1+M*Real.exp (-a))*Real.exp (2*M*|a|+2*M^2*Real.exp (-a))*D :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hM.le (Real.exp_pos _).le))
      (Real.exp_pos _).le) hD
  refine ⟨d,_,hd,hC,?_⟩
  intro ζ hζ hi y hy
  have hζK : ζ ∈ K := ⟨ball_subset_closedBall hζ,show 0 ≤ ζ.im from hi.le⟩
  have hi' : ζ.im ≤ 1 := by
    have hDist : ‖ζ-z₀‖ < d := by simpa only [mem_ball,dist_eq_norm] using hζ
    have hIm := Complex.abs_im_le_norm (ζ-z₀)
    simp only [z₀,sub_im,ofReal_im,sub_zero] at hIm
    exact (le_abs_self _).trans (hIm.trans (hDist.le.trans hd₁))
  let e := fun x : ℝ => (ζ,x)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hLζ : Continuous ((fun p : ℂ × ℝ => L p.1 p.2) ∘ e) := hLc.comp he
  have hζS : ζ ∈ ball z₀ s := ball_subset_ball hdS.le hζ
  have hGap : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n := hS hζS
  have hEq : kerrCumulativeResponse hM m n ζ (L ζ) y = N.response ζ (L ζ) y :=
    kerrCumulativeResponse_eq_closedLocal hM m n N (ball_subset_ball hdN hζ) hi
      hGap hLζ (hI ζ hζK) (hY ζ hζK) y
  exact (congrArg (fun u => (M+Real.exp y)*‖exteriorPolarProfile M m ζ y u‖) hEq).trans_le
    (exteriorPolarProfile_weighted_bound hM hi.le hi' hy hD (hDbd ζ hζK y hy))

set_option maxHeartbeats 850000 in
/-- For fixed azimuthal mode and angular cutoff, the actual finite Green
response has a uniform inverse-radius bound on an entire exterior region,
on any ordinary compact real-frequency set and on a nearby upper strip. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_compact_exterior_bound
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M) (m : ℤ) (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K)
    (hOrd : ∀ ω ∈ K, ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
      8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n)
    {δ : ℝ} (hδ : 0 < δ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    ∃ U : Set ℂ, IsOpen U ∧ Complex.ofReal '' K ⊆ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ ∈ U, 0 < ζ.im → ∀ y, δ ≤ Real.exp y →
        (M+Real.exp y)*‖exteriorPolarProfile M m ζ y
          (kerrCumulativeResponse hM m n ζ (L ζ) y)‖ ≤ C) ∧
      ∀ ω (hω : ω ∈ K) y, δ ≤ Real.exp y →
        (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y
          (kerrRealCumulativeResponse hM m n ω (hOrd ω hω).1
            (hOrd ω hω).2.1 (hOrd ω hω).2.2 (L (ω:ℂ)) y)‖ ≤ C := by
  classical
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let a := Real.log δ
  have hLocal (ω : K) := h.exteriorProfile_bound_near_ordinary_real hM m n
    (hOrd ω ω.property).1 (hOrd ω ω.property).2.1 (hOrd ω ω.property).2.2 a
  choose d C hd hC hBd using hLocal
  let V := fun ω : K => ball (ω.val:ℂ) (d ω)
  have hCov : Complex.ofReal '' K ⊆ ⋃ ω : K, V ω := by
    rintro _ ⟨ω,hω,rfl⟩
    exact mem_iUnion.mpr ⟨⟨ω,hω⟩,mem_ball_self (hd ⟨ω,hω⟩)⟩
  obtain ⟨t,ht⟩ := (hK.image Complex.continuous_ofReal).elim_finite_subcover V
    (fun _ => isOpen_ball) hCov
  let U := ⋃ ω ∈ t, V ω
  let B := ∑ ω ∈ t, C ω
  have hU : IsOpen U := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hUpper (ζ : ℂ) (hζ : ζ ∈ U) (hi : 0 < ζ.im) (y : ℝ) (hy : δ ≤ Real.exp y) :
      (M+Real.exp y)*‖exteriorPolarProfile M m ζ y
        (kerrCumulativeResponse hM m n ζ (L ζ) y)‖ ≤ B := by
    obtain ⟨ω,hω⟩ := mem_iUnion.mp hζ
    obtain ⟨hωt,hζω⟩ := mem_iUnion.mp hω
    have hya : a ≤ y := by
      rw [show a = Real.log δ from rfl,← Real.log_exp y]
      exact Real.log_le_log hδ hy
    exact (hBd ω ζ hζω hi y hya).trans
      (Finset.single_le_sum (f := C) (fun x _ => hC x) hωt)
  refine ⟨U,hU,ht,B,Finset.sum_nonneg (fun _ _ => hC _),hUpper,?_⟩
  intro ω hω y hy
  let e := fun ε : ℝ => (ω:ℂ)+I*(ε:ℂ)
  let P := fun ε => sphericalPolarSeries m (kerrCumulativeResponse hM m n (e ε) (L (e ε)) y)
  let P₀ := sphericalPolarSeries m (kerrRealCumulativeResponse hM m n ω
    (hOrd ω hω).1 (hOrd ω hω).2.1 (hOrd ω hω).2.2 (L (ω:ℂ)) y)
  have hLim : Tendsto P (𝓝[>] 0) (𝓝 P₀) :=
    h.cumulativeFrequencyResponse_real_polar_tendsto hM m n (hOrd ω hω).1
      (hOrd ω hω).2.1 (hOrd ω hω).2.2 y
  have he : Continuous e := by unfold e; fun_prop
  have he₀ : e 0 = (ω:ℂ) := by simp [e]
  have heLim : Tendsto e (𝓝[>] 0) (𝓝 (ω:ℂ)) := by
    rw [← he₀]
    exact he.continuousAt.continuousWithinAt
  let f := fun ζ => kerrRadialFactor M (m:ℝ) ζ y
  have hf : Continuous f := by unfold f kerrRadialFactor Radial.kappa; fun_prop
  have hf' : Continuous (fun ζ => (f ζ)⁻¹) := hf.inv₀ (fun _ => Complex.exp_ne_zero _)
  have hiLim := (hf'.continuousAt (x := (ω:ℂ))).tendsto.comp heLim
  have hP := ((hiLim.smul hLim).norm).const_mul (M+Real.exp y)
  have hEv : ∀ᶠ ε : ℝ in 𝓝[>] 0, (M+Real.exp y)*‖(f (e ε))⁻¹ • P ε‖ ≤ B := by
    filter_upwards [heLim.eventually (hU.mem_nhds (ht (mem_image_of_mem _ hω))),self_mem_nhdsWithin]
      with ε hεU hε
    have heIm : (e ε).im = ε := by simp [e,add_im,mul_im]
    exact hUpper (e ε) hεU (show 0 < (e ε).im by rwa [heIm]) y hy
  exact le_of_tendsto hP hEv

end
end ExtremalKerr
