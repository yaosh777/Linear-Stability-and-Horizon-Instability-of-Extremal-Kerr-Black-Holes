import ExtremalKerr.KerrRealBandResponse
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring

/-! Summation of the real Kerr response over the positive shifted angular bands. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set Chart AngularSpectral Radial.Entire
open scoped BigOperators InnerProductSpace Real Topology
attribute [local instance] positivePeriod

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

private def dyadicIndex (q : ℝ) : ℕ := Nat.log 2 ⌊q⌋₊

private theorem dyadicIndex_mono : Monotone dyadicIndex :=
  fun _ _ h => Nat.log_mono_right (Nat.floor_mono h)

private theorem dyadicIndex_bounds {q : ℝ} (hq : 1 ≤ q) :
    (2:ℝ)^dyadicIndex q ≤ q ∧ q < (2:ℝ)^(dyadicIndex q+1) := by
  have hq₀ := zero_le_one.trans hq
  have hf : ⌊q⌋₊ ≠ 0 := (Nat.floor_pos.mpr hq).ne'
  have hLower : (2:ℝ)^dyadicIndex q ≤ (⌊q⌋₊:ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 hf)
  have hUpper : ⌊q⌋₊ < 2^(dyadicIndex q+1) := Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨hLower.trans (Nat.floor_le hq₀),by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.floor_lt hq₀).mp hUpper⟩

private theorem dyadicResponseWeight_le_scale {q : ℝ} (hq : 1 ≤ q) :
    dyadicResponseWeight (dyadicIndex q) ≤ 2*(q⁻¹*(1+Real.log (2*q))^(5/2:ℝ)) := by
  obtain ⟨hl,hu⟩ := dyadicIndex_bounds hq
  let L : ℝ := (2:ℝ)^dyadicIndex q
  have hL : 0 < L := by dsimp [L]; positivity
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hu' : q ≤ 2*L := by
    rw [pow_succ,mul_comm] at hu
    exact hu.le
  have hInv : L⁻¹ ≤ 2*q⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hq₀).mpr
    calc
      _ ≤ L⁻¹*(2*L) := mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hL.le)
      _ = 2 := by rw [← mul_left_comm 2,inv_mul_cancel₀ hL.ne',mul_one]
  have hLog : 1+Real.log (2*L) ≤ 1+Real.log (2*q) :=
    add_le_add le_rfl (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hl (by norm_num)))
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hP : 0 ≤ 1+Real.log (2*L) := add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  rw [dyadicResponseWeight_eq]
  change L⁻¹*(1+Real.log (2*L))^(5/2:ℝ) ≤ _
  calc
    _ ≤ (2*q⁻¹)*(1+Real.log (2*q))^(5/2:ℝ) :=
      mul_le_mul hInv (Real.rpow_le_rpow hP hLog (by norm_num))
        (Real.rpow_nonneg hP _) (by positivity)
    _ = _ := by ring

/-- Common lower scale of the shifted angular eigenvalues at a real frequency. -/
def realAngularFrequencyScale (m : ℤ) (ω : ℝ) : ℝ :=
  Real.sqrt (1+(m:ℝ)^2+ω^2)

theorem one_le_realAngularFrequencyScale (m : ℤ) (ω : ℝ) :
    1 ≤ realAngularFrequencyScale m ω := by
  simpa only [Real.sqrt_one,realAngularFrequencyScale] using
    (Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+(m:ℝ)^2+ω^2 by nlinarith [sq_nonneg (m:ℝ),sq_nonneg ω]))

/-- Real frequency weight obtained by summing the quantitative angular bands. -/
def realDyadicFrequencyWeight (M : ℝ) (m : ℤ) (ω : ℝ) : ℝ :=
  let q := realAngularFrequencyScale m ω
  ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹) *
    (Real.sqrt ((π^2+8)/scale m) * ((realFrequencyLog M m ω)^2 *
      (q⁻¹*(1+Real.log (2*q))^(5/2:ℝ))))

theorem realDyadicFrequencyWeight_nonneg {M : ℝ} (hM : 0 ≤ M) (m : ℤ) (ω : ℝ) :
    0 ≤ realDyadicFrequencyWeight M m ω := by
  unfold realDyadicFrequencyWeight
  have hq := one_le_realAngularFrequencyScale m ω
  have hlog : 0 ≤ Real.log (2*realAngularFrequencyScale m ω) := Real.log_nonneg (by linarith)
  positivity

private theorem dyadic_band_rescale_bound {K R A B : ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ) :
    let L := (2:ℝ)^k
    (1+Real.log (2*(K*L)))^2*((K*L)⁻¹*
      (2*A+Real.sqrt (Real.log R+4*Real.log (K*L))*(K^2*B))) ≤
    (1+Real.log K)^2*((2*A+K^2*Real.sqrt (Real.log R+4*Real.log K+4)*B)*
      dyadicResponseWeight k) := by
  intro L
  let P := 1+Real.log (2*L)
  let X := Real.log R+4*Real.log K+4
  let F := 2*A+K^2*Real.sqrt X*B
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hpLog : 0 ≤ Real.log (2*L) := Real.log_nonneg (by linarith)
  have hP : 1 ≤ P := le_add_of_nonneg_right hpLog
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hLog : 1+Real.log (2*(K*L)) ≤ (1+Real.log K)*P := by
    rw [show 2*(K*L) = K*(2*L) by ring,Real.log_mul hK₀.ne' (by positivity)]
    dsimp [P]
    nlinarith only [mul_nonneg hlogK hpLog]
  have hKL : L ≤ K*L := le_mul_of_one_le_left hL₀.le hK
  have hLog₀ : 0 ≤ 1+Real.log (2*(K*L)) := add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hExp : (1+Real.log (2*(K*L)))^2 ≤ (1+Real.log K)^2*P^2 :=
    (pow_le_pow_left₀ hLog₀ hLog 2).trans_eq (mul_pow _ _ _)
  have hAux : Real.log L ≤ Real.log (2*L) := Real.log_le_log hL₀ (by linarith)
  have hSqrt : Real.sqrt (Real.log R+4*Real.log (K*L)) ≤ Real.sqrt X*Real.sqrt P := by
    rw [← Real.sqrt_mul hX]
    apply Real.sqrt_le_sqrt
    rw [Real.log_mul hK₀.ne' hL₀.ne']
    dsimp [X,P]
    nlinarith only [hAux,mul_nonneg (show 0 ≤ Real.log R+4*Real.log K by positivity) hpLog]
  have hOne : 1 ≤ Real.sqrt P := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hP
  have hA' : 2*A ≤ (2*A)*Real.sqrt P := le_mul_of_one_le_right (by positivity) hOne
  have hB' : Real.sqrt (Real.log R+4*Real.log (K*L))*(K^2*B) ≤
      (K^2*Real.sqrt X*B)*Real.sqrt P :=
    (mul_le_mul_of_nonneg_right hSqrt (by positivity)).trans_eq (by ring)
  have hBudget : 2*A+Real.sqrt (Real.log R+4*Real.log (K*L))*(K^2*B) ≤ F*Real.sqrt P :=
    (add_le_add hA' hB').trans_eq (by dsimp [F]; ring)
  have hInv : (K*L)⁻¹ ≤ L⁻¹ := inv_anti₀ hL₀
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hL₀.le)
  have hInner : (K*L)⁻¹*(2*A+Real.sqrt (Real.log R+4*Real.log (K*L))*(K^2*B)) ≤
      L⁻¹*(F*Real.sqrt P) := mul_le_mul hInv hBudget (by positivity) (by positivity)
  have hPow : P^2*Real.sqrt P = P^(5/2:ℝ) := by
    rw [← Real.rpow_two,Real.sqrt_eq_rpow,← Real.rpow_add (zero_lt_one.trans_le hP)]
    norm_num
  calc
    _ ≤ ((1+Real.log K)^2*P^2)*(L⁻¹*(F*Real.sqrt P)) :=
      mul_le_mul hExp hInner (by positivity) (by positivity)
    _ = (1+Real.log K)^2*(F*(L⁻¹*(P^2*Real.sqrt P))) := by ring
    _ = _ := by rw [hPow,dyadicResponseWeight_eq]

private theorem exteriorPolarProfile_finset_sum {ι : Type*} (M : ℝ) (m : ℤ) (ζ : ℂ)
    (y : ℝ) (t : Finset ι) {v : ι → AngularCoefficients}
    (h : ∀ i ∈ t, SphericalDomain m (v i)) :
    exteriorPolarProfile M m ζ y (∑ i ∈ t, v i) =
      ∑ i ∈ t, exteriorPolarProfile M m ζ y (v i) := by
  classical
  let d := fun i => if hi : i ∈ t then sphericalOperator m (v i) (h i hi) else 0
  have hd (i : ι) (hi : i ∈ t) : sphericalOperator m (v i) (h i hi) = d i := by
    simp only [d,dite_eq_left hi]
  obtain ⟨hSum,hOp⟩ := sphericalOperator_finset_sum t (fun i hi => ⟨h i hi,hd i hi⟩)
  have hSeries : sphericalPolarSeries m (∑ i ∈ t, v i) = ∑ i ∈ t, sphericalPolarSeries m (v i) := by
    calc
      _ = polarGraphObservation m ((∑ i ∈ t, v i)+(∑ i ∈ t, d i)) := by
        simpa only [sphericalPolarSeries,hOp] using (polarGraphObservation_hasSum m _ hSum).tsum_eq
      _ = _ := by
        rw [← Finset.sum_add_distrib,map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [sphericalPolarSeries,hd i hi] using (polarGraphObservation_hasSum m _ (h i hi)).tsum_eq.symm
  simp only [exteriorPolarProfile,hSeries,Finset.smul_sum]

private theorem realFrequency_positive_shifted_moment
    {M R₀ v γ b : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
    (hF : FrameSmooth M F) (m : ℤ) (ω : ℝ) :
    let U := fun x : ℝ => angularMoment (h.components.continuous 0) b (ω:ℂ) m (M+x)
    ∃ V : ℝ → AngularCoefficients, Continuous V ∧
      ∀ x > 0, ∃ d : SphericalDomain m (U x),
        ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
          kerrModePotential M m (ω:ℂ) (U x) = V x := by
  intro U
  obtain ⟨G',hG',_,hAct⟩ := hF.angularMoment_shifted_source h.components m ω (b := b)
  let Q := fun x : ℝ => angularMoment hG' b (ω:ℂ) m (M+x)
  let β := 1+M^2*ω^2+ω^2-realAngularShift M m ω
  have hU : Continuous U :=
    (angularMoment_continuous (h.components.continuous 0) b (ω:ℂ) m).comp
      (continuous_const.add continuous_id)
  have hQ : Continuous Q :=
    (angularMoment_continuous hG' b (ω:ℂ) m).comp (continuous_const.add continuous_id)
  refine ⟨fun x => Q x+(β:ℂ) • U x,hQ.add (hU.const_smul (β:ℂ)),?_⟩
  intro x hx
  have hQV : realAngularAction M m ω (U x) (Q x) := hAct _ (lt_add_of_pos_right M hx)
  obtain ⟨d,hd⟩ := hQV
  refine ⟨d,?_⟩
  have hShift : (β:ℂ)+(realAngularShift M m ω:ℂ) = ((1+M^2*ω^2+ω^2:ℝ):ℂ) := by
    dsimp [β]
    push_cast
    ring
  change ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
      kerrModePotential M m (ω:ℂ) (U x) = Q x+(β:ℂ) • U x
  rw [← hShift,add_smul,← hd]
  abel

theorem realFrequency_positive_shifted_moment_eqOn {M ω : ℝ} {m : ℤ}
    {U V W : ℝ → AngularCoefficients} (hcV : Continuous V) (hcW : Continuous W)
    (hV : ∀ x > 0, ∃ d : SphericalDomain m (U x),
      ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
        kerrModePotential M m (ω:ℂ) (U x) = V x)
    (hW : ∀ x > 0, ∃ d : SphericalDomain m (U x),
      ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
        kerrModePotential M m (ω:ℂ) (U x) = W x) :
    EqOn V W (Ici 0) := by
  have he : EqOn V W (Ioi 0) := by
    intro x hx
    obtain ⟨d,hd⟩ := hV x hx
    obtain ⟨e,he⟩ := hW x hx
    exact hd.symm.trans he
  simpa only [closure_Ioi] using he.closure hcV hcW

set_option maxHeartbeats 3200000 in
/-- Summing the quantitative bands of an actual real Kerr response
gives a physical polar bound independent of the angular cutoff.
The radial supremum and the shifted angular action are common to all
bands, with one factor of decay at the joint angular and temporal scale. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_dyadic_bound
    {M : ℝ} (hM : 0 < M) :
    let K := 2*(1+M)
    ∃ C : ℝ, 0 < C ∧
      ∀ {R₀ v γ b R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
        (_hF : FrameSmooth M F) (_hR : 1 ≤ R) (_hSupport : R₀+v*b ≤ M+R)
        (m : ℤ) {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0),
      let U := fun x : ℝ => angularMoment (h.components.continuous 0) b (ω:ℂ) m (M+x)
      let Jω := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      ∃ V : ℝ → AngularCoefficients, Continuous V ∧
        (∀ x > 0, ∃ d : SphericalDomain m (U x),
          ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
            kerrModePotential M m (ω:ℂ) (U x) = V x) ∧
        ∀ {A : ℝ}, (∀ x ∈ Icc 0 R, ‖U x‖ ≤ A) →
          ∀ (n : ℕ) (hn : 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) (y : ℝ),
            let W := kerrRealCumulativeResponse hM m n ω hω hκ hn Jω y
            (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y W‖ ≤
              C*realDyadicFrequencyWeight M m ω*
                (2*A+K^2*Real.sqrt (Real.log R+4*Real.log K+4)*
                  Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2)) := by
  classical
  intro K
  obtain ⟨Cg,hCg,hBand⟩ := realFrequency_band_physical_response_bound_uniform hM
  obtain ⟨Ct,hCt,hTail⟩ := dyadicResponseWeight_tail
  have hK : 1 ≤ K := by dsimp [K]; linarith
  let C := 2*Cg*Ct*(1+Real.log K)^2
  have hLogK := Real.log_nonneg hK
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro R₀ v γ b R F G H J E h hF hR hSupport m ω hω hκ U Jω
  obtain ⟨V,hCont,hV⟩ := realFrequency_positive_shifted_moment h hF m ω
  refine ⟨V,hCont,hV,?_⟩
  intro A hA n hn y W
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hA₀ : 0 ≤ A := (norm_nonneg (U 0)).trans (hA 0 ⟨le_rfl,hR₀⟩)
  let N := Classical.choice (kerrClosedCumulativeContourNeighborhood_exists hM m
    (kerrModeParameters_real_noncritical hω hκ) n hn)
  let d (p : ↥N.centers) := Module.finrank ℂ (LinearMap.range
    (normalizedCircle (angularResolvent m (kerrModePotential M m (ω:ℂ))) p.val (N.radius p.val)).toLinearMap)
  obtain ⟨es,νs,hEigR,hDom,hOrth,hSum⟩ :=
    h.cumulativeFrequencyResponse_real_modal_graph_sum hM m n hω hκ hn
  let ι := Sigma (fun p : ↥N.centers => Fin (d p))
  let e := fun i : ι => (es i.1 i.2 : AngularCoefficients)
  let ν := fun i : ι => νs i.1 i.2
  let a := fun i : ι => ⟪e i,kerrModeResponse hM (m:ℝ) ((ω:ℂ),(ν i:ℂ)) Jω y⟫_ℂ
  choose dₑ hEig using fun i : ι => hDom i.1 i.2
  have hRad (i : ι) : ∃ f df, Radial.Eigenfunction M (m:ℝ) (ω:ℂ)
      (radialSeparation M (m:ℝ) (ω:ℂ) (ν i:ℂ)) f df := (hEigR i.1 i.2).2
  have hSum' : W = ∑ i : ι, a i • e i := by
    rw [Fintype.sum_sigma]
    exact hSum y
  let q := realAngularFrequencyScale m ω
  let j := dyadicIndex q
  let P := fun i : ι => 1+M^2*ω^2+ω^2+ν i
  have hq : 1 ≤ q := one_le_realAngularFrequencyScale m ω
  have hIndex (i : ι) : 1+(m:ℝ)^2+ω^2 ≤ P i := by
    obtain ⟨_,_,hr⟩ := hRad i
    exact real_mode_shifted_eigenvalue_lower hr
  have hRoot (i : ι) : q ≤ Real.sqrt (P i) := Real.sqrt_le_sqrt (hIndex i)
  have hj (i : ι) : j ≤ dyadicIndex (Real.sqrt (P i)) := dyadicIndex_mono (hRoot i)
  let band := fun i : ι => dyadicIndex (Real.sqrt (P i))-j
  let labels := Finset.univ.image band
  let s := fun k : ℕ => (Finset.univ : Finset ι).filter (fun i => band i = k)
  let w := fun k : ℕ => ∑ i ∈ s k, a i • e i
  have hCoe (k : ℕ) : (∑ i : ↥(s k), a i • e i) = w k :=
    Finset.sum_coe_sort (s := s k) (fun i => a i • e i)
  have hGroups : W = ∑ k ∈ labels, w k := by
    rw [hSum']
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := labels)
      (fun i hi => Finset.mem_image_of_mem band hi) (fun i => a i • e i)).symm
  have hGraphE (i : ι) : realAngularAction M m ω (e i)
      (((realAngularShift M m ω+ν i:ℝ):ℂ) • e i) := by
    refine ⟨dₑ i,?_⟩
    rw [add_assoc,hEig i,Complex.ofReal_add,add_smul]
  have hDomain (k : ℕ) : SphericalDomain m (w k) := by
    obtain ⟨dd,_⟩ := realAngularAction_sum (fun i : ↥(s k) => hGraphE i) (fun i : ↥(s k) => a i)
    rwa [hCoe k] at dd
  let B := Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2)
  let X := 2*A+K^2*Real.sqrt (Real.log R+4*Real.log K+4)*B
  let D := (Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹
  let H := Real.sqrt ((π^2+8)/scale m)
  let Q := realFrequencyLog M m ω
  let C₂ := D*(H*(Cg*Q^2))
  have hB₀ : 0 ≤ B := Real.sqrt_nonneg _
  have hX₀ : 0 ≤ X := by dsimp [X]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂,D,H]; positivity
  let D₂ := C₂*((1+Real.log K)^2*X)
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  have hBandEst (k : ℕ) (hk : k ∈ labels) :
      (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (w k)‖ ≤ D₂*dyadicResponseWeight (j+k) := by
    obtain ⟨i₀,_,hi₀⟩ := Finset.mem_image.mp hk
    let L := (2:ℝ)^(j+k)
    let T := K*L
    let c := (K^2)⁻¹
    have hL : 1 ≤ L := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have hp (i : ↥(s k)) : L^2 ≤ P i ∧ P i ≤ (2*L)^2 := by
      have hb : dyadicIndex (Real.sqrt (P i))-j = k := (Finset.mem_filter.mp i.property).2
      have hi : dyadicIndex (Real.sqrt (P i)) = j+k := by have := hj (i:ι); omega
      have hp₁ : 1 ≤ Real.sqrt (P i) := hq.trans (hRoot i)
      obtain ⟨hl,hu⟩ := dyadicIndex_bounds hp₁
      rw [hi] at hl hu
      rw [pow_succ,mul_comm] at hu
      have hP₀ : 0 ≤ P i := (by positivity : 0 ≤ 1+(m:ℝ)^2+ω^2).trans (hIndex i)
      have hPow := Real.sq_sqrt hP₀
      exact ⟨(pow_le_pow_left₀ (by positivity : 0 ≤ L) hl 2).trans_eq hPow,
        hPow.symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu.le 2)⟩
    have hParams (i : ↥(s k)) : 1 ≤ T ∧ 0 < c ∧ M^2*ω^2 ≤ T^2 ∧
        |(m:ℝ)| ≤ T ∧ |ν i| ≤ T^2 ∧ c*T^2 ≤ P i := by
      obtain ⟨_,_,hr⟩ := hRad i
      exact real_mode_band_bounds_of_shifted hM hL hr (hp i).1 (hp i).2
    have hi₀' : i₀ ∈ s k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi₀⟩
    obtain ⟨hT,hc,hωT,hmT,_,_⟩ := hParams ⟨i₀,hi₀'⟩
    have hOrth' : Orthonormal ℂ (fun i : ↥(s k) => e i) := hOrth.comp Subtype.val Subtype.val_injective
    obtain ⟨V',hc',hV',hBand'⟩ := hBand h hF hR hSupport m hω hκ hOrth' (fun i : ↥(s k) => ν i)
      (fun i => dₑ i) (fun i => hEig i)
    have heV := realFrequency_positive_shifted_moment_eqOn hc' hCont hV' hV
    have hI : (∫ x in (0:ℝ)..R, ‖V' x‖^2) = ∫ x in (0:ℝ)..R, ‖V x‖^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hR₀] at hx
      change ‖V' x‖^2 = ‖V x‖^2
      rw [heV hx.1]
    have hb := hBand' hT hc hωT hmT (fun i => (hParams i).2.2.2.2.1)
      (fun i => (hParams i).2.2.2.2.2) hA y
    have hb' : (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (w k)‖ ≤
        C₂*((1+Real.log (2*T))^2*(T⁻¹*
          (2*A+Real.sqrt (Real.log R+4*Real.log T)*(K^2*B)))) := by
      have hb'' : (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (w k)‖ ≤
          D*(H*((Cg*(1+Real.log (2*T))^2*Q^2)*
            (T⁻¹*(2*A+Real.sqrt (Real.log R+4*Real.log T)*(c⁻¹*B))))) := by
        change (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y
          (∑ i : ↥(s k), a i • e i)‖ ≤ _ at hb
        rw [hCoe k,hI] at hb
        exact hb
      exact hb''.trans_eq (by dsimp [C₂,c]; rw [inv_inv]; ring)
    exact (hb'.trans (mul_le_mul_of_nonneg_left (dyadic_band_rescale_bound hK hR hA₀ hB₀ (j+k))
      hC₂)).trans_eq (by dsimp [D₂,X]; ring)
  obtain ⟨hs,hTs⟩ := hTail j
  calc
    _ ≤ ∑ k ∈ labels, (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (w k)‖ := by
      rw [hGroups,exteriorPolarProfile_finset_sum M m (ω:ℂ) y labels (fun k _ => hDomain k),← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ k ∈ labels, D₂*dyadicResponseWeight (j+k) := Finset.sum_le_sum hBandEst
    _ ≤ D₂*(Ct*dyadicResponseWeight j) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((hs.sum_le_tsum labels (fun _ _ => (dyadicResponseWeight_pos _).le)).trans hTs) hD₂
    _ ≤ D₂*(Ct*(2*(q⁻¹*(1+Real.log (2*q))^(5/2:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dyadicResponseWeight_le_scale hq) hCt.le) hD₂
    _ = _ := by dsimp [D₂,C₂,C,X,B,D,H,Q,q,realDyadicFrequencyWeight]; ring

/-- The same quantitative band bound holds for the full real angular
profile produced by the smooth-data cutoff limit. -/
theorem CauchyEstimates.cumulativeFrequencyResponse_real_dyadic_limit
    {M : ℝ} (hM : 0 < M) :
    let K := 2*(1+M)
    ∃ C : ℝ, 0 < C ∧
      ∀ {R₀ v γ b R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
        (_hF : FrameSmooth M F) (_hR : 1 ≤ R) (_hSupport : R₀+v*b ≤ M+R)
        (m : ℤ) {ω : ℝ} (hω : ω ≠ 0) (hκ : realKappa M (m:ℝ) ω ≠ 0),
      let U := fun x : ℝ => angularMoment (h.components.continuous 0) b (ω:ℂ) m (M+x)
      let Jω := logarithmicFrequencySource M b (h.components.continuous 0) m (ω:ℂ)
      ∃ (V : ℝ → AngularCoefficients) (n₀ : ℕ)
        (hn : ∀ k : ℕ, 8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k))
        (W : ℝ → AngularCoefficients),
        Continuous V ∧
        (∀ x > 0, ∃ d : SphericalDomain m (U x),
          ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
            kerrModePotential M m (ω:ℂ) (U x) = V x) ∧
        ∀ y,
          let Wₖ := fun k => kerrRealCumulativeResponse hM m (n₀+k) ω hω hκ (hn k) Jω y
          SphericalDomain m (W y) ∧ Tendsto Wₖ atTop (𝓝 (W y)) ∧
          Tendsto (fun n => (kerrRadialFactor M (m:ℝ) (ω:ℂ) y)⁻¹ •
            kerrRealPolarCutoffProfile hM m n
              (logarithmicFrequencySource M b (h.components.continuous 0) m) y ω) atTop
            (𝓝 (exteriorPolarProfile M m (ω:ℂ) y (W y))) ∧
          ∀ {A : ℝ}, (∀ x ∈ Icc 0 R, ‖U x‖ ≤ A) →
            (M+Real.exp y)*‖exteriorPolarProfile M m (ω:ℂ) y (W y)‖ ≤
              C*realDyadicFrequencyWeight M m ω*
                (2*A+K^2*Real.sqrt (Real.log R+4*Real.log K+4)*
                  Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2)) := by
  intro K
  obtain ⟨C,hC,hFinite⟩ := CauchyEstimates.cumulativeFrequencyResponse_real_dyadic_bound hM
  refine ⟨C,hC,?_⟩
  intro R₀ v γ b R F G H J E h hF hR hSupport m ω hω hκ U Jω
  obtain ⟨V,hV,hGraph,hEst⟩ := hFinite h hF hR hSupport m hω hκ
  obtain ⟨_,n₀,hn,W,_,hW⟩ :=
    h.cumulativeFrequencyResponse_real_exterior_limit_of_smooth hM hF m hω hκ
  refine ⟨V,n₀,hn,W,hV,hGraph,fun y => ?_⟩
  obtain ⟨hd,hWk,hPolar,_⟩ := hW y
  refine ⟨hd,hWk,?_,?_⟩
  · apply (tendsto_add_atTop_iff_nat n₀).1
    refine hPolar.congr fun k => ?_
    have hGood : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
        8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m (n₀+k) := ⟨hω,hκ,hn k⟩
    simp only [Nat.add_comm k n₀,kerrRealPolarCutoffProfile,dite_eq_left hGood,exteriorPolarProfile]
  intro A hA
  apply le_of_tendsto (hPolar.norm.const_mul (M+Real.exp y))
  exact Eventually.of_forall (fun k => hEst hA (n₀+k) (hn k) y)

end
end ExtremalKerr

