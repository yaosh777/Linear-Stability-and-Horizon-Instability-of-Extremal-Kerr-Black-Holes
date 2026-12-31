import ExtremalKerr.KerrRealDyadicResponse
import ExtremalKerr.Response

/-! Integration of the quantitative real-frequency majorant at both Kerr thresholds. -/

namespace ExtremalKerr
noncomputable section
open Complex Filter MeasureTheory Set Radial.Entire Chart AngularSpectral
open scoped Real Topology
attribute [local instance] positivePeriod

private theorem angular_frequency_factor_le {q T K : ℝ}
    (hq : 1 ≤ q) (hqT : q ≤ T) (hTq : T ≤ K*q) :
    q⁻¹*(1+Real.log (2*q))^(5/2:ℝ) ≤ 5^(5/2:ℝ)*K*freqFactor T := by
  have hq₀ := zero_lt_one.trans_le hq
  have hT₀ := hq₀.trans_le hqT
  have hLog₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hLog_T : 1/2 ≤ Real.log (2+T) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    have h' : (1/2:ℝ) ≤ Real.log 2 := by linarith only [h]
    exact h'.trans (Real.log_le_log (by norm_num) (by linarith))
  have hLog : 1+Real.log (2*q) ≤ 5*Real.log (2+T) := by
    rw [Real.log_mul (by norm_num) hq₀.ne']
    linarith only [hLog₂,hLog_T,Real.log_le_log hq₀ (by linarith : q ≤ 2+T)]
  have hLog₀ : 0 ≤ 1+Real.log (2*q) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hPow := Real.rpow_le_rpow hLog₀ hLog (by norm_num : (0:ℝ) ≤ 5/2)
  rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ Real.log (2+T))] at hPow
  have hInv : q⁻¹ ≤ K*T⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hT₀).mpr
    calc
      _ ≤ q⁻¹*(K*q) := mul_le_mul_of_nonneg_left hTq (inv_nonneg.mpr hq₀.le)
      _ = K := by rw [← mul_left_comm K,inv_mul_cancel₀ hq₀.ne',mul_one]
  exact (mul_le_mul hInv hPow (Real.rpow_nonneg hLog₀ _) ((inv_nonneg.mpr hq₀.le).trans hInv)).trans_eq
    (by rw [freqFactor,div_eq_mul_inv]; ring)

private theorem real_dyadic_threshold_le {M : ℝ} (hM : 0 < M) (m : ℤ) {ω : ℝ}
    (hω : ω ≠ 0) (hc : ω ≠ (m:ℝ)/(2*M)) :
    let s := 2*M^2
    let c := (m:ℝ)/(2*M)
    let K := (1+M/Real.sqrt s)*(1+Real.log (1+(Real.sqrt s)⁻¹))^2
    ((Real.sqrt |ω|)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹)*
      (realFrequencyLog M m ω)^2 ≤ K*threshold |ω| |ω-c| := by
  intro s c K
  let d := |ω|
  let e := |ω-c|
  let u := min d e
  let A := 1+Real.log (1+(Real.sqrt s)⁻¹)
  let D := 1+M/Real.sqrt s
  let w := max 1 u⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := abs_pos.mpr hω
  have he : 0 < e := abs_pos.mpr (sub_ne_zero.mpr hc)
  have hu : 0 < u := lt_min hd he
  have hw : 1 ≤ w := le_max_left _ _
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hRoot : Real.sqrt s*u ≤ Real.sqrt (d*(s*e)) := by
    rw [← Real.sqrt_sq hu.le,← Real.sqrt_mul hs.le]
    apply Real.sqrt_le_sqrt
    calc
      s*u^2 = s*(u*u) := by ring
      _ ≤ s*(d*e) := mul_le_mul_of_nonneg_left
        (mul_le_mul (min_le_left _ _) (min_le_right _ _) hu.le hd.le) hs.le
      _ = _ := by ring
  have hArg : 1+(Real.sqrt (d*(s*e)))⁻¹ ≤ (1+(Real.sqrt s)⁻¹)*w := by
    calc
      _ ≤ 1+(Real.sqrt s*u)⁻¹ := add_le_add le_rfl (inv_anti₀ (by positivity) hRoot)
      _ = 1+(Real.sqrt s)⁻¹*u⁻¹ := by rw [mul_inv]
      _ ≤ w+(Real.sqrt s)⁻¹*w := add_le_add hw
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      _ = _ := by ring
  have hwLog : Real.log w = logPlusInv u := by
    by_cases h : u ≤ 1
    · have hi : 1 ≤ u⁻¹ := by simpa only [one_div] using (one_le_div hu).2 h
      rw [show w = u⁻¹ from max_eq_right hi,Real.log_inv,logPlusInv,
        max_eq_right (neg_nonneg.mpr (Real.log_nonpos hu.le h))]
    · have hi : u⁻¹ ≤ 1 := by simpa only [one_div] using (div_le_one hu).2 (le_of_not_ge h)
      rw [show w = 1 from max_eq_left hi,Real.log_one,logPlusInv,
        max_eq_left (neg_nonpos.mpr (Real.log_nonneg (le_of_not_ge h)))]
  have hSum : logPlusInv u ≤ logPlusInv d+logPlusInv e := by
    rcases le_total d e with hde|hed
    · rw [show u = d from min_eq_left hde]
      exact le_add_of_nonneg_right (le_max_left _ _)
    · rw [show u = e from min_eq_right hed]
      exact le_add_of_nonneg_left (le_max_left _ _)
  have hQL := Real.log_le_log (by positivity : 0 < 1+(Real.sqrt (d*(s*e)))⁻¹) hArg
  rw [Real.log_mul (by positivity) (one_pos.trans_le hw).ne',hwLog] at hQL
  have hQ : realFrequencyLog M m ω ≤ A*(1+logPlusInv d+logPlusInv e) := by
    unfold realFrequencyLog
    rw [realKappa_abs hM m ω]
    change 1+Real.log (1+(Real.sqrt (d*(s*e)))⁻¹) ≤ _
    have hd' : 0 ≤ logPlusInv d := le_max_left _ _
    have he' : 0 ≤ logPlusInv e := le_max_left _ _
    dsimp only [A] at hA ⊢
    nlinarith only [hQL,hSum,mul_nonneg (by linarith only [hA] :
      0 ≤ Real.log (1+(Real.sqrt s)⁻¹)) hd',
      mul_nonneg (by linarith only [hA] : 0 ≤ Real.log (1+(Real.sqrt s)⁻¹)) he']
  have hQ₀ : 0 ≤ realFrequencyLog M m ω := add_nonneg zero_le_one
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hD : (Real.sqrt d)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹ ≤
      D*(d^(-1/2:ℝ)+e^(-1/2:ℝ)) := by
    have hRe (t : ℝ) (ht : 0 ≤ t) : (Real.sqrt t)⁻¹ = t^(-1/2:ℝ) := by
      rw [show (-1/2:ℝ) = -(1/2:ℝ) by norm_num,Real.rpow_neg ht,Real.sqrt_eq_rpow]
    rw [realKappa_abs hM m ω,Real.sqrt_mul hs.le,mul_inv]
    change (Real.sqrt d)⁻¹+M*((Real.sqrt s)⁻¹*(Real.sqrt e)⁻¹) ≤ _
    rw [hRe d hd.le,hRe e he.le]
    dsimp [D]
    simp only [div_eq_mul_inv]
    nlinarith only [Real.rpow_nonneg he.le (-1/2),
      mul_nonneg (mul_nonneg hM.le (inv_nonneg.mpr (Real.sqrt_nonneg s)))
        (Real.rpow_nonneg hd.le (-1/2))]
  change ((Real.sqrt d)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹)*
    (realFrequencyLog M m ω)^2 ≤ K*threshold d e
  exact (mul_le_mul hD (pow_le_pow_left₀ hQ₀ hQ 2) (sq_nonneg _) (by positivity)).trans_eq (by
    unfold threshold
    rw [mul_pow]
    change D*(d^(-1/2:ℝ)+e^(-1/2:ℝ))*(A^2*(1+logPlusInv d+logPlusInv e)^2) =
      (D*A^2)*((d^(-1/2:ℝ)+e^(-1/2:ℝ))*(1+logPlusInv d+logPlusInv e)^2)
    ring)

private theorem real_dyadic_frequency_weight_majorant {M : ℝ} (hM : 0 < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℤ) (ω : ℝ), ω ≠ 0 → ω ≠ (m:ℝ)/(2*M) →
      realDyadicFrequencyWeight M m ω ≤
        K*late m*(bump (scale m) 0 ω + bump (scale m) ((m:ℝ)/(2*M)) ω) := by
  let s := 2*M^2
  let A := (1+M/Real.sqrt s)*(1+Real.log (1+(Real.sqrt s)⁻¹))^2
  let K₀ := 3+(2*M)⁻¹
  let F := 5^(5/2:ℝ)*K₀
  let K := Real.sqrt (π^2+8)*(A*F)*weightCost
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F,K₀]; positivity
  refine ⟨K,mul_nonneg (by dsimp [K,F,K₀,A]; positivity) weightCost_nonneg,?_⟩
  intro m ω hω hc
  let c := (m:ℝ)/(2*M)
  let q := realAngularFrequencyScale m ω
  let T := scale m+|ω|+|c|
  let d := |ω|
  let e := |ω-c|
  have hq : 1 ≤ q := one_le_realAngularFrequencyScale m ω
  have hq₀ := zero_le_one.trans hq
  have hts : scale m ≤ T := by dsimp [T]; linarith [abs_nonneg ω,abs_nonneg c]
  have htω : d ≤ T := by dsimp [T,d]; linarith [one_le_scale m,abs_nonneg c]
  have htc : e ≤ T := by
    have he : e ≤ d+|c| := by dsimp [d,e]; simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ω (-c)
    exact he.trans (by dsimp [T,d]; linarith [one_le_scale m])
  have hqT : q ≤ T := by
    have hS : 0 ≤ scale m+d := by dsimp [d]; positivity [scale_pos m]
    refine (le_of_pow_le_pow_left₀ two_ne_zero hS ?_).trans ?_
    · dsimp [q,realAngularFrequencyScale]
      rw [Real.sq_sqrt (by positivity)]
      dsimp [scale,d]
      nlinarith only [sq_abs (m:ℝ),sq_abs ω,abs_nonneg (m:ℝ),abs_nonneg ω,
        mul_nonneg (abs_nonneg (m:ℝ)) (abs_nonneg ω)]
    · exact le_add_of_nonneg_right (abs_nonneg _)
  have hmq : |(m:ℝ)| ≤ q := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hq₀
    dsimp [q,realAngularFrequencyScale]
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg ω]
  have hωq : d ≤ q := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hq₀
    dsimp [d,q,realAngularFrequencyScale]
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (m:ℝ)]
  have hcq : |c| ≤ (2*M)⁻¹*q := by
    dsimp only [c]
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*M),div_eq_mul_inv,mul_comm |(m:ℝ)|]
    exact mul_le_mul_of_nonneg_left hmq (by positivity)
  have hTq : T ≤ K₀*q := by
    dsimp [T,K₀,scale]
    linarith only [hq,hmq,hωq,hcq]
  have hFq := angular_frequency_factor_le hq hqT hTq
  have hL := real_dyadic_threshold_le hM m hω hc
  have hDq : realDyadicFrequencyWeight M m ω ≤
      (Real.sqrt (π^2+8)*(A*F))*responseWeight m T d e := by
    let D := (Real.sqrt d)⁻¹+M*(Real.sqrt |realKappa M (m:ℝ) ω|)⁻¹
    let Q := realFrequencyLog M m ω
    let H := Real.sqrt ((π^2+8)/scale m)
    change D*(H*(Q^2*(q⁻¹*(1+Real.log (2*q))^(5/2:ℝ)))) ≤ _
    have hθ : D*Q^2 ≤ A*threshold d e := hL
    have hFq' : q⁻¹*(1+Real.log (2*q))^(5/2:ℝ) ≤ F*freqFactor T := hFq
    calc
      _ = H*((D*Q^2)*(q⁻¹*(1+Real.log (2*q))^(5/2:ℝ))) := by ring
      _ ≤ H*((A*threshold d e)*(F*freqFactor T)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        have hLogq : 0 ≤ Real.log (2*q) := Real.log_nonneg (by linarith)
        refine mul_le_mul hθ hFq'
          (mul_nonneg (inv_nonneg.mpr hq₀) (Real.rpow_nonneg (add_nonneg zero_le_one hLogq) _))
          (mul_nonneg hA ?_)
        unfold threshold
        positivity
      _ = _ := by
        dsimp [H,responseWeight]
        rw [Real.sqrt_div (by positivity : 0 ≤ π^2+8)]
        simp only [div_eq_mul_inv]
        ring
  have hResp : responseWeight m T d e ≤
      weightCost * late m * (bump (scale m) 0 ω + bump (scale m) c ω) := by
    have hW := mul_nonneg weightCost_nonneg (late_nonneg m)
    rcases le_total d e with hde|hed
    · refine (one_center m hω hts (by simpa only [sub_zero] using htω)
        (by simp [d]) (by simpa only [sub_zero] using hde)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (bump_nonneg (scale_pos _) _ _)) hW
    · refine (one_center m hc hts htc hed le_rfl).trans ?_
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (bump_nonneg (scale_pos _) _ _)) hW
  exact (hDq.trans (mul_le_mul_of_nonneg_left hResp
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hA hF)))).trans_eq (by dsimp [K,c]; ring)

/-- Both threshold singularities in the quantitative dyadic majorant
are integrable. The frequency mass has the azimuthal weight needed
for summation against a square-summable source budget. -/
theorem realDyadicFrequencyWeight_integral {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, Integrable (realDyadicFrequencyWeight M m) ∧
      (∫ ω, realDyadicFrequencyWeight M m ω) ≤ C*late m := by
  obtain ⟨K,hK,hMajor⟩ := real_dyadic_frequency_weight_majorant hM
  refine ⟨K*(kernelMass+kernelMass),mul_nonneg hK (add_nonneg kernelMass_nonneg kernelMass_nonneg),?_⟩
  intro m
  let c := (m:ℝ)/(2*M)
  let g := fun ω => (K*late m)*(bump (scale m) 0 ω+bump (scale m) c ω)
  have hg : Integrable g :=
    ((bump_integrable (scale_pos m) 0).add (bump_integrable (scale_pos m) c)).const_mul _
  have hW := realDyadicFrequencyWeight_nonneg hM.le m
  have hMeas : Measurable (realDyadicFrequencyWeight M m) := by
    unfold realDyadicFrequencyWeight realAngularFrequencyScale realFrequencyLog realKappa
    fun_prop
  have hle : ∀ᵐ ω : ℝ ∂volume, realDyadicFrequencyWeight M m ω ≤ g ω := by
    filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne c] with ω hω hc
    exact hMajor m ω hω hc
  have hI : Integrable (realDyadicFrequencyWeight M m) := hg.mono' hMeas.aestronglyMeasurable (by
    filter_upwards [hle] with ω hω
    simpa only [Real.norm_of_nonneg (hW ω)] using hω)
  refine ⟨hI,(integral_mono_ae hI hg hle).trans_eq ?_⟩
  dsimp [g]
  rw [integral_const_mul,integral_add (bump_integrable (scale_pos m) 0)
    (bump_integrable (scale_pos m) c),bump_mass (scale_pos m),bump_mass (scale_pos m)]
  ring

/-- Sum the quantitative real frequency masses with the azimuthal source budget. -/
theorem realDyadicFrequencyWeight_weighted_integral {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : ℤ → ℝ} {N : ℝ}, SquareBudget E N →
      Summable (fun m => E m*(∫ ω, realDyadicFrequencyWeight M m ω)) ∧
      (∑' m, E m*(∫ ω, realDyadicFrequencyWeight M m ω)) ≤ C*(l2size late*N) := by
  obtain ⟨C,hC,hMass⟩ := realDyadicFrequencyWeight_integral hM
  refine ⟨C,hC,?_⟩
  intro E N hN
  have hW := realDyadicFrequencyWeight_nonneg hM.le
  have hLE (m : ℤ) : E m*(∫ ω, realDyadicFrequencyWeight M m ω) ≤ C*(late m*E m) :=
    (mul_le_mul_of_nonneg_left (hMass m).2 (hN.2.1 m)).trans_eq (by ring)
  have hPair := weighted_sum late_nonneg late_sq_summable hN
  have hDom := hPair.1.mul_left C
  have hSum := hDom.of_nonneg_of_le
    (fun m => mul_nonneg (hN.2.1 m) (integral_nonneg (hW m))) hLE
  refine ⟨hSum,(hSum.tsum_le_tsum hLE hDom).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hPair.2 hC

/-- The common radial supremum and the norm of one shifted angular action on
the switched source, bounded uniformly in real frequency for each mode. -/
abbrev CauchyEstimates.RealDyadicSourceBudget
    {M R₀ v γ b : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
    (R : ℝ) (budget : ℤ → ℝ) : Prop :=
  ∀ (m : ℤ) (ω : ℝ), ω ≠ 0 → realKappa M (m:ℝ) ω ≠ 0 →
    let U := fun x : ℝ => angularMoment (h.components.continuous 0) b (ω:ℂ) m (M+x)
    let K := 2*(1+M)
    ∃ (A : ℝ) (V : ℝ → AngularCoefficients),
      (∀ x ∈ Icc 0 R, ‖U x‖ ≤ A) ∧ Continuous V ∧
      (∀ x > 0, ∃ d : SphericalDomain m (U x),
        ((1+M^2*ω^2+ω^2:ℝ):ℂ) • U x+sphericalOperator m (U x) d+
          kerrModePotential M m (ω:ℂ) (U x) = V x) ∧
      2*A+K^2*Real.sqrt (Real.log R+4*Real.log K+4)*
        Real.sqrt (∫ x in (0:ℝ)..R, ‖V x‖^2) ≤ budget m

/-- A square-summable budget on the switched source gives an integrated
estimate for the actual full real profiles, uniform in the observation radius. -/
theorem CauchyEstimates.realDyadicProfile_integrable_summable {M : ℝ} (hM : 0 < M) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ {R₀ v γ b R : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
        (h : CauchyEstimates M R₀ v γ b timeCutoff F G H J E)
        (_hF : FrameSmooth M F) (_hR : 1 ≤ R) (_hSupport : R₀+v*b ≤ M+R)
        {budget : ℤ → ℝ} {N : ℝ}, SquareBudget budget N →
      h.RealDyadicSourceBudget R budget →
      let L := fun m => logarithmicFrequencySource M b (h.components.continuous 0) m
      let W := fun (m : ℤ) (n : ℕ) (ω y : ℝ) =>
        (kerrRadialFactor M (m:ℝ) (ω:ℂ) y)⁻¹ • kerrRealPolarCutoffProfile hM m n (L m) y ω
      ∃ P : ℤ → ℝ → ℝ → C(PolarInterval,ℂ),
        (∀ m ω y, Tendsto (fun n => W m n ω y) atTop (𝓝 (P m y ω))) ∧
        (∀ m y ω, (M+Real.exp y)*‖P m y ω‖ ≤ (C*budget m)*realDyadicFrequencyWeight M m ω) ∧
        (∀ m y, Integrable (P m y)) ∧
        ∀ y, Summable (fun m => ∫ ω, ‖P m y ω‖) ∧
          (M+Real.exp y)*(∑' m, ∫ ω, ‖P m y ω‖) ≤ D*N := by
  classical
  obtain ⟨Cr,hCr,hDyadic⟩ := CauchyEstimates.cumulativeFrequencyResponse_real_dyadic_limit hM
  obtain ⟨Cw,hCw,hWeighted⟩ := realDyadicFrequencyWeight_weighted_integral hM
  obtain ⟨_,_,hWeight⟩ := realDyadicFrequencyWeight_integral hM
  refine ⟨Cr,Cr*Cw*l2size late,hCr.le,by unfold l2size; positivity,?_⟩
  intro R₀ v γ b R F G H J E h hF hR hSupport budget N hN hBudget L W
  let radius := fun y => M+Real.exp y
  let weight := realDyadicFrequencyWeight M
  have hRadius (y : ℝ) : 0 < radius y := add_pos hM (Real.exp_pos y)
  have hMass (m : ℤ) : 0 ≤ Cr*budget m := mul_nonneg hCr.le (hN.2.1 m)
  have hW₀ := realDyadicFrequencyWeight_nonneg hM.le
  have hLim (m : ℤ) (ω y : ℝ) : ∃ p : C(PolarInterval,ℂ),
      Tendsto (fun n => W m n ω y) atTop (𝓝 p) ∧ radius y*‖p‖ ≤ (Cr*budget m)*weight m ω := by
    by_cases hc : ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0
    · obtain ⟨A,V,hA,hV,hGraph,hB⟩ := hBudget m ω hc.1 hc.2
      obtain ⟨V',_,_,U,hV',hGraph',hU⟩ := hDyadic h hF hR hSupport m hc.1 hc.2
      obtain ⟨_,_,hP,hEst⟩ := hU y
      refine ⟨exteriorPolarProfile M m (ω:ℂ) y (U y),hP,?_⟩
      have hEq := realFrequency_positive_shifted_moment_eqOn hV' hV hGraph' hGraph
      have hI : (∫ x in (0:ℝ)..R, ‖V' x‖^2) = ∫ x in (0:ℝ)..R, ‖V x‖^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (zero_le_one.trans hR)] at hx
        change ‖V' x‖^2 = ‖V x‖^2
        rw [hEq hx.1]
      have hEst' := hEst hA
      rw [hI] at hEst'
      exact (hEst'.trans (mul_le_mul_of_nonneg_left hB
        (mul_nonneg hCr.le (hW₀ m ω)))).trans_eq (by dsimp only [weight]; ring)
    · have hZ (n : ℕ) : W m n ω y = 0 := by
        have hn : ¬ (ω ≠ 0 ∧ realKappa M (m:ℝ) ω ≠ 0 ∧
            8*‖kerrModePotential M m (ω:ℂ)‖ < midpointMargin m n) :=
          fun hn => hc ⟨hn.1,hn.2.1⟩
        simp only [W,kerrRealPolarCutoffProfile,dite_eq_right hn,smul_zero]
      exact ⟨0,tendsto_const_nhds.congr (fun n => (hZ n).symm),
        by rw [norm_zero,mul_zero]; exact mul_nonneg (hMass m) (hW₀ m ω)⟩
  choose p hP hBound using hLim
  let P := fun m y ω => p m ω y
  have hMajor (m : ℤ) (y ω : ℝ) : ‖P m y ω‖ ≤ (Cr*budget m/radius y)*weight m ω := by
    apply (mul_le_mul_iff_right₀ (hRadius y)).mp
    rw [← mul_assoc (radius y),mul_comm (radius y) (Cr*budget m/radius y),
      div_mul_cancel₀ _ (hRadius y).ne']
    exact hBound m ω y
  have hMeas (m : ℤ) (n : ℕ) (y : ℝ) : AEStronglyMeasurable (fun ω => W m n ω y) := by
    have hRadial : Continuous (fun ω : ℝ => kerrRadialFactor M (m:ℝ) (ω:ℂ) y) := by
      unfold kerrRadialFactor Radial.kappa
      fun_prop
    have hFactor := hRadial.inv₀ (fun _ => Complex.exp_ne_zero _)
    exact hFactor.aestronglyMeasurable.smul (h.realPolarCutoffProfile_aestronglyMeasurable hM m n y)
  have hi (m : ℤ) (y : ℝ) : Integrable (P m y) := by
    have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => hMeas m n y)
      (Eventually.of_forall (fun ω => hP m ω y))
    exact ((hWeight m).1.const_mul _).mono' hm (Eventually.of_forall (hMajor m y))
  refine ⟨P,fun m ω y => hP m ω y,fun m y ω => hBound m ω y,hi,fun y => ?_⟩
  let B := fun m => budget m*(∫ ω, weight m ω)
  obtain ⟨hSummable,hSum⟩ := hWeighted hN
  have hDom (m : ℤ) : (∫ ω, ‖P m y ω‖) ≤ (Cr/radius y)*B m := by
    have hb := integral_mono (hi m y).norm ((hWeight m).1.const_mul _) (hMajor m y)
    rw [integral_const_mul] at hb
    exact hb.trans_eq (by dsimp only [B]; ring)
  have hs := Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    hDom (hSummable.mul_left (Cr/radius y))
  refine ⟨hs,?_⟩
  have hS := hs.tsum_le_tsum hDom (hSummable.mul_left (Cr/radius y))
  rw [tsum_mul_left] at hS
  change radius y*(∑' m, ∫ ω, ‖P m y ω‖) ≤ _
  calc
    _ ≤ radius y*((Cr/radius y)*(∑' m, B m)) := mul_le_mul_of_nonneg_left hS (hRadius y).le
    _ = Cr*(∑' m, B m) := by rw [← mul_assoc,mul_comm (radius y),div_mul_cancel₀ _ (hRadius y).ne']
    _ ≤ Cr*(Cw*(l2size late*N)) := mul_le_mul_of_nonneg_left hSum hCr.le
    _ = _ := by ring

end
end ExtremalKerr

