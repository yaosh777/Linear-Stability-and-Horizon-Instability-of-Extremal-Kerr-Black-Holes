import ExtremalKerr.KerrHighLineIdentity
import ExtremalKerr.KerrVerticalEdges

/-! The high-line integral of the switched Cauchy response and its transfer
to any positive-height line by expanding frequency rectangles. -/

namespace ExtremalKerr
noncomputable section
open Complex Set Filter MeasureTheory AngularSpectral Radial.Entire Chart
open scoped Topology InnerProductSpace
attribute [local instance] positivePeriod

/-- The Boyer–Lindquist Laplace transform of the Cauchy solution paired
against a radial-angular test in logarithmic radius. -/
def kerrLaplaceSpatialPairing {F : Field} (M : ℝ) (hF : Joint F) (χ : ℝ → ℂ)
    (m : ℤ) (ψ : ℝ → AngularCoefficients) (ζ : ℂ) : ℂ :=
  ∫ y, (Real.exp (-y/2):ℂ)*⟪ψ y,kerrLaplaceState M hF χ ζ m y⟫_ℂ

private theorem CauchyEstimates.cumulativeSpatialPairing_aestronglyMeasurable_line
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M)
    {a : ℝ} (ha : 0 < a) (d : ℝ) (m : ℤ) (n : ℕ)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    let L := logarithmicFrequencySource M b (h.components.continuous 0) m
    AEStronglyMeasurable (fun x => oscillate d (ExtremalKerr.line a x) *
      kerrCumulativeSpatialPairing hM m n L ψ (ExtremalKerr.line a x)) volume := by
  let L := logarithmicFrequencySource M b (h.components.continuous 0) m
  let U := {ζ : ℂ | 0 < ζ.im} ∩ {ζ : ℂ | 8*‖kerrModePotential M m ζ‖ < midpointMargin m n}
  let l := ExtremalKerr.line a
  let s := l ⁻¹' U
  let f := fun ζ => oscillate d ζ * kerrCumulativeSpatialPairing hM m n L ψ ζ
  have hPot : Differentiable ℂ (kerrModePotential M m) := kerrAngularPerturbation_hol M _
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt (hPot.continuous.norm.const_mul _) continuous_const)
  have hl : Continuous l := by unfold l ExtremalKerr.line; fun_prop
  have hs : MeasurableSet s := (hU.preimage hl).measurableSet
  have hf : ContinuousOn (f ∘ l) s := by
    have hOsc : Differentiable ℂ (oscillate d) := by unfold oscillate; fun_prop
    exact ((hOsc.differentiableOn.mul (h.cumulativeSpatialPairing_hol hM m n hU
      (fun ζ hζ => hζ) hψ hψc)).continuousOn).comp hl.continuousOn (fun _ hz => hz)
  have hm : AEStronglyMeasurable (s.indicator (f ∘ l)) volume :=
    (aestronglyMeasurable_indicator_iff hs).mpr (hf.aestronglyMeasurable hs)
  have he : s.indicator (f ∘ l) = f ∘ l := by
    funext x
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hζ : 0 < (l x).im := by simpa only [l,line_im] using ha
      have hz (y : ℝ) : kerrCumulativeResponse hM m n (l x) (L (l x)) y = 0 := by
        unfold kerrCumulativeResponse
        exact dite_eq_right (fun hh => hx ⟨hζ,hh.2⟩)
      simp [f,kerrCumulativeSpatialPairing,hz]
  rw [he] at hm
  exact hm

set_option maxHeartbeats 800000 in
private theorem CauchyEstimates.highLine_projectedPairing_bound
    {M R₀ v γ b : ℝ} {χ : ℝ → ℂ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ b χ F G H J E) (hM : 0 < M)
    {a : ℝ} (ha : γ+v+1 ≤ a)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℤ) (n : ℕ) (x : ℝ),
      let ζ := ExtremalKerr.line a x
      8*‖kerrModePotential M m ζ‖ < midpointMargin m n →
      ‖∫ y, (Real.exp (-y/2):ℂ) *
        ⟪ψ y,cumulativeAngularContour m (kerrModePotential M m ζ) n
          (kerrLaplaceState M h.cont χ ζ m y)⟫_ℂ‖ ≤ D := by
  obtain ⟨B,hB,hLap⟩ := h.slices.laplacePolar_estimate h.energy h.cont h.switch
  let r := fun y : ℝ => M+Real.exp y
  let w := fun y => (r y*Real.exp (y/2))/kerrAxisWeight M a y
  let A := fun y => Real.exp (-y/2)*(‖ψ y‖*(2*(w y*(‖continuousPolarToLp‖*B*Real.exp (-r y)))))
  have hw₀ (y : ℝ) : 0 ≤ w y :=
    div_nonneg (by dsimp [r]; positivity) (kerrAxisWeight_pos hM a y).le
  have hAc : Continuous A := by
    unfold A w r kerrAxisWeight
    have hAxis : ∀ y, (M+Real.exp y)*Real.exp (-(2*M*a)*y+2*M^2*a*Real.exp (-y)) ≠ 0 :=
      fun y => (kerrAxisWeight_pos hM a y).ne'
    have hψn := hψ.norm
    fun_prop (disch := exact hAxis _)
  have hAi : Integrable A := by
    apply hAc.integrable_of_hasCompactSupport
    apply hψc.mono
    intro y hy h0
    exact hy (by simp [A,h0])
  have hA₀ (y : ℝ) : 0 ≤ A y := by
    have hy := hw₀ y
    dsimp only [A]
    positivity
  refine ⟨∫ y, A y,integral_nonneg hA₀,?_⟩
  intro m n x
  dsimp only
  intro hGap
  let ζ := ExtremalKerr.line a x
  let P := cumulativeAngularContour m (kerrModePotential M m ζ) n
  have hb (y : ℝ) : ‖kerrLaplaceState M h.cont χ ζ m y‖ ≤
      w y*(‖continuousPolarToLp‖*B*Real.exp (-r y)) := by
    have hw := kerrRadialFactor_weighted_norm hM (m:ℝ) ζ y
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (kerrAxisWeight_pos hM _ _).le,
      show ζ.im = a from line_im _ _] at hw
    have he : ‖kerrRadialFactor M (m:ℝ) ζ y‖ = w y := by
      exact (eq_div_iff (kerrAxisWeight_pos hM a y).ne').mpr (by rw [mul_comm]; exact hw)
    have hr : M < r y := lt_add_of_pos_right _ (Real.exp_pos _)
    have hPolar := (hLap ζ (by simpa only [ζ,line_im] using ha) m).2 (r y) hr
    have hAng : ‖laplaceAngularCoefficients h.cont χ ζ m (r y)‖ ≤
        ‖continuousPolarToLp‖*B*Real.exp (-r y) := by
      rw [laplaceAngularCoefficients,(polarFourier m).norm_map,mul_assoc]
      exact (continuousPolarToLp.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hPolar.2 (norm_nonneg _))
    rw [kerrLaplaceState,norm_smul,he]
    exact mul_le_mul_of_nonneg_left hAng (hw₀ y)
  change ‖∫ y, (Real.exp (-y/2):ℂ)*⟪ψ y,P (kerrLaplaceState M h.cont χ ζ m y)⟫_ℂ‖ ≤ _
  apply norm_integral_le_of_norm_le hAi
  refine Eventually.of_forall fun y => ?_
  have hp := P.le_of_opNorm_le (cumulativeAngularContour_norm_le m _ n hGap)
    (kerrLaplaceState M h.cont χ ζ m y)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left (hb y) (by norm_num)))
      (norm_nonneg _))) (Real.exp_pos _).le

set_option maxHeartbeats 900000 in
/-- Above a fixed height the phase-weighted Laplace pairing is integrable.
Every exhaustion of that horizontal line with angular cutoffs tending to
infinity converges to its integral. -/
theorem CauchyEstimates.highLine_spatialPairing_horizontal_limit
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M) (hF : FrameSmooth M F)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∃ σ : ℝ, 0 ≤ σ ∧ γ+v+1 ≤ σ ∧ ∀ (a d : ℝ), σ < a → ∀ (m : ℤ) (N : ℝ → ℕ),
      Tendsto N atTop atTop →
      let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
      let f := fun x => oscillate d (ExtremalKerr.line a x) *
        kerrLaplaceSpatialPairing M h.cont timeCutoff m ψ (ExtremalKerr.line a x)
      Integrable f ∧
        Tendsto (fun R => ∫ x in -R..R, oscillate d (ExtremalKerr.line a x) *
          kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line a x))
          atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨s,hs,hId⟩ := h.highLine_projectedResponse_eq hM
  obtain ⟨t,_,hPt⟩ := h.highLine_spatialPairing_tendsto hM hψ hψc
  let σ := max s (max t (γ+v+1))
  have hsσ : s ≤ σ := le_max_left _ _
  have htσ : t ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
  have hgσ : γ+v+1 ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨σ,hs.trans hsσ,hgσ,fun a d ha m N hN => ?_⟩
  have ha₀ : 0 < a := (hs.trans hsσ).trans_lt ha
  obtain ⟨D,hD,hCentral⟩ := h.highLine_projectedPairing_bound hM (hgσ.trans ha.le) hψ hψc
  obtain ⟨C,hC,hStrip⟩ := h.cumulativeSpatialPairing_strip_bound hM hF a 2 0 hψ hψc
  let S := max 1 (2*|(m:ℝ)| / M)
  let l := ExtremalKerr.line a
  let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
  let W := fun n x => kerrCumulativeSpatialPairing hM m n L ψ (l x)
  let u := fun n x => oscillate d (l x) * W n x
  let f := fun x => oscillate d (l x) * kerrLaplaceSpatialPairing M h.cont timeCutoff m ψ (l x)
  let U := fun R => (Ioc (-R) R).indicator (u (N R))
  let Q := fun x : ℝ => Real.exp (d*a) * (C/a+D*(1+S^2)) * (1+x^2)⁻¹
  have hQi : Integrable Q := integrable_inv_one_add_sq.const_mul _
  have hQ₀ (x : ℝ) : 0 ≤ Q x := by dsimp only [Q]; positivity
  have hMeas (R : ℝ) : AEStronglyMeasurable (U R) volume :=
    (h.cumulativeSpatialPairing_aestronglyMeasurable_line hM ha₀ d m (N R) hψ hψc).indicator
      measurableSet_Ioc
  have hZero (n : ℕ) (x : ℝ)
      (hb : ¬8*‖kerrModePotential M m (l x)‖ < midpointMargin m n) : W n x = 0 := by
    have hout (y : ℝ) : kerrCumulativeResponse hM m n (l x) (L (l x)) y = 0 := by
      unfold kerrCumulativeResponse
      exact dite_eq_right (fun hy => hb hy.2)
    simp [W,kerrCumulativeSpatialPairing,hout]
  have hTail (n : ℕ) (x : ℝ) (hx : S ≤ |x|) : ‖W n x‖ ≤ (C/a) / (1+x^2) := by
    have hx₁ : 1 ≤ |x| := (le_max_left _ _).trans hx
    have hx₀ : 0 < |x| := zero_lt_one.trans_le hx₁
    have hxM : 2*|(m:ℝ)| ≤ M*|x| := by
      rw [mul_comm M]
      exact (div_le_iff₀ hM).mp ((le_max_right _ _).trans hx)
    let ζ := l x
    by_cases hGap : 8*‖kerrModePotential M m ζ‖ < midpointMargin m n
    · obtain ⟨_,hA⟩ := hStrip m n (by simpa only [ζ,l,line_im] using ha₀)
        (by simp [ζ,l]) (by simpa only [ζ,l,line_re] using abs_pos.mp hx₀)
        (by simpa only [ζ,l,line_re] using hxM) hGap
      let g := fun y => (Real.exp (-y/2):ℂ)*⟪ψ y,kerrCumulativeResponse hM m n ζ (L ζ) y⟫_ℂ
      have hB : a*|x| * (∫ y, ‖g y‖) ≤ C/(1+|x|)^2 := by
        simpa only [ζ,l,line_re,line_im,pow_zero,mul_one] using hA
      have hI : ‖W n x‖ ≤ ∫ y, ‖g y‖ := norm_integral_le_integral_norm g
      have hE : ‖W n x‖*a ≤ C/(1+|x|)^2 := calc
        _ ≤ (a*|x|)*‖W n x‖ := by
          rw [mul_comm (‖W n x‖) a]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha₀.le hx₁) (norm_nonneg _)
        _ ≤ _ := (mul_le_mul_of_nonneg_left hI (mul_nonneg ha₀.le hx₀.le)).trans hB
      have hSq : 1+x^2 ≤ (1+|x|)^2 := by nlinarith [sq_abs x,abs_nonneg x]
      calc
        _ ≤ (C/(1+|x|)^2)/a := (le_div_iff₀ ha₀).mpr hE
        _ = (C/a)/(1+|x|)^2 := div_right_comm _ _ _
        _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg hC ha₀.le) (by positivity) hSq
    · rw [hZero n x hGap,norm_zero]
      positivity
  have hDom : ∀ᶠ R in atTop, ∀ x, ‖U R x‖ ≤ Q x := by
    filter_upwards [hN.eventually (hId (|a|+S+1) m)] with R hR x
    by_cases hx : x ∈ Ioc (-R) R
    · change ‖(Ioc (-R) R).indicator (u (N R)) x‖ ≤ _
      rw [indicator_of_mem hx]
      change ‖oscillate d (l x)*W (N R) x‖ ≤ _
      rw [norm_mul,oscillate_norm]
      change Real.exp (d*a)*‖W (N R) x‖ ≤ (Real.exp (d*a)*(C/a+D*(1+S^2)))*(1+x^2)⁻¹
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [← div_eq_mul_inv]
      by_cases hh : S ≤ |x|
      · exact (hTail (N R) x hh).trans
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
      · have h₂ : |x| ≤ S := le_of_lt (not_le.mp hh)
        have hArg : ‖l x‖ < |a|+S+1 := by
          have hTri := norm_add_le (x:ℂ) ((a:ℂ)*I)
          have hh' : ‖l x‖ ≤ |x|+|a| := by
            simpa [l,ExtremalKerr.line,Complex.norm_real,Real.norm_eq_abs] using hTri
          linarith
        have hB : ‖W (N R) x‖ ≤ D := by
          by_cases hb : 8*‖kerrModePotential M m (l x)‖ < midpointMargin m (N R)
          · have him : s < (l x).im := by simpa only [l,line_im] using hsσ.trans_lt ha
            calc
              _ = ‖∫ y, (Real.exp (-y/2):ℂ)*⟪ψ y,
                  cumulativeAngularContour m (kerrModePotential M m (l x)) (N R)
                    (kerrLaplaceState M h.cont timeCutoff (l x) m y)⟫_ℂ‖ := by
                apply congrArg norm
                apply integral_congr_ae
                exact Eventually.of_forall fun y => congrArg
                  (fun u : AngularCoefficients => (Real.exp (-y/2):ℂ)*⟪ψ y,u⟫_ℂ)
                  (hR (l x) him hArg y).symm
              _ ≤ D := hCentral m (N R) x hb
          · rw [hZero _ _ hb,norm_zero]; exact hD
        have hs₂ : x^2 ≤ S^2 := by
          rw [← sq_abs x]
          exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
        apply hB.trans ((le_div_iff₀ (by positivity : 0 < 1+x^2)).mpr _)
        exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs₂) hD).trans
          (le_add_of_nonneg_left (div_nonneg hC ha₀.le))
    · change ‖(Ioc (-R) R).indicator (u (N R)) x‖ ≤ _
      rw [indicator_of_notMem hx,norm_zero]
      exact hQ₀ x
  have ht (x : ℝ) : Tendsto (fun R => U R x) atTop (𝓝 (f x)) := by
    have hζ : t < (l x).im := by simpa only [l,line_im] using htσ.trans_lt ha
    have hh : Tendsto (fun n => W n x) atTop
        (𝓝 (kerrLaplaceSpatialPairing M h.cont timeCutoff m ψ (l x))) :=
      hPt m (l x) hζ
    apply ((hh.comp hN).const_mul (oscillate d (l x))).congr'
    filter_upwards [eventually_gt_atTop (|x|+1)] with R hR
    have hx : x ∈ Ioc (-R) R := ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
    exact (indicator_of_mem hx (u (N R))).symm
  have hFi : Integrable f := by
    apply hQi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hMeas (Eventually.of_forall ht))
    exact Eventually.of_forall fun x => le_of_tendsto (ht x).norm (hDom.mono fun _ hR => hR x)
  refine ⟨hFi,?_⟩
  apply (tendsto_integral_filter_of_dominated_convergence Q (Eventually.of_forall hMeas)
    (hDom.mono fun _ hR => Eventually.of_forall hR) hQi (Eventually.of_forall ht)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  exact integral_indicator measurableSet_Ioc

/-- Any pair of positive heights admits common cutoffs with the ranks
tending to infinity as the frequency rectangles expand. -/
theorem exists_exhausting_rectangle_cutoffs (M : ℝ) (m : ℤ) (a b : ℝ) :
    ∃ N : ℝ → ℕ, Tendsto N atTop atTop ∧
      ∀ R : ℝ, ∀ ζ ∈ Complex.reProdIm (uIcc (-R) R) (uIcc a b),
        8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R) := by
  choose N hN hGap using fun R : ℝ => exists_admissible_rectangle_cutoff M m R a b ⌈R⌉₊
  refine ⟨N,tendsto_atTop.mpr fun n => ?_,hGap⟩
  filter_upwards [eventually_ge_atTop (n:ℝ)] with R hR
  have hn : n ≤ ⌈R⌉₊ := by exact_mod_cast hR.trans (Nat.le_ceil R)
  exact hn.trans (hN R)

/-- The integral identified on a high horizontal line is the limit of
the finite Green integrals along any positive-height line, using a common
angular cutoff on each expanding rectangle. -/
theorem CauchyEstimates.positiveLine_spatialPairing_horizontal_limit
    {M R₀ v γ : ℝ} {F G H : Field} {J : Fin 7 → Field} {E : ℝ → ℝ}
    (h : CauchyEstimates M R₀ v γ 2 timeCutoff F G H J E) (hM : 0 < M) (hF : FrameSmooth M F)
    {ψ : ℝ → AngularCoefficients} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∃ σ : ℝ, 0 ≤ σ ∧ γ+v+1 ≤ σ ∧
      ∀ {a b : ℝ}, 0 < a → σ < b → ∀ (d : ℝ) (m : ℤ) (N : ℝ → ℕ),
        Tendsto N atTop atTop →
        (∀ᶠ R : ℝ in atTop, ∀ ζ ∈ Complex.reProdIm (uIcc (-R) R) (uIcc a b),
          8*‖kerrModePotential M m ζ‖ < midpointMargin m (N R)) →
        let L := logarithmicFrequencySource M 2 (h.components.continuous 0) m
        let f := fun x => oscillate d (ExtremalKerr.line b x) *
          kerrLaplaceSpatialPairing M h.cont timeCutoff m ψ (ExtremalKerr.line b x)
        Integrable f ∧ Tendsto (fun R => ∫ x in -R..R, oscillate d (ExtremalKerr.line a x) *
          kerrCumulativeSpatialPairing hM m (N R) L ψ (ExtremalKerr.line a x))
          atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨σ,hσ,hg,hTop⟩ := h.highLine_spatialPairing_horizontal_limit hM hF hψ hψc
  refine ⟨σ,hσ,hg,?_⟩
  intro a b ha hb d m N hN hGap
  obtain ⟨hi,hLim⟩ := hTop b d hb m N hN
  have hMove := h.cumulativeSpatialPairing_horizontal_difference hM hF ha
    (hσ.trans_lt hb) d m N hψ hψc hGap
  refine ⟨hi,?_⟩
  simpa only [sub_add_cancel,zero_add] using hMove.add hLim

end
end ExtremalKerr

