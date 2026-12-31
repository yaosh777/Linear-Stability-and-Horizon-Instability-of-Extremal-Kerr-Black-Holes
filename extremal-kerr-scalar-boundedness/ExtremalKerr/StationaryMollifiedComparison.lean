import ExtremalKerr.StationaryMollifiedConsistency
import ExtremalKerr.StationaryMollifiedForcedEnergy
import ExtremalKerr.StationaryMollifiedJetTimeEnergy

/-! Quantitative comparison of trajectories at two smoothing scales. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction Pointwise

variable {E B I ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype B] [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
private theorem spatialJetSquares_zero (d : B → E) (u : E → ι → ℝ) (x : E) :
    spatialJetSquares d 0 u x = ∑ i, (u x i)^2 := by
  let oneWord : BoundedWords B 0 := ⟨[],Nat.le_refl _⟩
  have hUniv : (Finset.univ : Finset (BoundedWords B 0)) = {oneWord} := by
    ext w
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Subtype.ext (List.length_eq_zero_iff.mp (Nat.le_zero.mp w.2))
  rw [spatialJetSquares,hUniv,Finset.sum_singleton]
  rfl

/-- On every finite slab, smooth regularized trajectories with the same
initial data differ in squared mass norm by at most a multiple of
the sum of the squared kernel radii. The coefficient depends on the
two-derivative energy of the common initial data. -/
theorem ConstantOutside.mollifiedEvolution_compare
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (b : Module.Basis I ℝ E) (e : I → B) (he : ∀ a, d (e a) = b a)
    (a : J → B) (ha : ∀ j, d (a j) = c.direction j) :
    ∃ A B₀ C : ℝ, 0 ≤ A ∧ 0 ≤ B₀ ∧ 0 ≤ C ∧
      ∀ {k l : E → ℝ} (hk : ContDiff ℝ ∞ k) (hl : ContDiff ℝ ∞ l)
        (hkc : HasCompactSupport k) (hlc : HasCompactSupport l),
        (∀ x, k (-x) = k x) → (∀ x, l (-x) = l x) →
        (∀ x, 0 ≤ k x) → (∀ x, 0 ≤ l x) →
        (∫ x, k x ∂μ) = 1 → (∫ x, l x ∂μ) = 1 →
        ∀ {ε η : ℝ}, 0 ≤ ε → 0 ≤ η →
          tsupport k ⊆ Metric.closedBall 0 ε → tsupport l ⊆ Metric.closedBall 0 η →
        ∀ {T : ℝ}, 0 ≤ T → ∀ {u v : ℝ → ι → E →ᵇ ℝ},
          u 0 = v 0 →
          (∀ t, HasDerivAt u (c.mollifiedGenerator μ hk hkc hS hc (u t)) t) →
          (∀ t, HasDerivAt v (c.mollifiedGenerator μ hl hlc hS hc (v t)) t) →
          (∀ t i, ContDiff ℝ ∞ (v t i : E → ℝ)) →
          ∀ {Q : Set E}, IsCompact Q → (∀ t x, x ∉ Q → ∀ i, u t i x = 0 ∧ v t i x = 0) →
            ∀ t ∈ Icc 0 T,
              (∫ x, c.massDensity (fun y i => u t i y-v t i y) x ∂μ) ≤
                (Real.exp (A*t))*(C*(ε^2+η^2)*Real.exp (B₀*T)*
                  c.spatialJetMass μ d 2 (fun y i => v 0 i y)*t) := by
  obtain ⟨A,hA,hForced⟩ := hc.mollifiedEvolution_forcedEnergy μ c hS
  obtain ⟨B₀,hB₀,hEnergy⟩ := hc.mollifiedEvolution_jetEnergy μ c hS d a ha 2
  obtain ⟨C,hC,hCons⟩ := hc.mollifiedGenerator_massConsistency μ c hS d b e he a ha 0
  obtain ⟨D,hD,hMass⟩ := hc.spatialJetSquares_le_mass (B := B) c hS
  have hD' : 0 ≤ D := zero_le_one.trans hD
  refine ⟨A,B₀,2*C*D,hA,hB₀,by positivity,?_⟩
  intro k l hk hl hkc hlc hke hle hk₀ hl₀ hk₁ hl₁ ε η hε hη hkr hlr T hT u v hSame hu hv hSmooth Q hQ hQ₀ t ht
  let G := c.mollifiedGenerator μ hk hkc hS hc
  let L := c.mollifiedGenerator μ hl hlc hS hc
  let F (s : ℝ) (x : E) :=
    c.mass x *ᵥ (fun i => G (v s) i x) - c.mass x *ᵥ (fun i => L (v s) i x)
  let w (s : ℝ) := u s-v s
  let dw (s : ℝ) := G (u s)-L (v s)
  let M := c.spatialJetMass μ d 2 (fun y i => v 0 i y)
  let R := 2*C*D*(ε^2+η^2)*Real.exp (B₀*T)*M
  have huC : Continuous u := (show Differentiable ℝ u from fun s => (hu s).differentiableAt).continuous
  have hvC : Continuous v := (show Differentiable ℝ v from fun s => (hv s).differentiableAt).continuous
  have hdw : Continuous dw := (G.continuous.comp huC).sub (L.continuous.comp hvC)
  have hw (s : ℝ) : HasDerivAt w (dw s) s := (hu s).sub (hv s)
  have hkL : (∫ x, ‖k x‖ ∂μ) ≤ 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg (hk₀ _)] using hk₁.le
  have hlL : (∫ x, ‖l x‖ ∂μ) ≤ 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg (hl₀ _)] using hl₁.le
  have hvc (s : ℝ) (j : ι) : HasCompactSupport (v s j : E → ℝ) :=
    hQ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra fun hn =>
      hx ((hQ₀ s x hn j).2)) hQ.isClosed)
  have hM : 0 ≤ M := by
    unfold M spatialJetMass
    refine Finset.sum_nonneg fun w _ => integral_nonneg fun x => ?_
    let f := fun i => iterDirectional d w.1 (fun y => v 0 i y) x
    change 0 ≤ matrixPair (c.mass x) f f
    by_cases hz : f = 0
    · simp [hz,matrixPair]
    · exact (c.mass_pos x f hz).le
  have hR : 0 ≤ R := by positivity
  have hSupp (s : ℝ) (x : E) (hx : x ∉ Q) (j : ι) : w s j x = 0 := by
    change u s j x-v s j x = 0
    rw [(hQ₀ s x hx j).1,(hQ₀ s x hx j).2,sub_zero]
  have hE (s : ℝ) (_ : s ∈ Icc 0 T) (x : E) :
      c.mass x *ᵥ (fun i => dw s i x) = c.mass x *ᵥ (fun i => G (w s) i x)+F s x := by
    unfold w dw F
    rw [map_sub]
    change c.mass x *ᵥ ((fun i => G (u s) i x) - fun i => L (v s) i x) =
      c.mass x *ᵥ ((fun i => G (u s) i x) - fun i => G (v s) i x) +
        (c.mass x *ᵥ (fun i => G (v s) i x)-c.mass x *ᵥ (fun i => L (v s) i x))
    simp only [Matrix.mulVec_sub]
    abel
  have hF (s : ℝ) (hs : s ∈ Icc 0 T) :
      Integrable (fun x => ∑ i, (F s x i)^2) μ ∧
      (∫ x, ∑ i, (F s x i)^2 ∂μ) ≤ R := by
    let U (y : E) (i : ι) := v s i y
    let P := c.unitMassSystem.normalizedSpatialAction U
    let δ (G₀ : (ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ)) (x : E) (i : ι) :=
      (c.mass x *ᵥ (fun j => G₀ (v s) j x)) i-P x i
    have hS₀ (x : E) (hx : x ∉ S) (i : ι) : P x i = 0 := by
      simp [P,unitMassSystem_normalizedSpatialAction,hc.flux_eq_zero _ x hx,hc.lower_eq_zero x hx]
    have hP (i : ι) : Continuous (fun x => P x i) := by
      simp only [P,unitMassSystem_normalizedSpatialAction]
      exact (continuous_finsetSum _ fun j _ => (c.lower_smooth i j).continuous.mul (v s j).continuous).sub
        (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ =>
          (c.flux_smooth a i j).continuous.mul (directional_continuous (hSmooth s j) (c.direction a)))
    have hδ (k₀ : E → ℝ) (hk₀s : ContDiff ℝ ∞ k₀) (hk₀c : HasCompactSupport k₀) (i : ι) :
        Integrable (fun x => (δ (c.mollifiedGenerator μ hk₀s hk₀c hS hc) x i)^2) μ := by
      let W := c.mollifiedGenerator μ hk₀s hk₀c hS hc (v s)
      have hδc : Continuous (fun x => δ (c.mollifiedGenerator μ hk₀s hk₀c hS hc) x i) :=
        (continuous_finsetSum _ fun j _ => (c.mass_smooth i j).continuous.mul (W j).continuous).sub (hP i)
      have hK : IsCompact (S ∪ (S + tsupport k₀)) := hS.union (hS.add hk₀c)
      have hsupp : HasCompactSupport (fun x => δ (c.mollifiedGenerator μ hk₀s hk₀c hS hc) x i) :=
        hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra fun hn =>
          hx (by
            have hz (j : ι) : W j x = 0 :=
              c.mollifiedGenerator_zero_outside μ hk₀s hk₀c hS hc (v s) x (fun hr => hn (Or.inr hr)) j
            change (c.mass x *ᵥ (fun j => W j x)) i-P x i = 0
            rw [hS₀ x (fun hr => hn (Or.inl hr)) i]
            simp [Matrix.mulVec,dotProduct,hz])) hK.isClosed)
      exact (hδc.pow 2).integrable_of_hasCompactSupport (by
        simpa only [pow_two,Pi.mul_apply] using hsupp.mul_right
          (f' := fun x => δ (c.mollifiedGenerator μ hk₀s hk₀c hS hc) x i))
    have hδk : Integrable (fun x => ∑ i, (δ G x i)^2) μ :=
      integrable_finsetSum _ fun i _ => hδ k hk hkc i
    have hδl : Integrable (fun x => ∑ i, (δ L x i)^2) μ :=
      integrable_finsetSum _ fun i _ => hδ l hl hlc i
    have hF₀ (x : E) (i : ι) : F s x i = δ G x i-δ L x i := by
      simp only [F,δ,Pi.sub_apply]
      ring
    have hPt (x : E) :
        (∑ i, (F s x i)^2) ≤ 2*((∑ i, (δ G x i)^2)+∑ i, (δ L x i)^2) := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [hF₀ x i]
        nlinarith only [sq_nonneg (δ G x i+δ L x i)]
    have hFi : Integrable (fun x => ∑ i, (F s x i)^2) μ := by
      have hc' : Continuous (fun x => ∑ i, (F s x i)^2) := by
        simp only [F,Pi.sub_apply]
        exact continuous_finsetSum _ fun i _ => ((continuous_finsetSum _ fun j _ =>
          (c.mass_smooth i j).continuous.mul (G (v s) j).continuous).sub
          (continuous_finsetSum _ fun j _ => (c.mass_smooth i j).continuous.mul (L (v s) j).continuous)).pow 2
      exact ((hδk.add hδl).const_mul 2).mono' hc'.aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact hPt x)
    refine ⟨hFi,?_⟩
    have h1 := hCons hk hkc hk₀ hk₁ hε hkr (v s) (hSmooth s) (hvc s)
    have h2 := hCons hl hlc hl₀ hl₁ hη hlr (v s) (hSmooth s) (hvc s)
    change (∫ x, spatialJetSquares d 0 (δ G) x ∂μ) ≤ _ at h1
    change (∫ x, spatialJetSquares d 0 (δ L) x ∂μ) ≤ _ at h2
    simp_rw [spatialJetSquares_zero] at h1 h2
    have hA' := integral_mono hFi ((hδk.add hδl).const_mul 2) hPt
    change (∫ x, ∑ i, (F s x i)^2 ∂μ) ≤ ∫ x, 2*((∑ i, (δ G x i)^2)+∑ i, (δ L x i)^2) ∂μ at hA'
    have hAdd : (∫ x, ((∑ i, (δ G x i)^2)+∑ i, (δ L x i)^2) ∂μ) =
        (∫ x, ∑ i, (δ G x i)^2 ∂μ)+(∫ x, ∑ i, (δ L x i)^2 ∂μ) := integral_add hδk hδl
    rw [integral_const_mul 2,hAdd] at hA'
    have hVspace := hMass d 2 U
    have hInt (j : BoundedWords B 2) : Integrable (c.massDensity
        (fun y i => iterDirectional d j.1 (fun z => U z i) y)) μ := by
      unfold massDensity matrixPair
      let Z (y : E) (i : ι) := iterDirectional d j.1 (fun z => U z i) y
      have hz (i : ι) := (iterDirectional_smooth d j.1 (hSmooth s i)).continuous
      have hzc (i : ι) := iterDirectional_hasCompactSupport d j.1 (hvc s i)
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (((hz i).mul (c.mass_smooth i k).continuous).mul (hz k)).integrable_of_hasCompactSupport
          (hzc i).mul_right.mul_right
    have hInt' := integrable_finsetSum Finset.univ fun j _ => hInt j
    have hLower := integral_mono (integrable_spatialJetSquares μ d 2 U (hSmooth s) (hvc s))
      (hInt'.const_mul D) hVspace
    rw [integral_const_mul D,integral_finsetSum _ (fun j _ => hInt j)] at hLower
    have hEn := hEnergy hl hlc hle hlL hv hSmooth hQ (fun t x hx i => (hQ₀ t x hx i).2) s hs.1
    have hEn' : c.spatialJetMass μ d 2 U ≤ Real.exp (B₀*T)*M :=
      hEn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hB₀)) hM)
    have hBound : (∫ x, spatialJetSquares d 2 U x ∂μ) ≤ D*(Real.exp (B₀*T)*M) :=
      hLower.trans (mul_le_mul_of_nonneg_left hEn' hD')
    have hC₁ := h1.trans (mul_le_mul_of_nonneg_left hBound (mul_nonneg hC (sq_nonneg ε)))
    have hC₂ := h2.trans (mul_le_mul_of_nonneg_left hBound (mul_nonneg hC (sq_nonneg η)))
    exact (hA'.trans (mul_le_mul_of_nonneg_left (add_le_add hC₁ hC₂) (by norm_num))).trans_eq (by unfold R; ring)
  have hFinal := hForced hk hkc hke hkL hT hw hdw hQ hSupp hR hE hF t ht
  have hZero : (∫ x, c.massDensity (fun y i => w 0 i y) x ∂μ) = 0 := by
    simp [w,hSame,massDensity,matrixPair]
  rw [hZero,zero_add] at hFinal
  exact hFinal

/-- A sequence of regularized trajectories with shrinking kernel radii,
one common spatial support, and a uniform Cauchy estimate in mass
energy on every finite slab. -/
theorem ConstantOutside.exists_mollifiedSequence_massCauchy
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (d : B → E) (b : Module.Basis I ℝ E) (e : I → B) (he : ∀ a, d (e a) = b a)
    (a : J → B) (ha : ∀ j, d (a j) = c.direction j)
    (u₀ : ι → E →ᵇ ℝ) (hu₀ : ∀ i, ContDiff ℝ ∞ (u₀ i : E → ℝ))
    {K : Set E} (hK : IsCompact K) (hK₀ : ∀ x ∉ K, ∀ i, u₀ i x = 0) :
    let r (n : ℕ) := ((n : ℝ)+1)⁻¹
    let Q := K ∪ (S + Metric.closedBall 0 1)
    ∃ (k : ℕ → E → ℝ) (hk : ∀ n, ContDiff ℝ ∞ (k n))
      (hkc : ∀ n, HasCompactSupport (k n)) (u : ℕ → ℝ → ι → E →ᵇ ℝ),
      (∀ n, tsupport (k n) = Metric.closedBall 0 (r n) ∧
        (∀ x, k n (-x) = k n x) ∧ (∀ x, 0 ≤ k n x) ∧ (∫ x, k n x ∂μ) = 1) ∧
      (∀ n, u n 0 = u₀ ∧
        (∀ t, HasDerivAt (u n) (c.mollifiedGenerator μ (hk n) (hkc n) hS hc (u n t)) t) ∧
        (∀ t i, ContDiff ℝ ∞ (u n t i : E → ℝ))) ∧
      IsCompact Q ∧ (∀ n t x, x ∉ Q → ∀ i, u n t i x = 0) ∧
      ∀ T ≥ 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ m n t, t ∈ Icc 0 T →
        (∫ x, c.massDensity (fun y i => u m t i y-u n t i y) x ∂μ) ≤ A*((r m)^2+(r n)^2) := by
  let r (n : ℕ) := ((n : ℝ)+1)⁻¹
  let Q := K ∪ (S + Metric.closedBall 0 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr' (n : ℕ) : r n ≤ 1 := inv_le_one_of_one_le₀ (by exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  choose k hk hkc hkr heven hnon hnorm using fun n => exists_even_mollifier μ (r n) (hr n)
  have hnorm' (n : ℕ) : (∫ x, k n x ∂μ) = 1 := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hnon n _)] using hnorm n
  choose u hu₁ hdu using fun n => c.exists_mollifiedEvolution μ (hk n) (hkc n) hS hc u₀
  have hSmooth (n : ℕ) : ∀ t i, ContDiff ℝ ∞ (u n t i : E → ℝ) := by
    obtain ⟨_,_,h,_⟩ := c.mollifiedEvolution_smooth_support μ (hk n) (hkc n) hS hc (hdu n) hK
      (by simpa only [hu₁ n] using hK₀) (by simpa only [hu₁ n] using hu₀)
    exact h
  have hQ : IsCompact Q := hK.union (hS.add (isCompact_closedBall (0 : E) 1))
  have hQ₀ (n : ℕ) (t : ℝ) (x : E) (hx : x ∉ Q) (i : ι) : u n t i x = 0 := by
    have hsub : S + tsupport (k n) ⊆ S + Metric.closedBall 0 1 :=
      add_subset_add Subset.rfl (by rw [hkr n]; exact Metric.closedBall_subset_closedBall (hr' n))
    apply c.mollifiedEvolution_zero_outside μ hS hc (hk n) (hkc n) (hdu n)
      (by simpa only [hu₁ n] using hK₀) t x _ i
    exact fun h => hx (h.elim Or.inl fun h' => Or.inr (hsub h'))
  refine ⟨k,hk,hkc,u,fun n => ⟨hkr n,heven n,hnon n,hnorm' n⟩,
    fun n => ⟨hu₁ n,hdu n,hSmooth n⟩,hQ,hQ₀,?_⟩
  obtain ⟨A,B₀,C,hA,hB₀,hC,hCmp⟩ := hc.mollifiedEvolution_compare μ c hS d b e he a ha
  let M := c.spatialJetMass μ d 2 (fun y i => u₀ i y)
  have hM : 0 ≤ M := by
    unfold M spatialJetMass
    refine Finset.sum_nonneg fun w _ => integral_nonneg fun x => ?_
    let f := fun i => iterDirectional d w.1 (fun y => u₀ i y) x
    change 0 ≤ matrixPair (c.mass x) f f
    by_cases hz : f = 0
    · simp [hz,matrixPair]
    · exact (c.mass_pos x f hz).le
  intro T hT
  let H := Real.exp (A*T)*C*Real.exp (B₀*T)*M*T
  refine ⟨H,by positivity,?_⟩
  intro m n t ht
  have h := hCmp (hk m) (hk n) (hkc m) (hkc n) (heven m) (heven n) (hnon m) (hnon n) (hnorm' m) (hnorm' n)
    (hr m).le (hr n).le (hkr m).le (hkr n).le hT ((hu₁ m).trans (hu₁ n).symm)
    (hdu m) (hdu n) (hSmooth n) hQ (fun t x hx i => ⟨hQ₀ m t x hx i,hQ₀ n t x hx i⟩) t ht
  rw [hu₁ n] at h
  change (∫ x, c.massDensity (fun y i => u m t i y-u n t i y) x ∂μ) ≤ H*((r m)^2+(r n)^2)
  refine h.trans ?_
  calc
    _ ≤ Real.exp (A*T)*(C*((r m)^2+(r n)^2)*Real.exp (B₀*T)*M*T) := by
      let R := C*((r m)^2+(r n)^2)*Real.exp (B₀*T)*M
      have hR : 0 ≤ R := by positivity
      have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA)
      exact mul_le_mul hExp (mul_le_mul_of_nonneg_left ht.2 hR)
        (mul_nonneg hR ht.1) (Real.exp_pos _).le
    _ = _ := by unfold H; ring

end
end ExtremalKerr.StationarySymmetricSystem
