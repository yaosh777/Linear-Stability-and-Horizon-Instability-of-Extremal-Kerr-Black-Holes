import ExtremalKerr.StationaryCoordinatePointwise
import ExtremalKerr.StationaryLp2System

/-! Compact spatial supports allow the Hilbert jet limits to be realized by uniform limits
of continuous spatial functions. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff BoundedContinuousFunction Topology

variable {n : ℕ}

/-- On a common compact support, an arbitrary Cartesian derivative is controlled pointwise
by the square-integrable jet containing one further derivative in each coordinate. -/
theorem abs_coordinateJet_le_sqrt_volume_mul
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q) (hz : ∀ x ∉ Q, f x = 0)
    (w : List (Fin n)) (x : Fin n → ℝ) :
    |iterDirectional coordinateDirection w f x| ≤
      √(volume.real Q)*(√(∫ y, (iterDirectional coordinateDirection (coordinateWord n ++ w) f y)^2)) := by
  let g := iterDirectional coordinateDirection w f
  let F := iterDirectional coordinateDirection (coordinateWord n ++ w) f
  let I := Q.indicator (fun _ => (1 : ℝ))
  have hfc : HasCompactSupport f := hQ.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun y hy => by_contra fun h => hy (hz y h)) hQ.isClosed)
  have hF₀ (y : Fin n → ℝ) (hy : y ∉ Q) : F y = 0 :=
    iterDirectional_zero_outside coordinateDirection (coordinateWord n ++ w) hQ.isClosed hz y hy
  have hF := (iterDirectional_smooth coordinateDirection (coordinateWord n ++ w) hf).continuous.abs
  have hFc := (iterDirectional_hasCompactSupport coordinateDirection (coordinateWord n ++ w) hfc).abs
  have hI₀ (y : Fin n → ℝ) : 0 ≤ I y := by
    by_cases hy : y ∈ Q <;> simp [I,hy]
  have hI₂ (y : Fin n → ℝ) : (I y)^2 = I y := by
    by_cases hy : y ∈ Q <;> simp [I,hy]
  have hIF (y : Fin n → ℝ) : I y * |F y| = |F y| := by
    by_cases hy : y ∈ Q
    · simp [I,hy]
    · simp [hF₀ y hy]
  have hVol : (∫ y, I y) = volume.real Q := by
    unfold I
    rw [integral_indicator hQ.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  have hIp : MemLp I (ENNReal.ofReal 2) volume :=
    memLp_indicator_const _ hQ.measurableSet _ (Or.inr hQ.measure_lt_top.ne)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
    Real.HolderConjugate.two_two (Eventually.of_forall hI₀)
    (Eventually.of_forall fun y => abs_nonneg (F y)) hIp (hF.memLp_of_hasCompactSupport hFc)
  have h := abs_le_integral_coordinateWord n (iterDirectional_smooth coordinateDirection w hf)
    (iterDirectional_hasCompactSupport coordinateDirection w hfc) x
  rw [← iterDirectional_append] at h
  exact h.trans (by simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow,hI₂,hIF,hVol] using hCS)

/-- The smooth spatial jet, represented in the space of bounded continuous functions
when the state vanishes outside a compact set. -/
def coordinateJetBCF {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q) (hz : ∀ x ∉ Q, f x = 0) (w : List (Fin n)) :
    (Fin n → ℝ) →ᵇ ℝ :=
  boundedCoefficient hQ (iterDirectional_smooth coordinateDirection w hf).continuous (b := 0)
    (iterDirectional_zero_outside coordinateDirection w hQ.isClosed hz)

theorem dist_coordinateJetBCF_le_spatialJetLp2
    {f g : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q)
    (hzf : ∀ x ∉ Q, f x = 0) (hzg : ∀ x ∉ Q, g x = 0) (w : List (Fin n)) :
    dist (coordinateJetBCF hf hQ hzf w) (coordinateJetBCF hg hQ hzg w) ≤
      √(volume.real Q)*dist
        (spatialJetLp2 volume coordinateDirection (coordinateWord n ++ w) f hf hfc)
        (spatialJetLp2 volume coordinateDirection (coordinateWord n ++ w) g hg hgc) := by
  let D := dist
    (spatialJetLp2 volume coordinateDirection (coordinateWord n ++ w) f hf hfc)
    (spatialJetLp2 volume coordinateDirection (coordinateWord n ++ w) g hg hgc)
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (Real.sqrt_nonneg _) (dist_nonneg : 0 ≤ D))).mpr
  intro x
  change |iterDirectional coordinateDirection w f x - iterDirectional coordinateDirection w g x| ≤ _
  have hzero : ∀ x ∉ Q, f x-g x = 0 := fun x hx => by rw [hzf x hx,hzg x hx,sub_zero]
  have h := abs_coordinateJet_le_sqrt_volume_mul (hf.sub hg) hQ hzero w x
  rw [iterDirectional_sub coordinateDirection w hf hg,← spatialJetLp2_dist_sq volume coordinateDirection
    (coordinateWord n ++ w) f g hf hg hfc hgc,Real.sqrt_sq dist_nonneg] at h
  exact h

/-- The Cartesian spatial jets converge uniformly in space and uniformly on
each bounded future time slab. Each resulting continuous spatial representative
represents the corresponding Hilbert limit at every nonnegative time. -/
theorem exists_coordinateJetBCF_limit {u : ℕ → ℝ → (Fin n → ℝ) → ℝ}
    (hu : ∀ k t, ContDiff ℝ ∞ (u k t)) (huc : ∀ k t, HasCompactSupport (u k t))
    {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q) (hz : ∀ k t x, x ∉ Q → u k t x = 0)
    (v : List (Fin n) → ℝ → Lp ℝ 2 (volume : Measure (Fin n → ℝ)))
    (hv : ∀ w T, 0 ≤ T → TendstoUniformlyOn
      (fun k t => spatialJetLp2 volume coordinateDirection w (u k t) (hu k t) (huc k t))
      (v w) atTop (Icc 0 T)) :
    ∃ p : List (Fin n) → ℝ → ((Fin n → ℝ) →ᵇ ℝ),
      (∀ w T, 0 ≤ T → TendstoUniformlyOn
        (fun k t => coordinateJetBCF (hu k t) hQ (hz k t) w) (p w) atTop (Icc 0 T)) ∧
      (∀ w t x, 0 ≤ t → x ∉ Q → p w t x = 0) ∧
      ∀ w t, 0 ≤ t → ⇑(v w t) =ᵐ[volume] p w t := by
  have hSeq (w : List (Fin n)) :=
    uniform_limit_on_slabs (fun k t => coordinateJetBCF (hu k t) hQ (hz k t) w)
  have hBC (w : List (Fin n)) : ∃ p : ℝ → ((Fin n → ℝ) →ᵇ ℝ), ∀ T ≥ 0,
      TendstoUniformlyOn (fun k t => coordinateJetBCF (hu k t) hQ (hz k t) w) p atTop (Icc 0 T) := by
    apply hSeq
    intro T hT ε hε
    let C := √(volume.real Q)
    have hC : 0 ≤ C := Real.sqrt_nonneg _
    have hC₁ : 0 < C+1 := by positivity
    let δ := ε/(2*(C+1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    let V (k : ℕ) (t : ℝ) := spatialJetLp2 volume coordinateDirection (coordinateWord n ++ w)
      (u k t) (hu k t) (huc k t)
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hv (coordinateWord n ++ w) T hT) δ hδ)
    refine ⟨N,fun j k hj hk t ht => ?_⟩
    have h := dist_coordinateJetBCF_le_spatialJetLp2 (hu j t) (hu k t) (huc j t) (huc k t)
      hQ (hz j t) (hz k t) w
    have hdist : dist (V j t) (V k t) ≤ δ+δ := by
      apply (dist_triangle _ (v (coordinateWord n ++ w) t) _).trans
      exact add_le_add ((dist_comm ..).symm.trans_le (hN j hj t ht).le) (hN k hk t ht).le
    refine h.trans ((mul_le_mul_of_nonneg_left hdist hC).trans ?_)
    calc
      C*(δ+δ) ≤ (C+1)*(δ+δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by unfold δ; field_simp; ring
  choose p hp using hBC
  have hp₀ (w : List (Fin n)) (t : ℝ) (x : Fin n → ℝ) (ht : 0 ≤ t) (hx : x ∉ Q) :
      p w t x = 0 := by
    have hEval := (BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto (p w t)
    have h := hEval.comp ((hp w t ht).tendsto_at (right_mem_Icc.mpr ht))
    have he : (fun k => coordinateJetBCF (hu k t) hQ (hz k t) w x) = fun _ => 0 :=
      funext fun k => iterDirectional_zero_outside coordinateDirection w hQ.isClosed (hz k t) x hx
    change Tendsto (fun k => coordinateJetBCF (hu k t) hQ (hz k t) w x) atTop (𝓝 (p w t x)) at h
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨p,hp,hp₀,fun w t ht => ?_⟩
  let L := lp2Cutoff (volume : Measure (Fin n → ℝ)) hQ.measurableSet hQ.measure_lt_top.ne
  have hEq (k : ℕ) : L (coordinateJetBCF (hu k t) hQ (hz k t) w) =
      spatialJetLp2 volume coordinateDirection w (u k t) (hu k t) (huc k t) :=
    Lp.ext ((lp2Cutoff_coeFn_of_zero_outside _ hQ.measurableSet hQ.measure_lt_top.ne _
      (iterDirectional_zero_outside coordinateDirection w hQ.isClosed (hz k t))).trans
      (spatialJetLp2_coeFn _ coordinateDirection w (hu k t) (huc k t)).symm)
  have h := (L.continuous.tendsto (p w t)).comp ((hp w t ht).tendsto_at (right_mem_Icc.mpr ht))
  change Tendsto (fun k => L (coordinateJetBCF (hu k t) hQ (hz k t) w)) atTop (𝓝 (L (p w t))) at h
  simp_rw [hEq] at h
  rw [tendsto_nhds_unique ((hv w t ht).tendsto_at (right_mem_Icc.mpr ht)) h]
  exact lp2Cutoff_coeFn_of_zero_outside _ hQ.measurableSet hQ.measure_lt_top.ne (p w t)
    (fun x hx => hp₀ w t x ht hx)

end
end ExtremalKerr.StationarySymmetricSystem
