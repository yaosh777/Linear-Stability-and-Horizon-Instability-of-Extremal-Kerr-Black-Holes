import ExtremalKerr.BoundedConvolutionEnergy
import ExtremalKerr.StationaryMollifiedEvolution
import ExtremalKerr.StationarySystemForcedEnergy

/-! A bound on the spatial energy production that is uniform in the
regularizing kernel. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι] [Fintype J]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype J] in
private theorem ConstantOutside.massDensity_upper (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : E → ι → ℝ) (x : E),
      c.massDensity u x ≤ B * (∑ i, (u x i)^2) := by
  have h (i j : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |c.mass x i j| ≤ C := by
    obtain ⟨C,hC⟩ := (hS.image (c.mass_smooth i j).continuous.abs).bddAbove
    refine ⟨max 1 C,zero_le_one.trans (le_max_left ..),fun x => ?_⟩
    by_cases hx : x ∈ S
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_right ..)
    · rw [hc.mass_eq_one x hx]
      have hOne : |(1 : Matrix ι ι ℝ) i j| ≤ 1 := by
        by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
      exact hOne.trans (le_max_left ..)
  choose C hC hM using h
  refine ⟨∑ i, ∑ j, C i j,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,?_⟩
  intro u x
  unfold massDensity matrixPair
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let V : ℝ := ∑ a, (u x a)^2
  have hV (i : ι) : (u x i)^2 ≤ V := Finset.single_le_sum (fun a _ => sq_nonneg (u x a)) (Finset.mem_univ i)
  calc
    u x i*c.mass x i j*u x j ≤ |u x i*c.mass x i j*u x j| := le_abs_self _
    _ = |c.mass x i j| * (|u x i| * |u x j|) := by simp only [abs_mul]; ring
    _ ≤ C i j * V := by
      apply mul_le_mul (hM i j x) _ (by positivity) (hC i j)
      nlinarith only [hV i,hV j,sq_abs (u x i),sq_abs (u x j),sq_nonneg (|u x i|-|u x j|)]

variable (μ : Measure E) [IsAddHaarMeasure μ]

/-- The symmetric sandwich of the spatial operator by an even
convolution has the same spatial energy pairing as the unsmoothed
operator applied to the smoothed state. The upper bound depends only on
the system and the coefficient region if the kernel's integral norm
is at most one. -/
theorem ConstantOutside.mollifiedSpatialEnergy (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k),
    (∀ x, k (-x) = k x) → (∫ x, ‖k x‖ ∂μ) ≤ 1 →
    ∀ u : ι → E →ᵇ ℝ, (∀ i, HasCompactSupport (u i : E → ℝ)) →
      (∫ x, matrixPair (c.mass x) (fun i => u i x)
          (fun i => c.mollifiedGenerator μ hk hkc hS hc u i x) ∂μ)
        ≤ A*(∫ x, c.massDensity (fun y i => u i y) x ∂μ) := by
  obtain ⟨C,hC,hsp⟩ := hc.global_spatial_energy μ c hS
  obtain ⟨B,hB,hupper⟩ := hc.massDensity_upper c hS
  obtain ⟨D,hD,hlower⟩ := hc.uniform_mass c hS
  refine ⟨C*B*D,mul_nonneg (mul_nonneg hC hB) (zero_le_one.trans hD),?_⟩
  intro k hk hkc heven hnorm u hu
  let v (i : ι) := boundedConvolution μ hk.continuous hkc (u i)
  let g := c.mollifiedSpatialOperator μ hk hkc hS hc u
  let U (x : E) (i : ι) := u i x
  let V (x : E) (i : ι) := v i x
  let Q (x : E) (i : ι) := c.mollifiedGenerator μ hk hkc hS hc u i x
  have hv (i : ι) : HasCompactSupport (v i : E → ℝ) :=
    boundedConvolution_hasCompactSupport μ hk.continuous hkc (u i) (hu i)
  have hg (i : ι) : HasCompactSupport (g i : E → ℝ) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
      by_contra hn
      exact hx (c.mollifiedSpatialOperator_zero_outside μ hk hkc hS hc u x hn i)) hS.isClosed)
  have hpair (x : E) : matrixPair (c.mass x) (U x) (Q x) =
      ∑ i, u i x * boundedConvolution μ hk.continuous hkc (g i) x := by
    have h (i : ι) : (c.mass x *ᵥ Q x) i = boundedConvolution μ hk.continuous hkc (g i) x :=
      congrFun (c.mass_mul_mollifiedGenerator μ hk hkc hS hc u x) i
    simp_rw [← h]
    simp only [matrixPair,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc,U,Q]
  have hspair (x : E) : c.spatialPair V V x = ∑ i, v i x*g i x := by
    simp only [g,c.mollifiedSpatialOperator_apply μ hk hkc hS hc,spatialPair,matrixPair,V,v,
      mul_sub,Finset.mul_sum,mul_assoc,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
  have hi (i : ι) : Integrable (fun x => u i x * boundedConvolution μ hk.continuous hkc (g i) x) μ :=
    ((u i).continuous.mul (boundedConvolution μ hk.continuous hkc (g i)).continuous).integrable_of_hasCompactSupport
      (hu i).mul_right
  have hi' (i : ι) : Integrable (fun x => v i x*g i x) μ :=
    ((v i).continuous.mul (g i).continuous).integrable_of_hasCompactSupport (hg i).mul_left
  have hId : (∫ x, matrixPair (c.mass x) (U x) (Q x) ∂μ) = ∫ x, c.spatialPair V V x ∂μ := by
    simp_rw [hpair,hspair]
    rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hi' i)]
    exact Finset.sum_congr rfl fun i _ =>
      boundedConvolution_integral_swap μ hk.continuous hkc heven (u i) (g i) (hu i) (hg i)
  have hMass {W : ι → E →ᵇ ℝ} (hW : ∀ i, HasCompactSupport (W i : E → ℝ)) :
      Integrable (c.massDensity (fun y i => W i y)) μ := by
    unfold massDensity matrixPair
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((W i).continuous.mul (c.mass_smooth i j).continuous).mul (W j).continuous).integrable_of_hasCompactSupport
        (hW i).mul_right.mul_right
  have hU (i : ι) : Integrable (fun x => (u i x)^2) μ :=
    ((u i).continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two,Pi.mul_apply] using (hu i).mul_right (f' := (u i : E → ℝ)))
  have hV (i : ι) : Integrable (fun x => (v i x)^2) μ :=
    ((v i).continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two,Pi.mul_apply] using (hv i).mul_right (f' := (v i : E → ℝ)))
  have hcontract : (∫ x, ∑ i, (v i x)^2 ∂μ) ≤ ∫ x, ∑ i, (u i x)^2 ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hV i),integral_finsetSum _ (fun i _ => hU i)]
    refine Finset.sum_le_sum fun i _ => (boundedConvolution_integral_sq_le μ hk.continuous hkc (u i) (hu i)).trans ?_
    have hn : (∫ x, ‖k x‖ ∂μ)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hnorm 2
    exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hn
  have hLo (x : E) : (∑ i, (u i x)^2) ≤ D*c.massDensity U x := by
    have hb := hlower x (WithLp.toLp 2 (U x) : EuclideanSpace ℝ ι)
    rw [PiLp.norm_sq_eq_of_L2] at hb
    simpa only [Real.norm_eq_abs,sq_abs,WithLp.ofLp_toLp,massDensity,U] using hb
  have hiU := integrable_finsetSum _ fun i (_ : i ∈ (Finset.univ : Finset ι)) => hU i
  have hiV := integrable_finsetSum _ fun i (_ : i ∈ (Finset.univ : Finset ι)) => hV i
  have hHi := integral_mono (hMass hv) (hiV.const_mul B) (hupper V)
  have hL := integral_mono hiU ((hMass hu).const_mul D) hLo
  rw [integral_const_mul B] at hHi
  rw [integral_const_mul D] at hL
  have hVupper := hHi.trans (mul_le_mul_of_nonneg_left (hcontract.trans hL) hB)
  rw [hId]
  calc
    _ ≤ C*(∫ x, c.massDensity V x ∂μ) := (hsp
      (fun i => boundedConvolution_smooth μ hk hkc (u i)) (hMass hv)).2
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hVupper hC

end
end ExtremalKerr.StationarySymmetricSystem
