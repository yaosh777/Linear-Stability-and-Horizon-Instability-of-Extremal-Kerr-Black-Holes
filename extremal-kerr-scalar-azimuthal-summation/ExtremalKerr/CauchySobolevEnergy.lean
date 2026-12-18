import ExtremalKerr.CauchyFrameEnergy
import ExtremalKerr.SliceFrameSobolev

/-! Comparison of the Cauchy frame energy with the induced slice Sobolev norm. -/

namespace ExtremalKerr
noncomputable section
open Real Set Chart Chart.Energy Chart.Energy.Frame
open scoped ContDiff BigOperators

private def cartesianTrace (u : Smooth Ambient) : SliceCartesian → ℝ :=
  u.val ∘ cartesianSliceEmbed

private theorem cartesianTrace_smooth (u : Smooth Ambient) :
    ContDiffOn ℝ ∞ (cartesianTrace u) positiveRadius :=
  u.property.comp_contDiffOn cartesianSliceEmbed_smooth

private def initialPolarPoint (M : ℝ) (x : Event) : Chart.Energy.Point :=
  (max M x.2.1,x.2.2.1,x.2.2.2)

private theorem initialPolarPoint_continuous (M : ℝ) : Continuous (initialPolarPoint M) := by
  unfold initialPolarPoint
  fun_prop

private def inducedVolume (M : ℝ) (x : Event) : ℝ :=
  let p := initialPolarPoint M x
  rho2 M p.1 p.2.1*√(lapseInvSq M p.1 p.2.1)*sin p.2.1

private theorem inducedVolume_continuous {M : ℝ} (hM : 0 < M) : Continuous (inducedVolume M) := by
  have hr := continuous_fst.comp (initialPolarPoint_continuous M)
  have hθ := (continuous_fst.comp continuous_snd).comp (initialPolarPoint_continuous M)
  have hρ : Continuous (fun x => rho2 M (initialPolarPoint M x).1 (initialPolarPoint M x).2.1) := by
    unfold rho2
    exact (hr.pow 2).add (continuous_const.mul ((Real.continuous_cos.comp hθ).pow 2))
  have hA : Continuous (fun x => lapseInvSq M (initialPolarPoint M x).1 (initialPolarPoint M x).2.1) := by
    unfold lapseInvSq cross
    exact continuous_const.add
      ((continuous_const.mul hr).div hρ (fun x =>
        (rho2_pos (hM.trans_le (le_max_left M x.2.1)) M _).ne'))
  exact (hρ.mul (Real.continuous_sqrt.comp hA)).mul (Real.continuous_sin.comp hθ)

private def inducedJetDensity (M : ℝ) (D : (SliceCartesian → ℝ) → SliceCartesian → ℝ)
    (u v : Smooth Ambient) (x : Event) : ℝ :=
  let z := cartesianPolarPoint (initialPolarPoint M x)
  inducedVolume M x*(D (cartesianTrace u) z+D (cartesianTrace v) z)

private theorem inducedJetDensity_continuous {M : ℝ} (hM : 0 < M)
    {D : (SliceCartesian → ℝ) → SliceCartesian → ℝ}
    (hD : ∀ u : Smooth Ambient, ContinuousOn (D (cartesianTrace u)) positiveRadius)
    (u v : Smooth Ambient) : Continuous (inducedJetDensity M D u v) := by
  have hp := cartesianPolarPoint_continuous.comp (initialPolarPoint_continuous M)
  have hg (w : Smooth Ambient) :
      Continuous (fun x => D (cartesianTrace w) (cartesianPolarPoint (initialPolarPoint M x))) :=
    (hD w).comp_continuous hp fun x => cartesianPolarPoint_pos (hM.trans_le (le_max_left M x.2.1))
  exact (inducedVolume_continuous hM).mul ((hg u).add (hg v))

/-- Squared induced `H³` norm of the displacement on the closed collar `M ≤ r ≤ R`. -/
def inducedPositionNormSq (M R : ℝ) (u v : Smooth Ambient) : ℝ :=
  spatialIntegral M R 0 (inducedJetDensity M (cartesianSobolevDensity₃ M) u v)

/-- Squared induced `H²` norm of the unit-normal trace on the closed collar `M ≤ r ≤ R`. -/
def inducedNormalNormSq (M R : ℝ) (hM : 0 < M) (u v : Smooth Ambient) : ℝ :=
  spatialIntegral M R 0 (inducedJetDensity M (cartesianSobolevDensity₂ M)
    (normalExtension M hM u) (normalExtension M hM v))

/-- The induced Cauchy Sobolev norm of the displacement and unit-normal
traces of the ambient smooth field. -/
def inducedCauchySobolevNorm (M R : ℝ) (hM : 0 < M) (u v : Smooth Ambient) : ℝ :=
  √(inducedPositionNormSq M R u v)+√(inducedNormalNormSq M R hM u v)

private theorem realJetDensity_sobolev_le {M R : ℝ} (hM : 0 < M) {n : ℕ}
    {D : (SliceCartesian → ℝ) → SliceCartesian → ℝ}
    (hD : ∀ F x, 0 ≤ D F x)
    (hB : ∀ s : SpatialWords n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ F : SliceCartesian → ℝ, ContDiffOn ℝ ∞ F positiveRadius →
        ∀ x ∈ cartesianSliceShell M R, |cartesianIterate F s.val x| ≤ C*√(D F x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u v : Smooth Ambient) {p : Chart.Energy.Point},
      p ∈ sliceInterior M → p.1 ≤ R →
        realJetDensity n u v (0,p) ≤
          B*(D (cartesianTrace u) (cartesianPolarPoint p)+D (cartesianTrace v) (cartesianPolarPoint p)) := by
  classical
  choose C hC h using hB
  refine ⟨∑ s, (C s)^2,Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  intro u v p hp hpR
  let z := cartesianPolarPoint p
  have hpos : 0 < p.1 := hM.trans hp.1
  have hz : z ∈ cartesianSliceShell M R := by
    change cartesianRadius (cartesianPolarPoint p) ∈ Icc M R
    rw [cartesianRadius_polar hpos]
    exact ⟨hp.1.le,hpR⟩
  have hb (w : Smooth Ambient) (s : SpatialWords n) :
      (val w.fields (s.val.map Subtype.val) (0,p))^2 ≤ (C s)^2*D (cartesianTrace w) z := by
    have he : val w.fields (s.val.map Subtype.val) (0,p) =
        cartesianIterate (cartesianTrace w) s.val z :=
      ((spatialIterate_trace M w s.val).symm.trans (spatialIterate_cartesian_trace hM w s.val)) hp
    rw [he,← sq_abs (cartesianIterate (cartesianTrace w) s.val z)]
    calc
      _ ≤ (C s*√(D (cartesianTrace w) z))^2 :=
        pow_le_pow_left₀ (abs_nonneg _) (h s _ (cartesianTrace_smooth w) _ hz) 2
      _ = _ := by rw [mul_pow,Real.sq_sqrt (hD _ _)]
  unfold realJetDensity
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun s _ => by rw [mul_add]; exact add_le_add (hb u s) (hb v s))

private theorem inducedVolume_lower {M R : ℝ} (hM : 0 < M) {p : Chart.Energy.Point}
    (hp : p ∈ sliceInterior M) (hpR : p.1 ≤ R) :
    M^2*sin p.2.1 ≤ inducedVolume M (0,p) := by
  have hratio := (sliceVolumeRatio_compare hM hp.1.le hpR p.2.1).1
  have hs := (Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2).le
  have hw : M^2 ≤ rho2 M p.1 p.2.1*√(lapseInvSq M p.1 p.2.1) := by
    calc
      _ = M^2*1 := (mul_one _).symm
      _ ≤ M^2*sliceVolumeRatio M p.1 p.2.1 := mul_le_mul_of_nonneg_left hratio (sq_nonneg M)
      _ = _ := by unfold sliceVolumeRatio; field_simp [hM.ne']
  have he : initialPolarPoint M (0,p) = p := by
    rcases p with ⟨r,θ,a⟩
    have hr : M < r := hp.1
    simp [initialPolarPoint,max_eq_right hr.le]
  unfold inducedVolume
  rw [he]
  exact mul_le_mul_of_nonneg_right hw hs

/-- The induced order-four Cauchy norm is the sum of the displacement
`H⁵` norm and the normal trace `H⁴` norm on the same collar. -/
def inducedCauchySobolevNorm₄ (M R : ℝ) (hM : 0 < M) (u v : Smooth Ambient) : ℝ :=
  √(spatialIntegral M R 0 (inducedJetDensity M (cartesianSobolevDensity₅ M) u v)) +
    √(spatialIntegral M R 0 (inducedJetDensity M (cartesianSobolevDensity₄ M)
      (normalExtension M hM u) (normalExtension M hM v)))

private theorem inducedJetIntegral_mono {M R : ℝ} (hM : 0 < M) (hR : M ≤ R)
    {D G : (SliceCartesian → ℝ) → SliceCartesian → ℝ}
    (hD : ∀ F, ContDiffOn ℝ ∞ F positiveRadius → ContinuousOn (D F) positiveRadius)
    (hG : ∀ F, ContDiffOn ℝ ∞ F positiveRadius → ContinuousOn (G F) positiveRadius)
    (hle : ∀ F x, D F x ≤ G F x) (u v : Smooth Ambient) :
    spatialIntegral M R 0 (inducedJetDensity M D u v) ≤
      spatialIntegral M R 0 (inducedJetDensity M G u v) := by
  apply spatialIntegral_mono hR
    (inducedJetDensity_continuous hM (fun w => hD _ (cartesianTrace_smooth w)) u v)
    (inducedJetDensity_continuous hM (fun w => hG _ (cartesianTrace_smooth w)) u v)
  intro r hr θ hθ a _
  let p : Chart.Energy.Point := (r,θ,a)
  have hp : p ∈ sliceInterior M := ⟨hr.1,hθ,mem_univ _⟩
  have hpR : p.1 ≤ R := le_of_lt hr.2
  have hvol := inducedVolume_lower (R := R) (p := p) hM hp hpR
  have hv : 0 ≤ inducedVolume M (0,p) :=
    (mul_nonneg (sq_nonneg M) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)).trans hvol
  unfold inducedJetDensity
  exact mul_le_mul_of_nonneg_left (add_le_add (hle _ _) (hle _ _)) hv

/-- The order-two induced Cauchy norm is bounded by the order-four norm. -/
theorem inducedCauchySobolevNorm_le_order_four {M R : ℝ} (hM : 0 < M) (hR : M ≤ R)
    (u v : Smooth Ambient) :
    inducedCauchySobolevNorm M R hM u v ≤ inducedCauchySobolevNorm₄ M R hM u v := by
  unfold inducedCauchySobolevNorm inducedCauchySobolevNorm₄ inducedPositionNormSq inducedNormalNormSq
  exact add_le_add
    (Real.sqrt_le_sqrt (inducedJetIntegral_mono hM hR
      (fun _ => cartesianSobolevDensity₃_continuousOn hM)
      (fun _ => cartesianSobolevDensity₅_continuousOn hM) (cartesianSobolevDensity₃_le_five M) u v))
    (Real.sqrt_le_sqrt (inducedJetIntegral_mono hM hR
      (fun _ => cartesianSobolevDensity₂_continuousOn hM)
      (fun _ => cartesianSobolevDensity₄_continuousOn hM) (cartesianSobolevDensity₂_le_four M) _ _))

set_option maxHeartbeats 1000000 in
/-- The product-frame initial energy is uniformly controlled by the squared
induced `H³` and `H²` norms of the geometric Cauchy traces. -/
theorem Solves.cauchyFrameEnergy_le_induced {M R : ℝ} (hM : 0 < M) (hR : M ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      cauchyFrameEnergy M R f g ≤
        B*(inducedPositionNormSq M R u v+inducedNormalNormSq M R hM u v) := by
  obtain ⟨B₂,hB₂,h₂⟩ := realJetDensity_sobolev_le (R := R) hM (n := 2)
    (cartesianSobolevDensity₂_nonneg M) (fun s => cartesianIterate_sobolev_two hM s.val s.property)
  obtain ⟨B₃,hB₃,h₃⟩ := realJetDensity_sobolev_le (R := R) hM (n := 3)
    (cartesianSobolevDensity₃_nonneg M) (fun s => cartesianIterate_sobolev_three hM s.val s.property)
  let B := (B₂+B₃)/M^2
  have hB : 0 ≤ B := div_nonneg (add_nonneg hB₂ hB₃) (sq_nonneg M)
  refine ⟨B,hB,?_⟩
  intro f g u v h
  let uₙ := normalExtension M hM u
  let vₙ := normalExtension M hM v
  let P := inducedJetDensity M (cartesianSobolevDensity₃ M) u v
  let N := inducedJetDensity M (cartesianSobolevDensity₂ M) uₙ vₙ
  have hP : Continuous P := inducedJetDensity_continuous hM
    (fun w => cartesianSobolevDensity₃_continuousOn hM (cartesianTrace_smooth w)) u v
  have hN : Continuous N := inducedJetDensity_continuous hM
    (fun w => cartesianSobolevDensity₂_continuousOn hM (cartesianTrace_smooth w)) uₙ vₙ
  rw [← initial_cauchy_integral hM hR h]
  change _ ≤ B*(spatialIntegral M R 0 P+spatialIntegral M R 0 N)
  rw [← spatialIntegral_add hP hN,← spatialIntegral_scale]
  apply spatialIntegral_mono hR (ambientCauchyDensity_continuous M hM u v)
    (continuous_const.mul (hP.add hN))
  intro r hr θ hθ a _
  let p : Chart.Energy.Point := (r,θ,a)
  let z := cartesianPolarPoint p
  have hp : p ∈ sliceInterior M := ⟨hr.1,hθ,mem_univ _⟩
  have he : initialPolarPoint M (0,p) = p := by simp [initialPolarPoint,p,max_eq_right hr.1.le]
  let X := cartesianSobolevDensity₃ M (cartesianTrace u) z+cartesianSobolevDensity₃ M (cartesianTrace v) z
  let Y := cartesianSobolevDensity₂ M (cartesianTrace uₙ) z+cartesianSobolevDensity₂ M (cartesianTrace vₙ) z
  have hX : 0 ≤ X := add_nonneg (cartesianSobolevDensity₃_nonneg M (cartesianTrace u) z)
    (cartesianSobolevDensity₃_nonneg M (cartesianTrace v) z)
  have hY : 0 ≤ Y := add_nonneg (cartesianSobolevDensity₂_nonneg M (cartesianTrace uₙ) z)
    (cartesianSobolevDensity₂_nonneg M (cartesianTrace vₙ) z)
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have hpR : p.1 ≤ R := le_of_lt hr.2
  have hV : M^2*sin θ ≤ inducedVolume M (0,p) :=
    inducedVolume_lower (R := R) (p := p) hM hp hpR
  have hw : B*M^2 = B₂+B₃ := div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')
  change sin θ*(realJetDensity 3 u v (0,p)+realJetDensity 2 uₙ vₙ (0,p)) ≤ B*(P (0,p)+N (0,p))
  have heq : P (0,p)+N (0,p) = inducedVolume M (0,p)*(X+Y) := by
    simp only [P,N,inducedJetDensity,he,X,Y,z,mul_add]
  rw [heq]
  calc
    _ ≤ sin θ*(B₃*X+B₂*Y) := mul_le_mul_of_nonneg_left
      (add_le_add (h₃ u v hp hpR) (h₂ uₙ vₙ hp hpR)) hs
    _ ≤ sin θ*((B₂+B₃)*(X+Y)) := mul_le_mul_of_nonneg_left (by
      nlinarith only [mul_nonneg hB₂ hX,mul_nonneg hB₃ hY]) hs
    _ = B*((M^2*sin θ)*(X+Y)) := by rw [← hw]; ring
    _ ≤ B*(inducedVolume M (0,p)*(X+Y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV (add_nonneg hX hY)) hB

private theorem inducedIntegral_nonneg {M R : ℝ} (hM : 0 < M) (hR : M ≤ R)
    {D : (SliceCartesian → ℝ) → SliceCartesian → ℝ}
    (hD : ∀ F x, 0 ≤ D F x) (u v : Smooth Ambient) :
    0 ≤ spatialIntegral M R 0 (inducedJetDensity M D u v) := by
  unfold spatialIntegral avg sphere
  simp only [zero_add]
  apply intervalIntegral.integral_nonneg hR
  intro r hr
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro θ hθ
  apply intervalIntegral.integral_nonneg Real.two_pi_pos.le
  intro a _
  unfold inducedJetDensity inducedVolume
  have hp : initialPolarPoint M (0,r,θ,a) = (r,θ,a) := by simp [initialPolarPoint,max_eq_right hr.1]
  rw [hp]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (rho2_pos (hM.trans_le hr.1) M θ).le (Real.sqrt_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)) (add_nonneg (hD ..) (hD ..))

/-- The square root of the frame energy is bounded by the sum of the induced
`H³` displacement and `H²` normal norms. -/
theorem Solves.cauchyFrameNorm_le_induced {M R : ℝ} (hM : 0 < M) (hR : M ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      √(cauchyFrameEnergy M R f g) ≤ K*inducedCauchySobolevNorm M R hM u v := by
  obtain ⟨B,hB,h⟩ := Solves.cauchyFrameEnergy_le_induced hM hR
  refine ⟨√B,Real.sqrt_nonneg _,?_⟩
  intro f g u v hSol
  let P := inducedPositionNormSq M R u v
  let N := inducedNormalNormSq M R hM u v
  have hp : 0 ≤ P := inducedIntegral_nonneg hM hR (cartesianSobolevDensity₃_nonneg M) u v
  have hn : 0 ≤ N := inducedIntegral_nonneg hM hR (cartesianSobolevDensity₂_nonneg M) _ _
  have hs : P+N ≤ (√P+√N)^2 := by
    nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt hn,mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg N)]
  calc
    _ ≤ √(B*(P+N)) := Real.sqrt_le_sqrt (h hSol)
    _ = √B*√(P+N) := Real.sqrt_mul hB _
    _ ≤ √B*(√P+√N) := mul_le_mul_of_nonneg_left (by
      have hh := Real.sqrt_le_sqrt hs
      rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg N))] at hh) (Real.sqrt_nonneg _)

end
end ExtremalKerr
