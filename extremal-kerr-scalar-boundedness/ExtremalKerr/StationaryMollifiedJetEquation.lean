import ExtremalKerr.StationaryMollifiedJetEvolution
import ExtremalKerr.StationarySystemDerivativeBounds

/-! The spatially commuted form of the regularized equation. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ContDiff BoundedContinuousFunction

variable {E B ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The spatial part of the system, equipped with identity time
coefficient so its normalized spatial operator is unchanged. -/
def unitMassSystem (c : StationarySymmetricSystem E ι J) : StationarySymmetricSystem E ι J where
  direction := c.direction
  mass _ := 1
  flux := c.flux
  lower := c.lower
  mass_symm x i j := by simp [Matrix.one_apply,eq_comm]
  flux_symm := c.flux_symm
  mass_pos x u hu := by
    change 0 < matrixPair 1 u u
    rw [matrixPair_one_self]
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  mass_smooth _ _ := contDiff_const
  flux_smooth := c.flux_smooth
  lower_smooth := c.lower_smooth

omit [Fintype J] in
theorem ConstantOutside.unitMassSystem (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hc : c.ConstantOutside S) : c.unitMassSystem.ConstantOutside S :=
  ⟨fun _ _ => rfl,hc.flux_eq_zero,hc.lower_eq_zero⟩

theorem unitMassSystem_normalizedSpatialAction (c : StationarySymmetricSystem E ι J)
    (u : E → ι → ℝ) (x : E) (i : ι) :
    c.unitMassSystem.normalizedSpatialAction u x i =
      (∑ j, c.lower x i j*u x j) -
        ∑ a, ∑ j, c.flux a x i j*directional (c.direction a) (fun y => u y j) x := by
  have hM (y : E) : c.unitMassSystem.inverseMass y = 1 := by simp [inverseMass,unitMassSystem]
  have hd (a : J) :
      Matrix.of (fun i j => directional (c.unitMassSystem.direction a)
        (fun y => c.unitMassSystem.inverseMass y i j) x) = (0 : Matrix ι ι ℝ) := by
    ext i j
    simp [hM,directional]
  simp_rw [normalizedSpatialAction,normalizedLower,normalizedFlux,hd]
  simp [inverseMass,unitMassSystem]

/-- The part of the Leibniz rule where a derivative falls on the time
matrix. Only derivatives of strictly smaller order fall on the state. -/
def massCommutator (c : StationarySymmetricSystem E ι J) (d : B → E) (w : List B)
    (u : E → ι → ℝ) (x : E) (i : ι) : ℝ :=
  ∑ j, ((leibnizSplits w).map fun (v,s) =>
    iterDirectional d v (fun y => c.mass y i j) x * iterDirectional d s (fun y => u y j) x).sum

omit [DecidableEq ι] [Fintype J] in
theorem iterDirectional_mass_mulVec (c : StationarySymmetricSystem E ι J)
    (d : B → E) (w : List B) {u : E → ι → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (fun y => u y i))
    (x : E) (i : ι) :
    iterDirectional d w (fun y => (c.mass y *ᵥ u y) i) x =
      (c.mass x *ᵥ (fun j => iterDirectional d w (fun y => u y j) x)) i +
        c.massCommutator d w u x i := by
  simp only [Matrix.mulVec,dotProduct]
  rw [iterDirectional_sum d w (fun j => (c.mass_smooth i j).mul (hu j)) Finset.univ]
  simp_rw [iterDirectional_mul d w (c.mass_smooth i _) (hu _),Finset.sum_add_distrib]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]
  {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)

theorem mollifiedSpatialOperator_smooth (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (u : ι → E →ᵇ ℝ) (i : ι) :
    ContDiff ℝ ∞ (fun x => c.mollifiedSpatialOperator μ hk hkc hS hc u i x) := by
  let v (x : E) (j : ι) := boundedConvolution μ hk.continuous hkc (u j) x
  have hv (j : ι) : ContDiff ℝ ∞ (fun x => v x j) := boundedConvolution_smooth μ hk hkc (u j)
  simp_rw [c.mollifiedSpatialOperator_apply μ hk hkc hS hc u]
  change ContDiff ℝ ∞ (fun x => (∑ j, c.lower x i j*v x j) -
    ∑ a, ∑ j, c.flux a x i j*directional (c.direction a) (fun y => v y j) x)
  exact (ContDiff.sum fun j _ => (c.lower_smooth i j).mul (hv j)).sub
    (ContDiff.sum fun a _ => ContDiff.sum fun j _ =>
      (c.flux_smooth a i j).mul (directional_smooth (hv j) (c.direction a)))

theorem mollifiedSpatialOperator_compactSupport (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (u : ι → E →ᵇ ℝ) (i : ι) :
    HasCompactSupport (fun x => c.mollifiedSpatialOperator μ hk hkc hS hc u i x) :=
  hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra fun hn =>
    hx (c.mollifiedSpatialOperator_zero_outside μ hk hkc hS hc u x hn i)) hS.isClosed)

theorem mollifiedGenerator_smooth (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (u : ι → E →ᵇ ℝ) (i : ι) :
    ContDiff ℝ ∞ (fun x => c.mollifiedGenerator μ hk hkc hS hc u i x) := by
  have hG (x : E) : c.mollifiedGenerator μ hk hkc hS hc u i x =
      ∑ j, c.inverseMass x i j *
        boundedConvolution μ hk.continuous hkc (c.mollifiedSpatialOperator μ hk hkc hS hc u j) x :=
    congrFun (c.mollifiedGenerator_apply μ hk hkc hS hc u x) i
  simp_rw [hG]
  exact ContDiff.sum fun j _ => (c.inverseMass_smooth i j).mul
    (boundedConvolution_smooth μ hk hkc (c.mollifiedSpatialOperator μ hk hkc hS hc u j))

/-- The source formed when differentiating the inner spatial operator.
It has a compact support fixed by the spatial coefficients. -/
def mollifiedSpatialCommutator (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (d : B → E) (w : List B)
    (u : ι → E →ᵇ ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i : E → ℝ))
    (huc : ∀ i, HasCompactSupport (u i : E → ℝ)) (i : ι) : E →ᵇ ℝ :=
  boundedSpatialJet d w (c.mollifiedSpatialOperator μ hk hkc hS hc u i)
    (c.mollifiedSpatialOperator_smooth μ hk hkc hS hc u i)
    (c.mollifiedSpatialOperator_compactSupport μ hk hkc hS hc u i) -
  c.mollifiedSpatialOperator μ hk hkc hS hc (fun j => boundedSpatialJet d w (u j) (hu j) (huc j)) i

theorem mollifiedSpatialCommutator_eq (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (d : B → E) (w : List B)
    (u : ι → E →ᵇ ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i : E → ℝ))
    (huc : ∀ i, HasCompactSupport (u i : E → ℝ)) (i : ι) (x : E) :
    c.mollifiedSpatialCommutator μ hk hkc hS hc d w u hu huc i x =
      c.unitMassSystem.normalizedSpatialCommutator d w
        (fun y j => boundedConvolution μ hk.continuous hkc (u j) y) x i := by
  have h (v : ι → E →ᵇ ℝ) (y : E) :
      c.mollifiedSpatialOperator μ hk hkc hS hc v i y =
        c.unitMassSystem.normalizedSpatialAction
          (fun x j => boundedConvolution μ hk.continuous hkc (v j) x) y i :=
    (c.mollifiedSpatialOperator_apply μ hk hkc hS hc v y i).trans
      (c.unitMassSystem_normalizedSpatialAction
        (fun x j => boundedConvolution μ hk.continuous hkc (v j) x) y i).symm
  have hfun (v : ι → E →ᵇ ℝ) :
      (c.mollifiedSpatialOperator μ hk hkc hS hc v i : E → ℝ) =
        fun y => c.unitMassSystem.normalizedSpatialAction
          (fun x j => boundedConvolution μ hk.continuous hkc (v j) x) y i := funext (h v)
  simp only [mollifiedSpatialCommutator,BoundedContinuousFunction.sub_apply,boundedSpatialJet_apply,
    normalizedSpatialCommutator,h,hfun]
  have hv (y : E) (j : ι) :
      boundedConvolution μ hk.continuous hkc (boundedSpatialJet d w (u j) (hu j) (huc j)) y =
        iterDirectional d w (fun z => boundedConvolution μ hk.continuous hkc (u j) z) y :=
    (iterDirectional_boundedConvolution_input μ hk hkc d w (u j) (hu j) (huc j) y).symm
  rw [funext fun y => funext (hv y)]

/-- After commuting a differentiated time slice, the same regularized
operator acts on the differentiated state. The new sources are the
convolution of the spatial commutator and the time-matrix commutator. -/
theorem mollifiedGenerator_jetEquation (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (d : B → E) (w : List B)
    (u : ι → E →ᵇ ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i : E → ℝ))
    (huc : ∀ i, HasCompactSupport (u i : E → ℝ)) (x : E) (i : ι) :
    let W (y : E) (j : ι) := c.mollifiedGenerator μ hk hkc hS hc u j y
    let v (j : ι) := boundedSpatialJet d w (u j) (hu j) (huc j)
    (c.mass x *ᵥ (fun j => iterDirectional d w (fun y => W y j) x)) i =
      (c.mass x *ᵥ (fun j => c.mollifiedGenerator μ hk hkc hS hc v j x)) i +
        boundedConvolution μ hk.continuous hkc (c.mollifiedSpatialCommutator μ hk hkc hS hc d w u hu huc i) x -
        c.massCommutator d w W x i := by
  let W (y : E) (j : ι) := c.mollifiedGenerator μ hk hkc hS hc u j y
  let v (j : ι) := boundedSpatialJet d w (u j) (hu j) (huc j)
  let g := c.mollifiedSpatialOperator μ hk hkc hS hc u i
  let g₁ := c.mollifiedSpatialOperator μ hk hkc hS hc v i
  have hW (j : ι) : ContDiff ℝ ∞ (fun y => W y j) :=
    c.mollifiedGenerator_smooth μ hk hkc hS hc u j
  have hg : ContDiff ℝ ∞ (g : E → ℝ) := c.mollifiedSpatialOperator_smooth μ hk hkc hS hc u i
  have hgc : HasCompactSupport (g : E → ℝ) := c.mollifiedSpatialOperator_compactSupport μ hk hkc hS hc u i
  let A := boundedConvolution μ hk.continuous hkc
  have h (y : E) : (c.mass y *ᵥ W y) i = A g y :=
    congrFun (c.mass_mul_mollifiedGenerator μ hk hkc hS hc u y) i
  have h₁ := c.iterDirectional_mass_mulVec d w hW x i
  rw [funext h,iterDirectional_boundedConvolution_input μ hk hkc d w g hg hgc] at h₁
  change _ = (c.mass x *ᵥ (fun j => c.mollifiedGenerator μ hk hkc hS hc v j x)) i +
    A (boundedSpatialJet d w g hg hgc-g₁) x-c.massCommutator d w W x i
  rw [c.mass_mul_mollifiedGenerator μ hk hkc hS hc v x]
  change _ = A g₁ x + A (boundedSpatialJet d w g hg hgc-g₁) x - _
  rw [map_sub,BoundedContinuousFunction.sub_apply]
  linarith only [h₁]

end
end ExtremalKerr.StationarySymmetricSystem
