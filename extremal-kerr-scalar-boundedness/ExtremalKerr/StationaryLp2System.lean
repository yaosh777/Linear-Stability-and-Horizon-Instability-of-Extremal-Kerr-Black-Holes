import ExtremalKerr.StationaryLp2Multiplication
import ExtremalKerr.StationaryMollifiedJetL2Limit

/-! The original stationary operators on square-integrable spatial states and jets. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Matrix
open scoped ContDiff BoundedContinuousFunction InnerProductSpace Topology

variable {E B ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E)

omit [NormedSpace ℝ E] in
theorem compactScalarLp2_coeFn [IsFiniteMeasureOnCompacts μ] {f : E → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : ⇑(compactScalarLp2 μ f hf hfc) =ᵐ[μ] f :=
  (hf.memLp_of_hasCompactSupport hfc).coeFn_toLp

theorem spatialJetLp2_coeFn [IsFiniteMeasureOnCompacts μ] (d : B → E) (w : List B)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ⇑(spatialJetLp2 μ d w f hf hfc) =ᵐ[μ] iterDirectional d w f :=
  compactScalarLp2_coeFn μ _ _

/-- The mass matrix acting on the square-integrable state. -/
def massLp2 (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) :=
  lp2Matrix μ fun i j => boundedCoefficient hS (c.mass_smooth i j).continuous
    (b := (1 : Matrix ι ι ℝ) i j) (fun x hx => by rw [hc.mass_eq_one x hx])

/-- The lower-order action on the square-integrable state. -/
def lowerLp2 (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) :=
  lp2Matrix μ fun i j => boundedCoefficient hS (c.lower_smooth i j).continuous
    (b := 0) (fun x hx => by rw [hc.lower_eq_zero x hx]; rfl)

/-- The principal matrix acting on one spatial derivative in the square-integrable state. -/
def fluxLp2 (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (j : J) :=
  lp2Matrix μ fun i l => boundedCoefficient hS (c.flux_smooth j i l).continuous
    (b := 0) (fun x hx => by rw [hc.flux_eq_zero j x hx]; rfl)

/-- The original spatial right-hand side evaluated on the zeroth and first spatial jets. -/
def spatialActionLp2 (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (a : J → B) (v : List B → ι → Lp ℝ 2 μ) :
    ι → Lp ℝ 2 μ :=
  c.lowerLp2 μ hS hc (v []) - ∑ j, c.fluxLp2 μ hS hc j (v [a j])

omit [Fintype J] in
theorem massLp2_coeFn (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (v : ι → Lp ℝ 2 μ) (i : ι) :
    ⇑(c.massLp2 μ hS hc v i) =ᵐ[μ] fun x => (c.mass x *ᵥ fun j => v j x) i :=
  lp2Matrix_coeFn μ _ v i

omit [NormedSpace ℝ E] [DecidableEq ι] in
private theorem weightedAction_coeFn (A : ι → ι → E →ᵇ ℝ) (v : ι → Lp ℝ 2 μ)
    (f : ι → E → ℝ) (hv : ∀ i, ⇑(v i) =ᵐ[μ] f i) (i : ι) :
    ⇑(lp2Matrix μ A v i) =ᵐ[μ] fun x => ∑ j, A i j x*f j x := by
  refine (lp2Matrix_coeFn μ A v i).trans ?_
  filter_upwards [ae_all_iff.mpr hv] with x hx
  simp only [hx]

theorem spatialActionLp2_jet_coeFn [IsFiniteMeasureOnCompacts μ]
    (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (d : B → E) (a : J → B)
    (ha : ∀ j, d (a j) = c.direction j) (u : ι → E → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (huc : ∀ i, HasCompactSupport (u i)) (i : ι) :
    ⇑(c.spatialActionLp2 μ hS hc a (fun w j => spatialJetLp2 μ d w (u j) (hu j) (huc j)) i)
      =ᵐ[μ] fun x => c.unitMassSystem.normalizedSpatialAction (fun y j => u j y) x i := by
  let v (w : List B) (j : ι) := spatialJetLp2 μ d w (u j) (hu j) (huc j)
  let L := c.lowerLp2 μ hS hc (v []) i
  let P (k : J) := c.fluxLp2 μ hS hc k (v [a k]) i
  simp only [spatialActionLp2,Pi.sub_apply,Finset.sum_apply]
  change ⇑(L - ∑ k, P k) =ᵐ[μ] _
  have hLc : ⇑L =ᵐ[μ] fun x => ∑ j, c.lower x i j*u j x := by
    unfold L lowerLp2
    exact weightedAction_coeFn μ _ _ u (fun j => spatialJetLp2_coeFn μ d [] (hu j) (huc j)) i
  have hPc (k : J) : ⇑(P k) =ᵐ[μ] fun x => ∑ j, c.flux k x i j*directional (c.direction k) (u j) x := by
    unfold P fluxLp2
    exact weightedAction_coeFn μ _ _ _
      (fun j => by simpa only [v,iterDirectional,ha] using spatialJetLp2_coeFn μ d [a k] (hu j) (huc j)) i
  filter_upwards [Lp.coeFn_sub L (∑ k, P k), Lp.coeFn_finsetSum Finset.univ P,
    hLc, ae_all_iff.mpr hPc] with x h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,h₃,unitMassSystem_normalizedSpatialAction]
  simp only [Finset.sum_apply,h₄]

variable {α N F A : Type*} [NormedAddCommGroup F] {l : Filter N} {s : Set α}

private theorem uniform_finset_sum {f : A → N → α → F} {g : A → α → F} (D : Finset A)
    (h : ∀ i ∈ D, TendstoUniformlyOn (f i) (g i) l s) :
    TendstoUniformlyOn (fun n x => ∑ i ∈ D, f i n x) (fun x => ∑ i ∈ D, g i x) l s := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall fun n x hx => by simpa only [Finset.sum_empty,dist_self]
  | insert i D hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [NormedSpace ℝ E] [DecidableEq ι] in
theorem lp2Matrix_tendstoUniformlyOn (a : ι → ι → E →ᵇ ℝ)
    {v : N → α → ι → Lp ℝ 2 μ} {w : α → ι → Lp ℝ 2 μ}
    (h : ∀ j, TendstoUniformlyOn (fun n x => v n x j) (fun x => w x j) l s) (i : ι) :
    TendstoUniformlyOn (fun n x => lp2Matrix μ a (v n x) i) (fun x => lp2Matrix μ a (w x) i) l s := by
  simp only [lp2Matrix,ContinuousLinearMap.pi_apply,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  exact uniform_finset_sum Finset.univ fun j _ =>
    (lp2Multiply μ (a i j)).uniformContinuous.comp_tendstoUniformlyOn (h j)

theorem spatialActionLp2_tendstoUniformlyOn
    (c : StationarySymmetricSystem E ι J) {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S)
    (a : J → B) {v : N → α → List B → ι → Lp ℝ 2 μ} {w : α → List B → ι → Lp ℝ 2 μ}
    (h : ∀ q j, TendstoUniformlyOn (fun n x => v n x q j) (fun x => w x q j) l s) (i : ι) :
    TendstoUniformlyOn (fun n x => c.spatialActionLp2 μ hS hc a (v n x) i)
      (fun x => c.spatialActionLp2 μ hS hc a (w x) i) l s := by
  unfold spatialActionLp2
  simp only [Pi.sub_apply,Finset.sum_apply]
  apply TendstoUniformlyOn.sub
  · exact lp2Matrix_tendstoUniformlyOn μ _ (h []) i
  · exact uniform_finset_sum Finset.univ fun j _ => lp2Matrix_tendstoUniformlyOn μ _ (h [a j]) i

end
end ExtremalKerr.StationarySymmetricSystem
