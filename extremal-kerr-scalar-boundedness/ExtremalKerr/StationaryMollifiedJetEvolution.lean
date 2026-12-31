import ExtremalKerr.BoundedConvolutionJets
import ExtremalKerr.StationaryMollifiedEvolution

/-! Time derivatives of spatial jets of the regularized evolution. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

variable {E B ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι] [Fintype J]
  (μ : Measure E) [IsAddHaarMeasure μ]
  {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Each spatial derivative of a coefficient constant off a closed set is again constant there. -/
theorem iterDirectional_constantOutside (d : B → E) (w : List B)
    {f : E → ℝ} {S : Set E} (hS : IsClosed S) (h : ∃ y : ℝ, ∀ x ∉ S, f x = y) :
    ∃ y : ℝ, ∀ x ∉ S, iterDirectional d w f x = y := by
  induction w with
  | nil => exact h
  | cons a w ih =>
      obtain ⟨y,hy⟩ := ih
      refine ⟨0,fun x hx => ?_⟩
      have he : iterDirectional d w f =ᶠ[nhds x] fun _ => y :=
        Filter.mem_of_superset (hS.isOpen_compl.mem_nhds hx) fun z hz => hy z hz
      change fderiv ℝ (iterDirectional d w f) x (d a) = 0
      rw [he.fderiv_eq,fderiv_const_apply,_root_.zero_apply]

private theorem coefficientConvolution_jetOperator (d : B → E) (w : List B)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {S : Set E} (hS : IsCompact S)
    (hc : ∃ y : ℝ, ∀ x ∉ S, f x = y) :
    ∃ A : (E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ), ∀ (u : E →ᵇ ℝ) (x : E),
      A u x = iterDirectional d w (fun y => f y*boundedConvolution μ hk.continuous hkc u y) x := by
  let deriv (v : List B) := iterDirectional d v f
  let h (v : List B) := iterDirectional_constantOutside d v hS.isClosed hc
  let F (v : List B) := boundedCoefficient hS (iterDirectional_smooth d v hf).continuous (h v).choose_spec
  let J₀ (s : List B) := boundedConvolution μ (iterDirectional_smooth d s hk).continuous
    (iterDirectional_hasCompactSupport d s hkc)
  let term (p : List B × List B) :=
    (ContinuousLinearMap.mul ℝ (E →ᵇ ℝ) (F p.1)).comp (J₀ p.2)
  let A := term ([],w)+((leibnizSplits w).map term).sum
  refine ⟨A,fun u x => ?_⟩
  let ev := (BoundedContinuousFunction.evalCLM ℝ x).comp
    (ContinuousLinearMap.apply ℝ (E →ᵇ ℝ) u)
  change ev A = _
  rw [iterDirectional_mul d w hf (boundedConvolution_smooth μ hk hkc u) x]
  have ht (p : List B × List B) : ev (term p) =
      deriv p.1 x*iterDirectional d p.2 (fun y => boundedConvolution μ hk.continuous hkc u y) x := by
    change deriv p.1 x*J₀ p.2 u x = _
    rw [iterDirectional_boundedConvolution_kernel μ hk hkc]
  simp only [A,map_add,map_list_sum,List.map_map,Function.comp_def,ht]
  rfl

/-- For each fixed kernel, every spatial derivative of the generator
is represented by a bounded operator on the original Banach space. -/
theorem exists_mollifiedGenerator_jetOperator (c : StationarySymmetricSystem E ι J)
    {S : Set E} (hS : IsCompact S) (hc : c.ConstantOutside S) (d : B → E) (w : List B) :
    ∃ A : (ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ), ∀ (u : ι → E →ᵇ ℝ) (x : E) (i : ι),
      A u i x = iterDirectional d w (fun y => c.mollifiedGenerator μ hk hkc hS hc u i y) x := by
  have hInv (i j : ι) : ∃ y : ℝ, ∀ x ∉ S, c.inverseMass x i j = y :=
    ⟨(1 : Matrix ι ι ℝ) i j, fun x hx => by simp [inverseMass,hc.mass_eq_one x hx]⟩
  choose A hA using fun i j : ι =>
    coefficientConvolution_jetOperator μ hk hkc d w (c.inverseMass_smooth i j) hS (hInv i j)
  let P := c.mollifiedSpatialOperator μ hk hkc hS hc
  let T : (ι → E →ᵇ ℝ) →L[ℝ] (ι → E →ᵇ ℝ) := ContinuousLinearMap.pi fun i =>
    ∑ j, (A i j).comp
      ((ContinuousLinearMap.proj j : (ι → E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ)).comp P)
  refine ⟨T,fun u x i => ?_⟩
  let ev : (E →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  have hT (y : E) : c.mollifiedGenerator μ hk hkc hS hc u i y =
      ∑ j, c.inverseMass y i j * boundedConvolution μ hk.continuous hkc (P u j) y :=
    congrFun (c.mollifiedGenerator_apply μ hk hkc hS hc u y) i
  have hSmooth (j : ι) : ContDiff ℝ ∞
      (fun y => c.inverseMass y i j * boundedConvolution μ hk.continuous hkc (P u j) y) :=
    (c.inverseMass_smooth i j).mul (boundedConvolution_smooth μ hk hkc (P u j))
  rw [funext hT,iterDirectional_sum d w hSmooth Finset.univ]
  change ev (T u i) = _
  simp only [T,ContinuousLinearMap.pi_apply,_root_.sum_apply,_root_.map_sum,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  exact Finset.sum_congr rfl fun j _ => hA i j (P u j) x

/-- A regularized trajectory with smooth compact initial data has
spatial jets that are differentiable in the same Banach space. Their
time derivatives are the corresponding spatial derivatives of the
generator applied to the trajectory. -/
theorem exists_mollifiedEvolution_jet (c : StationarySymmetricSystem E ι J) {S : Set E}
    (hS : IsCompact S) (hc : c.ConstantOutside S) (d : B → E) (w : List B)
    {u : ℝ → ι → E →ᵇ ℝ} (hu : ∀ t, HasDerivAt u (c.mollifiedGenerator μ hk hkc hS hc (u t)) t)
    (h0 : ∀ i, ContDiff ℝ ∞ (u 0 i : E → ℝ)) (h0c : ∀ i, HasCompactSupport (u 0 i : E → ℝ)) :
    ∃ v dv : ℝ → ι → E →ᵇ ℝ,
      (∀ t, HasDerivAt v (dv t) t) ∧
      (∀ t i x, v t i x = iterDirectional d w (u t i : E → ℝ) x) ∧
      ∀ t i x, dv t i x =
        iterDirectional d w (fun y => c.mollifiedGenerator μ hk hkc hS hc (u t) i y) x := by
  let G := c.mollifiedGenerator μ hk hkc hS hc
  obtain ⟨A,hA⟩ := c.exists_mollifiedGenerator_jetOperator μ hk hkc hS hc d w
  let v₀ (i : ι) := boundedSpatialJet d w (u 0 i) (h0 i) (h0c i)
  let v (t : ℝ) := v₀+A (∫ s in 0..t, u s)
  have huc : Continuous u := (show Differentiable ℝ u from fun t => (hu t).differentiableAt).continuous
  refine ⟨v,fun t => A (u t),fun t => ?_,fun t i x => ?_,fun t i x => hA (u t) x i⟩
  · have ht : HasDerivAt (fun t => ∫ s in 0..t, u s) (u t) t :=
      intervalIntegral.integral_hasDerivAt_right (huc.intervalIntegrable 0 t)
        huc.stronglyMeasurable.stronglyMeasurableAtFilter huc.continuousAt
    exact (A.hasFDerivAt.comp_hasDerivAt t ht).const_add v₀
  · let q := ∫ s in 0..t, u s
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu s)
      ((G.continuous.comp huc).intervalIntegrable 0 t)
    change (∫ s in 0..t, G (u s)) = u t-u 0 at hi
    rw [G.intervalIntegral_comp_comm (huc.intervalIntegrable 0 t)] at hi
    have hre : u t = u 0 + G q := by
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp hi.symm
    have hg : ContDiff ℝ ∞ (fun y => G q i y) := by
      have hG (y : E) : G q i y = ∑ j, c.inverseMass y i j *
          boundedConvolution μ hk.continuous hkc (c.mollifiedSpatialOperator μ hk hkc hS hc q j) y :=
        congrFun (c.mollifiedGenerator_apply μ hk hkc hS hc q y) i
      simp_rw [hG]
      exact ContDiff.sum fun j _ => (c.inverseMass_smooth i j).mul
        (boundedConvolution_smooth μ hk hkc (c.mollifiedSpatialOperator μ hk hkc hS hc q j))
    change v₀ i x+A q i x = _
    rw [hre]
    change v₀ i x+A q i x = iterDirectional d w (fun y => u 0 i y+G q i y) x
    rw [iterDirectional_add d w (h0 i) hg, hA q x i]
    rfl

end
end ExtremalKerr.StationarySymmetricSystem
