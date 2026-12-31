import ExtremalKerr.EndpointSolution

/-! A common Volterra cutoff and uniform convergence for a family of endpoint solutions. -/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set Filter Metric
open scoped BoundedContinuousFunction Topology Classical

structure VolterraFamily {X : Type*} (S : Set X) (s : ℝ) where
  b : X → ℂ
  c : X → ℂ
  lam : X → ℂ
  cutoff : 1 ≤ s
  damping : ∀ p ∈ S, -1 ≤ (b p).im
  cost : ∀ p ∈ S, integralCost (b p) (c p) (lam p) ≤ s

namespace VolterraFamily

variable {X : Type*} {S : Set X} {s : ℝ} (F : VolterraFamily S s)

def step (p : S) := iterate F.cutoff (F.damping p p.property) (F.c p) (F.lam p)

theorem step_contracting (p : S) : ContractingWith (1/2 : NNReal) (F.step p) :=
  iterate_contraction F.cutoff (F.damping p p.property) (F.cost p p.property)

def approximant (n : ℕ) (p : S) : Amplitude s := (F.step p)^[n] 0

def amplitude (p : S) : Amplitude s := (F.step_contracting p).fixedPoint (F.step p)

theorem amplitude_fixed (p : S) (z : region s) :
    F.amplitude p z = 1 - solutionIntegral (F.b p) (F.c p) (F.lam p) (F.amplitude p) z := by
  exact (congrArg (fun f : Amplitude s => f z) (F.step_contracting p).fixedPoint_isFixedPt.eq).symm

theorem approximant_succ (p : S) (n : ℕ) (z : region s) :
    F.approximant (n+1) p z = 1 - solutionIntegral (F.b p) (F.c p) (F.lam p) (F.approximant n p) z := by
  unfold approximant
  rw [Function.iterate_succ_apply']
  rfl

theorem amplitude_norm_le (p : S) : ‖F.amplitude p‖ ≤ 2 :=
  amplitude_norm F.cutoff (F.damping p p.property) (F.cost p p.property) (F.amplitude_fixed p)

theorem step_norm_le (p : S) (f : Amplitude s) : ‖F.step p f‖ ≤ 1 + (1/2)*‖f‖ := by
  have ho : operatorNorm s (F.b p) (F.c p) (F.lam p) ≤ 1/2 := by
    rw [operatorNorm,div_le_iff₀ (by linarith [F.cutoff])]
    linarith [F.cost p p.property]
  have hconst : ‖BoundedContinuousFunction.const (region s) (1:ℂ)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).2 fun _ => by simp
  unfold step iterate
  exact (norm_sub_le _ _).trans (add_le_add hconst
    ((op_norm F.cutoff (F.damping p p.property) f).trans (mul_le_mul_of_nonneg_right ho (norm_nonneg _))))

theorem approximant_norm_le (p : S) (n : ℕ) : ‖F.approximant n p‖ ≤ 2 := by
  induction n with
  | zero => simp [approximant]
  | succ n ih =>
    simp only [approximant,Function.iterate_succ_apply']
    have h := F.step_norm_le p (F.approximant n p)
    exact h.trans (by linarith)

theorem approximation_error (p : S) (n : ℕ) :
    dist (F.approximant n p) (F.amplitude p) ≤ 2*(1/2:ℝ)^n := by
  have h := (F.step_contracting p).apriori_dist_iterate_fixedPoint_le 0 n
  change dist (F.approximant n p) (F.amplitude p) ≤ dist 0 (F.step p 0)*(1/2:ℝ)^n/(1-1/2) at h
  have h₁ : dist 0 (F.step p 0) ≤ 1 := by
    rw [dist_zero_left]
    simpa only [norm_zero,mul_zero,add_zero] using F.step_norm_le p 0
  calc
    _ ≤ dist 0 (F.step p 0)*(1/2:ℝ)^n/(1-1/2) := h
    _ ≤ 1*(1/2:ℝ)^n/(1-1/2) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by norm_num)
    _ = _ := by ring

def evaluate (f : S → Amplitude s) (z : X → ℂ) (p : X) : ℂ :=
  if hp : p ∈ S then extended (f ⟨p,hp⟩) (z p) else 0

theorem evaluate_at {f : S → Amplitude s} {z : X → ℂ} {p : X}
    (hp : p ∈ S) (hz : z p ∈ region s) :
    evaluate f z p = f ⟨p,hp⟩ ⟨z p,hz⟩ := by simp only [evaluate,dite_eq_left hp,extended,dite_eq_left hz]

theorem evaluate_converges {U : Set X} {z : X → ℂ} (hUS : U ⊆ S) (hz : MapsTo z U (region s)) :
    TendstoUniformlyOn (fun n => evaluate (F.approximant n) z) (evaluate F.amplitude z) atTop U := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hl : Tendsto (fun n : ℕ => 2*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul 2
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn p hp
  rw [evaluate_at (hUS hp) (hz hp),evaluate_at (hUS hp) (hz hp)]
  apply lt_of_le_of_lt _ hn
  let w : region s := ⟨z p,hz hp⟩
  let P : S := ⟨p,hUS hp⟩
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := F.amplitude P) (g := F.approximant n P) w).trans
    (by rw [dist_comm]; exact F.approximation_error P n)

end VolterraFamily

end
end ExtremalKerr.Radial.Endpoint
