import ExtremalKerr.EntirePrimitive
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-! Entire continuation of the radial equation in the logarithmic radius. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter Set Metric
open scoped Topology

abbrev State := ℂ × ℂ

def rhs (q : ℂ → ℂ) (z : ℂ) (u : State) : State := (u.2,-q z*u.1)

theorem rhs_bound {q : ℂ → ℂ} {z : ℂ} {C : ℝ}
    (hC : 1 ≤ C) (hq : ‖q z‖ ≤ C) (u : State) :
    ‖rhs q z u‖ ≤ C*‖u‖ := by
  change max ‖u.2‖ ‖-q z*u.1‖ ≤ _
  rw [norm_mul,norm_neg]
  exact max_le ((norm_snd_le u).trans (le_mul_of_one_le_left (norm_nonneg _) hC))
    (mul_le_mul hq (norm_fst_le u) (norm_nonneg _) (zero_le_one.trans hC))

theorem rhs_hol {q : ℂ → ℂ} {f : ℂ → State} (hq : Differentiable ℂ q)
    (hf : Differentiable ℂ f) : Differentiable ℂ (fun z => rhs q z (f z)) := by
  unfold rhs
  exact hf.snd.prodMk (hq.neg.mul hf.fst)

theorem rhs_sum (q : ℂ → ℂ) (z : ℂ) {k : ℕ} (f : ℕ → State) :
    rhs q z (∑ n ∈ Finset.range k, f n) =
      ∑ n ∈ Finset.range k, rhs q z (f n) := by
  induction k with
  | zero => simp [rhs]
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,← ih]
    ext <;> simp [rhs,mul_add]

def term (q : ℂ → ℂ) (o : ℂ) (u : State) : ℕ → ℂ → State
  | 0 => fun _ => u
  | n+1 => primitive o (fun z => rhs q z (term q o u n z))

theorem term_hol {q : ℂ → ℂ} (hq : Differentiable ℂ q) (o : ℂ) (u : State) :
    ∀ n, Differentiable ℂ (term q o u n)
  | 0 => differentiable_const _
  | n+1 => fun z => (primitive_deriv (rhs_hol hq (term_hol hq o u n)) o z).differentiableAt

theorem term_deriv {q : ℂ → ℂ} (hq : Differentiable ℂ q) (o : ℂ) (u : State)
    (n : ℕ) (z : ℂ) :
    HasDerivAt (term q o u (n+1)) (rhs q z (term q o u n z)) z :=
  primitive_deriv (rhs_hol hq (term_hol hq o u n)) o z

theorem term_estimate {q : ℂ → ℂ} (o : ℂ) (u : State)
    {R C : ℝ} (hC : 1 ≤ C) (hQ : ∀ z ∈ closedBall o R, ‖q z‖ ≤ C) :
    ∀ n z, z ∈ closedBall o R →
      ‖term q o u n z‖ ≤ ‖u‖*C^n*‖z-o‖^n/(n.factorial:ℝ) := by
  intro n
  induction n with
  | zero =>
    intro z hz
    simp [term]
  | succ n ih =>
    intro z hz
    have hc : 0 ≤ C := zero_le_one.trans hC
    let B := C*(‖u‖*C^n/(n.factorial:ℝ))
    have h : ∀ w ∈ closedBall o R, ‖rhs q w (term q o u n w)‖ ≤ B*‖w-o‖^n := by
      intro w hw
      apply ((rhs_bound hC (hQ _ hw) _).trans
        (mul_le_mul_of_nonneg_left (ih w hw) hc)).trans_eq
      unfold B
      ring
    change ‖primitive o (fun w => rhs q w (term q o u n w)) z‖ ≤ _
    apply (primitive_bound hz n h).trans_eq
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ C]
    unfold B
    field_simp

def sumTerms (q : ℂ → ℂ) (o : ℂ) (u : State) (z : ℂ) := ∑' n, term q o u n z

def partialSum (q : ℂ → ℂ) (o : ℂ) (u : State) (n : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range n, term q o u j z

theorem partial_hol {q : ℂ → ℂ} (hq : Differentiable ℂ q) (o : ℂ) (u : State) (n : ℕ) :
    Differentiable ℂ (partialSum q o u n) := fun z =>
  (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.range n) => (term_hol hq o u j z).hasDerivAt)).differentiableAt

theorem partial_deriv {q : ℂ → ℂ} (hq : Differentiable ℂ q) (o : ℂ) (u : State) (n : ℕ) (z : ℂ) :
    HasDerivAt (partialSum q o u (n+1)) (rhs q z (partialSum q o u n z)) z := by
  unfold partialSum
  simp_rw [Finset.sum_range_succ',rhs_sum]
  exact (HasDerivAt.fun_sum
    (fun j (_ : j ∈ Finset.range n) => term_deriv hq o u j z)).add_const u

theorem term_sums {q : ℂ → ℂ} (hq : Differentiable ℂ q) (o : ℂ) (u : State) :
    HasSumLocallyUniformlyOn (term q o u) (sumTerms q o u) univ := by
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall o
  let R' := max 1 R
  have hR' : K ⊆ closedBall o R' := hR.trans (closedBall_subset_closedBall (le_max_right _ _))
  have hr : 0 ≤ R' := zero_le_one.trans (le_max_left _ _)
  obtain ⟨z₀,hz₀,hmax⟩ := (isCompact_closedBall o R').exists_isMaxOn
    ⟨o,mem_closedBall_self hr⟩ hq.continuous.norm.continuousOn
  let C := max 1 ‖q z₀‖
  have hc : 1 ≤ C := le_max_left _ _
  have hc₀ : 0 ≤ C := zero_le_one.trans hc
  have hQ : ∀ z ∈ closedBall o R', ‖q z‖ ≤ C :=
    fun z hz => (hmax hz).trans (le_max_right _ _)
  have hsm := (Real.summable_pow_div_factorial (C*R')).mul_left ‖u‖
  apply (HasSumUniformlyOn.of_norm_le_summable hsm ?_).tendstoUniformlyOn
  intro n z hz
  have he : ‖z-o‖ ≤ R' := mem_closedBall_iff_norm.mp (hR' hz)
  apply (term_estimate o u hc hQ n z (hR' hz)).trans
  calc
    _ ≤ (‖u‖*C^n*R'^n)/(n.factorial:ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he n) (by positivity))
        (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem sumTerms_solves {q : ℂ → ℂ} (hq : Differentiable ℂ q) (o : ℂ) (u : State) :
    let F := sumTerms q o u
    F o = u ∧ ∀ z, HasDerivAt F (rhs q z (F z)) z := by
  let F := sumTerms q o u
  have hsum := term_sums hq o u
  have hconv : TendstoLocallyUniformlyOn (partialSum q o u) F atTop univ := by
    have ht := (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hsum)
    intro V hV z hz
    obtain ⟨N,hN,h⟩ := ht V hV z hz
    exact ⟨N,hN,tendsto_finset_range.eventually h⟩
  have hder := hconv.deriv (Filter.Eventually.of_forall fun n =>
    (partial_hol hq o u n).differentiableOn) isOpen_univ
  have hHol := hconv.differentiableOn
    (Filter.Eventually.of_forall fun n => (partial_hol hq o u n).differentiableOn) isOpen_univ
  refine ⟨?_,?_⟩
  · have he (n) : term q o u n o = if n=0 then u else 0 := by
      cases n <;> simp [term]
    simp [sumTerms,he,tsum_ite_eq]
  · intro z
    have hh := (hHol z (mem_univ _)).differentiableAt (univ_mem : univ ∈ 𝓝 z)
    apply hh.hasDerivAt.congr_deriv
    have hD := (hder.tendsto_at (mem_univ z)).comp (tendsto_add_atTop_nat 1)
    have hF := hconv.tendsto_at (mem_univ z)
    have hc : Continuous (rhs q z) := by unfold rhs; fun_prop
    have hg := hc.continuousAt.tendsto.comp hF
    apply tendsto_nhds_unique hD
    exact hg.congr' (Filter.Eventually.of_forall fun n => (partial_deriv hq o u n z).deriv.symm)

theorem exists_solution {q : ℂ → ℂ} (hq : Differentiable ℂ q) (o : ℂ) (u : State) :
    ∃ F : ℂ → State, F o = u ∧ ∀ z, HasDerivAt F (rhs q z (F z)) z :=
  ⟨sumTerms q o u,(sumTerms_solves hq o u).1,(sumTerms_solves hq o u).2⟩

end
end ExtremalKerr.Radial.Entire
