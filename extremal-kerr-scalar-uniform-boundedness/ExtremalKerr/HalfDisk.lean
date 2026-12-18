import ExtremalKerr.Retarded
import Mathlib.Analysis.Complex.AbsMax

/-!
# The upper half-disk estimate for a normalized finite angular response

The weight R² − z² cancels the loss of one power of the height on the
arc.  The same estimate applies to differences of finite projections.
-/

namespace ExtremalKerr.Projection
noncomputable section
open Complex Set Filter Topology
open scoped ComplexConjugate

def disk (R : ℝ) : Set ℂ := {z | 0 < z.im ∧ ‖z‖ < R}
def cap (R : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ ≤ R}
def edge (R : ℝ) (z : ℂ) := (R:ℂ)^2 - z^2

variable {R C : ℝ} {z : ℂ} {f : ℂ → ℂ}

theorem disk_open (R : ℝ) : IsOpen (disk R) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_norm continuous_const)

theorem cap_closed (R : ℝ) : IsClosed (cap R) :=
  (isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_norm continuous_const)

theorem disk_closure (R : ℝ) : closure (disk R) ⊆ cap R :=
  closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.le⟩) (cap_closed R)

theorem edge_arc (hz : 0 ≤ z.im) (hn : ‖z‖ = R) : ‖edge R z‖ = 2*R*z.im := by
  have hs : z - conj z = 2 * (z.im : ℂ) * I := by
    apply Complex.ext <;> simp
    ring
  have he : edge R z = -(z * (z - conj z)) := by
    unfold edge
    rw [← hn, ← Complex.mul_conj']
    ring
  rw [he, norm_neg, norm_mul, hs, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz, norm_ofNat, hn]
  ring

theorem edge_upper (hz : z ∈ cap R) : ‖edge R z‖ ≤ 2*R^2 := by
  have hp := (norm_nonneg z).trans hz.2
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz.2 2]

theorem edge_lower (hz : 2*‖z‖ ≤ R) : R^2/2 ≤ ‖edge R z‖ := by
  have hp : 0 ≤ R := by linarith [norm_nonneg z]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  nlinarith [sq_nonneg ‖z‖,pow_le_pow_left₀ (show 0 ≤ 2*‖z‖ by positivity) hz 2]

structure BoundaryControl (R C : ℝ) (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f (disk R)
  cont : ContinuousOn f (cap R)
  diameter : ∀ z : ℂ, z.im = 0 → ‖z‖ ≤ R → ‖f z‖ ≤ C
  arc : ∀ z : ℂ, 0 < z.im → ‖z‖ = R → z.im * ‖f z‖ ≤ R * C

theorem BoundaryControl.front (h : BoundaryControl R C f) (hp : 0 < R)
    (hz : z ∈ frontier (disk R)) : ‖edge R z * f z‖ ≤ 2*R^2*C := by
  have hm := disk_closure R hz.1
  rw [norm_mul]
  rcases hm.1.eq_or_lt with hi|hi
  · exact mul_le_mul (edge_upper hm) (h.diameter z hi.symm hm.2) (norm_nonneg _) (by positivity)
  have he : ‖z‖ = R := hm.2.eq_or_lt.resolve_right (fun hlt =>
    hz.2 ((disk_open R).interior_eq.symm ▸ (show z ∈ disk R from ⟨hi,hlt⟩)))
  rw [edge_arc hi.le he,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.arc z hi he) (by positivity : 0 ≤ 2*R)).trans_eq (by ring)

theorem BoundaryControl.estimate (h : BoundaryControl R C f) (hp : 0 < R) (hc : 0 ≤ C)
    (hi : 0 ≤ z.im) (hz : 2*‖z‖ ≤ R) : ‖f z‖ ≤ 4*C := by
  have hn : ‖z‖ < R := by linarith
  rcases hi.eq_or_lt with he|he
  · linarith [h.diameter z he.symm hn.le]
  have hb : Bornology.IsBounded (disk R) :=
    (Metric.isBounded_ball (x := (0:ℂ)) (r := R)).subset fun w hw =>
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw.2)
  have hd : Differentiable ℂ (edge R) := by unfold edge; fun_prop
  have hf : DiffContOnCl ℂ (fun w => edge R w * f w) (disk R) :=
    ⟨hd.differentiableOn.mul h.hol,hd.continuous.continuousOn.mul (h.cont.mono (disk_closure R))⟩
  have hu := norm_le_of_forall_mem_frontier_norm_le hb hf
    (fun _ hw => h.front hp hw) (subset_closure (show z ∈ disk R from ⟨he,hn⟩))
  rw [norm_mul] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^2/2)
  exact ((mul_le_mul_of_nonneg_right (edge_lower hz) (norm_nonneg _)).trans hu).trans_eq (by ring)

end
end ExtremalKerr.Projection
