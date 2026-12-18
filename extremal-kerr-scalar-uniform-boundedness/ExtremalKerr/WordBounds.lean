import Mathlib.Data.Set.Finite.List
import ExtremalKerr.RotationJet
import ExtremalKerr.SphereTrace

/-! # Control of every differentiated field by the sum of energies -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

/-- Only the number of differentiations is truncated. -/
abbrev Words (n : ℕ) := {l : Word // l.length ≤ n}

instance (n : ℕ) : Fintype (Words n) := (List.finite_length_le Dir n).fintype

def family (U : Fields) (n : ℕ) (j : Words n) := U j.val

def total (U : Fields) (n : ℕ) (x : Event) := √(System.squares (family U n) x)

variable {M r θ a w v q p b : ℝ} {U : Fields} {n : ℕ} {x : Event}

theorem total_nonneg (U : Fields) (n : ℕ) (x : Event) : 0 ≤ total U n x :=
  Real.sqrt_nonneg _

theorem total_sq (U : Fields) (n : ℕ) (x : Event) :
    total U n x ^ 2 = System.squares (family U n) x := by
  refine Real.sq_sqrt (Finset.sum_nonneg fun j _ => ?_)
  unfold size
  positivity

theorem scalar_size (U : Fields) (l : Word) (hl : l.length ≤ n) (x : Event) :
    size x.2.1 ((U l).w x) ((U l).v x) ((U l).q x) ((U l).b x) ≤ total U n x ^ 2 := by
  rw [total_sq]
  unfold System.squares
  exact Finset.single_le_sum (f := fun j : Words n =>
    size x.2.1 ((family U n j).w x) ((family U n j).v x)
      ((family U n j).q x) ((family U n j).b x))
    (fun j _ => by unfold size; positivity) (Finset.mem_univ (⟨l,hl⟩ : Words n))

theorem action_bound (i : Dir) (hM : 0 < M) (hr : M < r) (hp : p = sin θ*b)
    (hθ : sin θ ≠ 0) {z : ℝ} (hz : 0 ≤ z) (he : size r w v q b ≤ z^2) :
    |action i θ a w v q p| ≤ (1/M+2)*z := by
  unfold size at he
  have hu : 0 ≤ r^2*w^2 := by positivity
  have hv : 0 ≤ r^2*v^2 := by positivity
  have hc (s : ℝ) (hs : r^2*s^2 ≤ z^2) : |s| ≤ (1/M+2)*z := by
    have ht : |r*s| ≤ z := by
      apply le_of_sq_le_sq _ hz
      rwa [sq_abs,mul_pow]
    rw [abs_mul,abs_of_pos (hM.trans hr)] at ht
    have h₀ := (mul_le_mul_of_nonneg_right hr.le (abs_nonneg s)).trans ht
    have h₁ : |s| ≤ 1/M*z := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hM,mul_comm]
      exact h₀
    linarith
  have hq : |q| ≤ z := by
    apply le_of_sq_le_sq _ hz
    rw [sq_abs]
    linarith only [he,hu,hv,sq_nonneg b]
  have hb : |b| ≤ z := by
    apply le_of_sq_le_sq _ hz
    rw [sq_abs]
    linarith only [he,hu,hv,sq_nonneg q]
  have hd : 2*z ≤ (1/M+2)*z := by
    rw [add_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hl (s : ℝ) (hs : |s| ≤ 1) : |s*q| ≤ z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hq
  have hk (s : ℝ) (hs : |s| ≤ 1) : |s*(cos θ/sin θ)*p| ≤ z := by
    rw [hp,show s*(cos θ/sin θ)*(sin θ*b) = s*(cos θ*b) by field_simp,abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hs).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)).trans hb)
  cases i
  · exact hc w (by linarith only [he,hv,sq_nonneg q,sq_nonneg b])
  · exact hc v (by linarith only [he,hu,sq_nonneg q,sq_nonneg b])
  · apply (abs_sub _ _).trans
    linarith only [hl _ (abs_cos_le_one a),hk _ (abs_sin_le_one a),hd]
  · apply (abs_add_le _ _).trans
    linarith only [hl _ (abs_sin_le_one a),hk _ (abs_cos_le_one a),hd]
  · simp only [action,hp,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)).trans
      (hb.trans (by linarith))

theorem Tower.bound (h : Tower M U) (hM : 0 < M) (i : Dir) (l : Word)
    (hl : l.length ≤ n) (hx : x ∈ exterior M) :
    |val U (i::l) x| ≤ (1/M+2)*total U n x := by
  have hs := (sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2).ne'
  have hp : (U l).p x = sin x.2.2.1*(U l).b x := by
    have hb : (U l).b x = (U l).p x / sin x.2.2.1 := (h.local_jet l hx).bval
    rw [hb,mul_div_cancel₀ _ hs]
  rw [h.derivative i l hx]
  exact action_bound i hM hx.2.1 hp hs (total_nonneg _ _ _) (scalar_size U l hl x)

end
end ExtremalKerr.Chart.Energy.Frame
