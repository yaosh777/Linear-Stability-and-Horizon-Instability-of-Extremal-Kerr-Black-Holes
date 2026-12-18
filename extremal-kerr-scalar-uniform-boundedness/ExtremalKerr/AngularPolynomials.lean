import ExtremalKerr.AngularDiagonal
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Monic polynomial eigenfunctions of the conjugated fixed-mode spherical operator. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Polynomial Set

/-- After factoring out `sin(θ)^|m|` and writing `x = cos(θ)`. -/
def jacobiOperator (m : ℤ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := -(1-X^2)*p.derivative.derivative+
    C (2*((m.natAbs:ℝ)+1))*X*p.derivative+C ((m.natAbs:ℝ)*((m.natAbs:ℝ)+1))*p
  map_add' p q := by simp only [derivative_add,mul_add]; ring
  map_smul' c p := by simp only [Polynomial.smul_eq_C_mul,RingHom.id_apply,derivative_C_mul]; ring

theorem jacobiOperator_apply (m : ℤ) (p : ℝ[X]) :
    jacobiOperator m p = -(1-X^2)*p.derivative.derivative+
      C (2*((m.natAbs:ℝ)+1))*X*p.derivative+C ((m.natAbs:ℝ)*((m.natAbs:ℝ)+1))*p := rfl

theorem jacobiOperator_X_pow (m : ℤ) (n : ℕ) :
    jacobiOperator m (X^n) = sphericalValue m n • (X^n : ℝ[X]) -
      ((n:ℝ)*((n:ℝ)-1)) • (X^(n-2) : ℝ[X]) := by
  rcases n with _|n
  · simp [jacobiOperator_apply,sphericalValue,smul_eq_C_mul]
  rcases n with _|n
  · simp [jacobiOperator_apply,sphericalValue,smul_eq_C_mul,map_mul,map_add,map_ofNat]
    ring
  rw [jacobiOperator_apply,derivative_X_pow_succ,derivative_C_mul,derivative_X_pow_succ]
  simp only [sphericalValue,smul_eq_C_mul,Nat.cast_succ,add_tsub_cancel_right,map_mul,map_add,
    map_one,map_ofNat,pow_succ,show n.succ.succ-2 = n by omega]
  ring

theorem jacobiOperator_lower_term (m : ℤ) (n : ℕ) :
    jacobiOperator m (X^n)-sphericalValue m n • (X^n : ℝ[X]) ∈ degreeLT ℝ n := by
  rw [jacobiOperator_X_pow,sub_sub_cancel_left,mem_degreeLT,degree_neg]
  rcases n with _|n
  · simp
  rcases n with _|n
  · simp
  exact (degree_smul_le _ _).trans_lt (by rw [degree_X_pow]; exact_mod_cast (show n+1+1-2 < n+1+1 by omega))

private theorem jacobi_correct_lower (m : ℤ) (n : ℕ) (S : Sequence ℝ)
    (hm : ∀ j < n, (S j).Monic)
    (he : ∀ j < n, jacobiOperator m (S j) = sphericalValue m j • S j)
    (q : ℝ[X]) (hq : q ∈ degreeLT ℝ n) :
    ∃ v ∈ degreeLT ℝ n, jacobiOperator m v-sphericalValue m n • v = q := by
  let A := jacobiOperator m-sphericalValue m n • (LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X])
  let F := S '' Iio n
  have hspan : Submodule.span ℝ F = degreeLT ℝ n := S.span_degreeLT fun j hj => by
    rw [(hm j hj).leadingCoeff]
    exact isUnit_one
  have hq' : q ∈ Submodule.span ℝ F := hspan ▸ hq
  suffices h : ∃ v ∈ Submodule.span ℝ F, A v = q by
    obtain ⟨v,hv,hvA⟩ := h
    exact ⟨v,hspan ▸ hv,hvA⟩
  clear hq
  induction hq' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    let d := sphericalValue m j-sphericalValue m n
    have hd : d ≠ 0 := sub_ne_zero.mpr ((sphericalValue_strictMono m) hj).ne
    refine ⟨d⁻¹ • S j,Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩),?_⟩
    rw [map_smul]
    have hX : A (S j) = d • S j := by
      change jacobiOperator m (S j)-sphericalValue m n • S j = d • S j
      rw [he j hj,sub_smul]
    rw [hX,inv_smul_smul₀ hd]
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add x y hx hy hx' hy' =>
    obtain ⟨v,hv,ev⟩ := hx'
    obtain ⟨w,hw,ew⟩ := hy'
    exact ⟨v+w,Submodule.add_mem _ hv hw,by rw [map_add,ev,ew]⟩
  | smul a x hx hx' =>
    obtain ⟨v,hv,ev⟩ := hx'
    exact ⟨a • v,Submodule.smul_mem _ _ hv,by rw [map_smul,ev]⟩

theorem exists_jacobiPolynomial (m : ℤ) (n : ℕ) :
    ∃ p : ℝ[X], p.Monic ∧ p.degree = n ∧ jacobiOperator m p = sphericalValue m n • p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let s := fun j => if hj : j < n then (ih j hj).choose else X^j
    have hdeg (j : ℕ) : (s j).degree = j := by
      by_cases hj : j < n
      · simp only [s,dite_eq_left hj]
        exact (ih j hj).choose_spec.2.1
      · simp [s,hj]
    let S : Sequence ℝ := ⟨s,hdeg⟩
    obtain ⟨v,hv,hvA⟩ := jacobi_correct_lower m n S
      (fun j hj => by simpa only [S,Sequence, s,dite_eq_left hj] using (ih j hj).choose_spec.1)
      (fun j hj => by simpa only [S,Sequence, s,dite_eq_left hj] using (ih j hj).choose_spec.2.2)
      _ (jacobiOperator_lower_term m n)
    have hvn := mem_degreeLT.mp hv
    have hh : (-v).degree < (X^n : ℝ[X]).degree := by rwa [degree_neg,degree_X_pow]
    refine ⟨X^n-v,?_,?_,?_⟩
    · rw [sub_eq_add_neg]
      exact (monic_X_pow n).add_of_left hh
    · rw [sub_eq_add_neg,degree_add_eq_left_of_degree_lt hh,degree_X_pow]
    · rw [map_sub,smul_sub]
      have h := congrArg (fun z => jacobiOperator m (X^n)-sphericalValue m n • v-z) hvA
      abel_nf at h ⊢
      exact h

def jacobiPolynomial (m : ℤ) (n : ℕ) : ℝ[X] := (exists_jacobiPolynomial m n).choose

theorem jacobiPolynomial_monic (m : ℤ) (n : ℕ) : (jacobiPolynomial m n).Monic :=
  (exists_jacobiPolynomial m n).choose_spec.1

theorem jacobiPolynomial_degree (m : ℤ) (n : ℕ) : (jacobiPolynomial m n).degree = n :=
  (exists_jacobiPolynomial m n).choose_spec.2.1

theorem jacobiPolynomial_eigen (m : ℤ) (n : ℕ) :
    jacobiOperator m (jacobiPolynomial m n) = sphericalValue m n • jacobiPolynomial m n :=
  (exists_jacobiPolynomial m n).choose_spec.2.2

def jacobiSequence (m : ℤ) : Sequence ℝ := ⟨jacobiPolynomial m,jacobiPolynomial_degree m⟩

theorem jacobiSequence_span (m : ℤ) (n : ℕ) :
    Submodule.span ℝ (jacobiSequence m '' Iio n) = degreeLT ℝ n :=
  (jacobiSequence m).span_degreeLT (fun j _ => by
    change IsUnit (jacobiPolynomial m j).leadingCoeff
    rw [(jacobiPolynomial_monic m j).leadingCoeff]
    exact isUnit_one)

def jacobiComplexSequence (m : ℤ) : Sequence ℂ :=
  ⟨fun n => (jacobiPolynomial m n).map Complex.ofRealHom,fun n => by
    rw [degree_map_eq_of_injective Complex.ofReal_injective,jacobiPolynomial_degree]⟩

theorem jacobiComplexSequence_spans (m : ℤ) :
    Submodule.span ℂ (range (jacobiComplexSequence m)) = ⊤ := by
  apply top_unique
  intro p _
  let n := p.natDegree+1
  have hs : Submodule.span ℂ (jacobiComplexSequence m '' Iio n) = degreeLT ℂ n :=
    (jacobiComplexSequence m).span_degreeLT (fun j _ => by
      change IsUnit ((jacobiPolynomial m j).map Complex.ofRealHom).leadingCoeff
      rw [((jacobiPolynomial_monic m j).map Complex.ofRealHom).leadingCoeff]
      exact isUnit_one)
  have hp : p ∈ degreeLT ℂ n := mem_degreeLT.mpr (p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  rw [← hs] at hp
  exact Submodule.span_mono (image_subset_range _ _) hp

end
end ExtremalKerr.AngularSpectral
