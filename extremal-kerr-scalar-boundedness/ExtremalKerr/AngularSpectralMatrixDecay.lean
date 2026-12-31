import ExtremalKerr.AngularBandwidth
import Mathlib.Analysis.PSeries

/-! Polynomial bounds for matrix elements of the Kerr angular multiplier. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex
open scoped ENNReal InnerProductSpace

private def degreeWeight (n : ℕ) : ℝ := 1+n

private theorem degreeWeight_pos (n : ℕ) : 0 < degreeWeight n := by
  unfold degreeWeight
  positivity

private theorem degreeWeight_one_le (n : ℕ) : 1 ≤ degreeWeight n :=
  le_add_of_nonneg_right (Nat.cast_nonneg n)

private theorem sphericalValue_le_degreeWeight (m : ℤ) (n : ℕ) :
    sphericalValue m n ≤ (1+(m.natAbs:ℝ))^2*(degreeWeight n)^2 := by
  have h : (m.natAbs:ℝ)+n+1 ≤ (1+(m.natAbs:ℝ))*degreeWeight n := by
    unfold degreeWeight
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m.natAbs) (Nat.cast_nonneg (α := ℝ) n)]
  calc
    sphericalValue m n ≤ ((1+(m.natAbs:ℝ))*degreeWeight n)^2 := by
      rw [sphericalValue,pow_two]
      exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans h) h
        (by positivity) (mul_nonneg (by positivity) (degreeWeight_pos n).le)
    _ = _ := by ring

private theorem degreeWeight_sq_le_sphericalValue (m : ℤ) (n : ℕ) :
    (degreeWeight n)^2 ≤ 2*(1+sphericalValue m n) := by
  have hh : (n:ℝ)*((n:ℝ)+1) ≤ sphericalValue m n := by
    unfold sphericalValue
    have h : (n:ℝ) ≤ (m.natAbs:ℝ)+n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h' : (n:ℝ)+1 ≤ (m.natAbs:ℝ)+n+1 := by linarith only [h]
    exact mul_le_mul h h' (by positivity) (by positivity)
  unfold degreeWeight
  nlinarith only [hh,sq_nonneg (n:ℝ)]

/-- Multiplication by cosine squared preserves each polynomial
coordinate bound because its matrix has bandwidth two. -/
private theorem cosineSquared_weight_bound (m : ℤ) (p : ℕ) {A : ℝ}
    {u : AngularCoefficients} (hA : 0 ≤ A)
    (hu : ∀ n, (degreeWeight n)^p*‖u n‖ ≤ A) (n : ℕ) :
    (degreeWeight n)^p*‖coefficientCosineSquared m u n‖ ≤ (5*3^p)*A := by
  have hCard : (Finset.Icc (n-2) (n+2)).card ≤ 5 := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ (degreeWeight n)^p*∑ j ∈ Finset.Icc (n-2) (n+2), ‖u j‖ :=
      mul_le_mul_of_nonneg_left (coefficientCosineSquared_coordinate_bound m u n)
        (pow_nonneg (degreeWeight_pos n).le _)
    _ = ∑ j ∈ Finset.Icc (n-2) (n+2), (degreeWeight n)^p*‖u j‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _j ∈ Finset.Icc (n-2) (n+2), (3:ℝ)^p*A := by
      apply Finset.sum_le_sum
      intro j hj
      have hn : n ≤ j+2 := by have hl := (Finset.mem_Icc.mp hj).1; omega
      have hDeg : degreeWeight n ≤ 3*degreeWeight j := by
        have hh : (n:ℝ) ≤ (j:ℝ)+2 := by exact_mod_cast hn
        unfold degreeWeight
        linarith only [hh,Nat.cast_nonneg (α := ℝ) j]
      calc
        _ ≤ (3*degreeWeight j)^p*‖u j‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (degreeWeight_pos n).le hDeg p) (norm_nonneg _)
        _ = (3:ℝ)^p*((degreeWeight j)^p*‖u j‖) := by rw [mul_pow,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hu j) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)

/-- Arbitrary polynomial coefficient weights of an angular eigenvector
are controlled polynomially in the eigenvalue and the perturbation. -/
theorem angularEigenvector_coefficient_power_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (σ ν : ℂ) (u : AngularCoefficients) (hu : SphericalDomain m u),
      sphericalOperator m u hu+σ • coefficientCosineSquared m u = ν • u →
      ∀ n : ℕ, (1+(n:ℝ))^(2*N)*‖u n‖ ≤ C*(1+‖ν‖+‖σ‖)^N*‖u‖ := by
  induction N with
  | zero =>
    refine ⟨1,one_pos,fun m σ ν u hu hEig n => ?_⟩
    simpa only [Nat.mul_zero,pow_zero,mul_one,one_mul] using
      lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) u n
  | succ N ih =>
    obtain ⟨C,hC,hPrev⟩ := ih
    let T : ℝ := 5*3^(2*N)
    refine ⟨2*(1+T)*C,by positivity,?_⟩
    intro m σ ν u hu he n
    let E := 1+‖ν‖+‖σ‖
    let B := C*E^N*‖u‖
    have hB : 0 ≤ B := by unfold B E; positivity
    have hU (j : ℕ) : (degreeWeight j)^(2*N)*‖u j‖ ≤ B := hPrev m σ ν u hu he j
    have hPot := cosineSquared_weight_bound m (2*N) hB hU n
    have hEq := congrArg (fun v : AngularCoefficients => v n) he
    change (sphericalValue m n:ℂ)*u n+σ*coefficientCosineSquared m u n = ν*u n at hEq
    have hDiag : sphericalValue m n*‖u n‖ ≤ ‖ν‖*‖u n‖+‖σ‖*‖coefficientCosineSquared m u n‖ := by
      calc
        _ = ‖(sphericalValue m n:ℂ)*u n‖ := by rw [norm_mul,Complex.norm_of_nonneg (sphericalValue_nonneg m n)]
        _ = ‖ν*u n-σ*coefficientCosineSquared m u n‖ := by rw [eq_sub_of_add_eq hEq]
        _ ≤ _ := by simpa only [norm_mul] using norm_sub_le (ν*u n) (σ*coefficientCosineSquared m u n)
    have hStep : (degreeWeight n)^2*‖u n‖ ≤
        2*((1+‖ν‖)*‖u n‖+‖σ‖*‖coefficientCosineSquared m u n‖) := by
      have hh := mul_le_mul_of_nonneg_right (degreeWeight_sq_le_sphericalValue m n) (norm_nonneg (u n))
      linarith only [hh,hDiag]
    have hCoeff : (1+‖ν‖)+‖σ‖*T ≤ (1+T)*E := by
      unfold E
      have hT : 0 ≤ T := by unfold T; positivity
      nlinarith only [norm_nonneg σ,mul_nonneg hT (norm_nonneg ν),hT]
    change (degreeWeight n)^(2*(N+1))*‖u n‖ ≤ (2*(1+T)*C)*E^(N+1)*‖u‖
    calc
      _ = (degreeWeight n)^(2*N)*((degreeWeight n)^2*‖u n‖) := by rw [Nat.mul_add,Nat.mul_one,pow_add,mul_assoc]
      _ ≤ (degreeWeight n)^(2*N)*(2*((1+‖ν‖)*‖u n‖+‖σ‖*‖coefficientCosineSquared m u n‖)) :=
        mul_le_mul_of_nonneg_left hStep (pow_nonneg (degreeWeight_pos n).le _)
      _ = 2*((1+‖ν‖)*((degreeWeight n)^(2*N)*‖u n‖)+
          ‖σ‖*((degreeWeight n)^(2*N)*‖coefficientCosineSquared m u n‖)) := by ring
      _ ≤ 2*((1+‖ν‖)*B+‖σ‖*(T*B)) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hU n) (by positivity))
            (mul_le_mul_of_nonneg_left hPot (norm_nonneg σ))) (by positivity)
      _ = 2*(((1+‖ν‖)+‖σ‖*T)*B) := by ring
      _ ≤ 2*(((1+T)*E)*B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoeff hB) (by positivity)
      _ = _ := by unfold B; rw [pow_succ]; ring

private def inverseDegree : AngularCoefficients :=
  ⟨fun n => ((degreeWeight n)⁻¹:ℝ),by
    apply memℓp_gen
    have hs : Summable (fun n : ℕ => (1+(n:ℝ))⁻¹ ^ (2:ℕ)) := by
      have hP := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
      apply (hP.comp_injective Nat.succ_injective).congr
      intro n
      simp only [Function.comp_apply,Nat.cast_succ,add_comm,inv_pow]
    apply hs.congr
    intro n
    rw [Complex.norm_of_nonneg (inv_nonneg.mpr (degreeWeight_pos n).le),ENNReal.toReal_ofNat,Real.rpow_two]
    rfl⟩

private theorem norm_le_inverseDegree {A : ℝ} (hA : 0 ≤ A)
    {f : ℕ → ℂ} (hf : ∀ n, degreeWeight n*‖f n‖ ≤ A) :
    ∀ n, ‖f n‖ ≤ ‖((A:ℂ) • inverseDegree : AngularCoefficients) n‖ := by
  intro n
  have hN : ‖f n‖ ≤ A/degreeWeight n :=
    (le_div_iff₀ (degreeWeight_pos n)).mpr (by rw [mul_comm]; exact hf n)
  have he : ‖((A:ℂ) • inverseDegree : AngularCoefficients) n‖ = A/degreeWeight n := by
    change ‖(A:ℂ)*(((degreeWeight n)⁻¹:ℝ):ℂ)‖ = _
    rw [norm_mul,Complex.norm_of_nonneg hA,Complex.norm_of_nonneg (inv_nonneg.mpr (degreeWeight_pos n).le),
      div_eq_mul_inv]
  exact hN.trans_eq he.symm

private theorem angularGraph_norm_bound {A : ℝ} (hA : 0 ≤ A) {u : AngularCoefficients}
    (hu : ∀ n, degreeWeight n*‖u n‖ ≤ A) : ‖u‖ ≤ A*‖inverseDegree‖ := by
  have h := lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0) (norm_le_inverseDegree hA hu)
  rwa [norm_smul,Complex.norm_of_nonneg hA] at h

set_option maxHeartbeats 1400000 in
/-- One application of the shifted angular operator uses two powers
of the polynomial coefficient bound. -/
private theorem angularGraph_step (m : ℤ) (σ τ : ℝ) (p : ℕ) (hp : 1 ≤ p) {A : ℝ}
    (hA : 0 ≤ A) (hτ : |τ| ≤ 1) {u : AngularCoefficients}
    (hu : ∀ n, (degreeWeight n)^(p+2)*‖u n‖ ≤ A) :
    ∃ hDom : SphericalDomain m u, ∀ n,
      (degreeWeight n)^p*‖(sphericalOperator m u hDom+(τ:ℂ) • u+
        (σ:ℂ) • coefficientCosineSquared m u) n‖ ≤
      (2+5*3^p)*((1+(m.natAbs:ℝ))^2*(1+|σ|))*A := by
  let M := (1+(m.natAbs:ℝ))^2
  let L : ℝ := 5*3^p
  have hM : 1 ≤ M := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hWeight (n : ℕ) {q : ℕ} (hq : q ≤ p+2) : (degreeWeight n)^q*‖u n‖ ≤ A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (degreeWeight_one_le n) hq) (norm_nonneg _)).trans (hu n)
  have hDiag (q n : ℕ) (hq : q+2 ≤ p+2) :
      (degreeWeight n)^q*‖(sphericalValue m n:ℂ)*u n‖ ≤ M*A := calc
    _ = (degreeWeight n)^q*(sphericalValue m n*‖u n‖) := by
      rw [norm_mul,Complex.norm_of_nonneg (sphericalValue_nonneg m n)]
    _ ≤ (degreeWeight n)^q*((M*(degreeWeight n)^2)*‖u n‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sphericalValue_le_degreeWeight m n) (norm_nonneg _))
        (pow_nonneg (degreeWeight_pos n).le _)
    _ = M*((degreeWeight n)^(q+2)*‖u n‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hWeight n hq) hM₀
  have hDWeight (n : ℕ) : degreeWeight n*‖(sphericalValue m n:ℂ)*u n‖ ≤ M*A := by
    simpa only [pow_one] using hDiag 1 n (by omega)
  have hDom : SphericalDomain m u :=
    (lp.memℓp (((M*A:ℝ):ℂ) • inverseDegree)).norm.mono (norm_le_inverseDegree (mul_nonneg hM₀ hA) hDWeight)
  refine ⟨hDom,fun n => ?_⟩
  have hC := cosineSquared_weight_bound m p hA (fun j => hWeight j (by omega)) n
  simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,sphericalOperator_apply]
  change (degreeWeight n)^p*‖(sphericalValue m n:ℂ)*u n+(τ:ℂ)*u n+
      (σ:ℂ)*coefficientCosineSquared m u n‖ ≤ (2+L)*(M*(1+|σ|))*A
  calc
    _ ≤ (degreeWeight n)^p*(‖(sphericalValue m n:ℂ)*u n‖+‖(τ:ℂ)*u n‖+
        ‖(σ:ℂ)*coefficientCosineSquared m u n‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
        (pow_nonneg (degreeWeight_pos n).le _)
    _ = (degreeWeight n)^p*‖(sphericalValue m n:ℂ)*u n‖+|τ| *((degreeWeight n)^p*‖u n‖)+
        |σ| *((degreeWeight n)^p*‖coefficientCosineSquared m u n‖) := by
      rw [norm_mul (τ:ℂ),norm_mul (σ:ℂ),Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      ring
    _ ≤ M*A+A+|σ| *(L*A) := by
      refine add_le_add (add_le_add (hDiag p n le_rfl) ?_) (mul_le_mul_of_nonneg_left hC (abs_nonneg _))
      exact (mul_le_mul_of_nonneg_left (hWeight n (by omega)) (abs_nonneg τ)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ hA)
    _ ≤ _ := by
      have hL : 0 ≤ L := by unfold L; positivity
      have hML : L ≤ M*L := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hL
      have hCoeff : M+1+|σ| *L ≤ (2+L)*(M*(1+|σ|)) := by
        nlinarith only [hM,hM₀,hL,hML,abs_nonneg σ,mul_nonneg hM₀ (abs_nonneg σ),
          mul_le_mul_of_nonneg_left hML (abs_nonneg σ)]
      calc
        _ = (M+1+|σ| *L)*A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff hA

/-- Move powers of a symmetric shifted angular operator onto a vector
with polynomially decaying spherical coordinates. -/
private theorem angularEigenvector_weighted_pair (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (σ α τ : ℝ) (u : AngularCoefficients) (hu : SphericalDomain m u),
      |τ| ≤ 1 → sphericalOperator m u hu+(σ:ℂ) • coefficientCosineSquared m u = (α:ℂ) • u →
      ∀ (w : AngularCoefficients) (A : ℝ), 0 ≤ A →
        (∀ n, (degreeWeight n)^(2*N+1)*‖w n‖ ≤ A) →
        |α+τ| ^N*‖⟪u,w⟫_ℂ‖ ≤ C*((1+(m.natAbs:ℝ))^2*(1+|σ|))^N*A*‖u‖ := by
  induction N with
  | zero =>
    refine ⟨1+‖inverseDegree‖,by positivity,?_⟩
    intro m σ α τ u hu hτ hEig w A hA hw
    have hW : ‖w‖ ≤ A*‖inverseDegree‖ :=
      angularGraph_norm_bound hA (fun n => by simpa only [Nat.mul_zero,zero_add,pow_one] using hw n)
    simp only [pow_zero,one_mul,mul_one]
    calc
      _ ≤ ‖u‖*‖w‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖*(A*‖inverseDegree‖) := mul_le_mul_of_nonneg_left hW (norm_nonneg _)
      _ = ‖inverseDegree‖*A*‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hA) (norm_nonneg _)
  | succ N ih =>
    obtain ⟨C,hC,hPrev⟩ := ih
    let T : ℝ := 2+5*3^(2*N+1)
    refine ⟨C*T,by positivity,?_⟩
    intro m σ α τ u hu hτ hEig w A hA hw
    let B := (1+(m.natAbs:ℝ))^2*(1+|σ|)
    have hW (n : ℕ) : (degreeWeight n)^((2*N+1)+2)*‖w n‖ ≤ A := by
      rw [show 2*N+1+2 = 2*(N+1)+1 by omega]
      exact hw n
    obtain ⟨hd,hG⟩ := angularGraph_step m σ τ (2*N+1) (by omega) hA hτ hW
    let v := sphericalOperator m w hd+(τ:ℂ) • w+(σ:ℂ) • coefficientCosineSquared m w
    have hVB : 0 ≤ T*B*A := by unfold T B; positivity
    have hIP : ⟪u,v⟫_ℂ = ((α+τ:ℝ):ℂ)*⟪u,w⟫_ℂ := by
      have hSpectral := congrArg (fun v : AngularCoefficients => ⟪v,w⟫_ℂ) hEig
      rw [inner_add_left,inner_smul_left,inner_smul_left,conj_ofReal,conj_ofReal] at hSpectral
      simp only [v,inner_add_right,inner_smul_right,← sphericalOperator_inner_symm m u w hu hd,
        ← coefficientCosineSquared_symmetric m u w,ofReal_add]
      linear_combination hSpectral
    have hBound := hPrev m σ α τ u hu hτ hEig v (T*B*A) hVB hG
    change |α+τ| ^(N+1)*‖⟪u,w⟫_ℂ‖ ≤ C*T*B^(N+1)*A*‖u‖
    calc
      _ = |α+τ| ^N*‖⟪u,v⟫_ℂ‖ := by
        rw [hIP,norm_mul,Complex.norm_real,Real.norm_eq_abs,pow_succ,mul_assoc]
      _ ≤ C*B^N*(T*B*A)*‖u‖ := hBound
      _ = _ := by rw [pow_succ]; ring

/-- For every power the cosine-squared matrix element between real
angular eigenmodes decays in the output spectral value, with polynomial
dependence on the input spectral value and the potential. -/
theorem angularCosineSquared_eigenmode_power_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (σ α β : ℝ) (u v : AngularCoefficients)
      (hu : SphericalDomain m u) (hv : SphericalDomain m v),
      sphericalOperator m u hu+(σ:ℂ) • coefficientCosineSquared m u = (α:ℂ) • u →
      sphericalOperator m v hv+(σ:ℂ) • coefficientCosineSquared m v = (β:ℂ) • v →
      (1+|α|)^N*‖⟪u,coefficientCosineSquared m v⟫_ℂ‖ ≤
        C*((1+(m.natAbs:ℝ))^2*(1+|σ|))^N*(1+|β|+|σ|)^(N+1)*‖u‖*‖v‖ := by
  obtain ⟨C₁,hC₁,hIn⟩ := angularEigenvector_coefficient_power_bound (N+1)
  obtain ⟨C₂,hC₂,hOut⟩ := angularEigenvector_weighted_pair N
  let L : ℝ := 5*3^(2*N+1)
  refine ⟨C₂*L*C₁,by positivity,?_⟩
  intro m σ α β u v hu hv hEigU hEigV
  let E := 1+|β|+|σ|
  let B := C₁*E^(N+1)*‖v‖
  have hB : 0 ≤ B := by unfold B E; positivity
  have hV (n : ℕ) : (degreeWeight n)^(2*N+1)*‖v n‖ ≤ B := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (degreeWeight_one_le n)
      (show 2*N+1 ≤ 2*(N+1) by omega)) (norm_nonneg _)).trans ?_
    simpa only [degreeWeight,B,E,Complex.norm_real,Real.norm_eq_abs] using
      hIn m (σ:ℂ) (β:ℂ) v hv hEigV n
  let τ : ℝ := if 0 ≤ α then 1 else -1
  have hτ : |τ| ≤ 1 := by unfold τ; split <;> norm_num
  have hShift : |α+τ| = 1+|α| := by
    unfold τ
    split <;> rename_i h
    · rw [abs_of_nonneg h,abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_neg (by linarith),abs_of_neg (lt_of_not_ge h)]
      ring
  have hW := cosineSquared_weight_bound m (2*N+1) hB hV
  have h := hOut m σ α τ u hu hτ hEigU (coefficientCosineSquared m v) (L*B) (by positivity) hW
  rw [hShift] at h
  refine h.trans_eq ?_
  unfold B E
  ring

end
end ExtremalKerr.AngularSpectral

