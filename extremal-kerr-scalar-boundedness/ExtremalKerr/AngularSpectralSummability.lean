import ExtremalKerr.AngularSpectralMatrixDecay
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute angular summability from Bessel's inequality and the
polynomial matrix-element estimate. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators

/-- Applying a square summable diagonal multiplier after a bounded
symmetric map gives a square summable sequence of norms on every
orthonormal family. -/
private theorem angularMultiplier_summable_norm_sq {ι : Type*}
    {e : ι → AngularCoefficients} (he : Orthonormal ℂ e)
    (T : CoefficientEnd) (hT : T.toLinearMap.IsSymmetric)
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : Summable (fun n => (w n)^2))
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ n, w n ≤ B) :
    let W := multiplier (fun n => (w n:ℂ)) hB (fun n => by rw [Complex.norm_of_nonneg (hw n)]; exact hBound n)
    Summable (fun i => ‖W (T (e i))‖^2) ∧
      (∑' i, ‖W (T (e i))‖^2) ≤ ∑' n, (w n)^2*‖T‖^2 := by
  intro W
  let term (i : ι) (n : ℕ) := (w n)^2*‖T (e i) n‖^2
  have hTerm (i : ι) (n : ℕ) : ‖W (T (e i)) n‖ ^ 2 = term i n := by
    simp only [W,multiplier_apply,norm_mul,Complex.norm_of_nonneg (hw n),mul_pow,term]
  have hSummable (i : ι) : Summable (term i) := by
    have h := (lp.memℓp (W (T (e i)))).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,hTerm] using h
  have hNorm (i : ι) : ‖W (T (e i))‖ ^ 2 = ∑' n, term i n := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,hTerm] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) (W (T (e i)))
  have hBessel (s : Finset ι) (n : ℕ) : (∑ i ∈ s, ‖T (e i) n‖^2) ≤ ‖T‖^2 := by
    let v : AngularCoefficients := lp.single 2 n 1
    have hSide (i : ι) : ‖⟪e i,T v⟫_ℂ‖ = ‖T (e i) n‖ := by
      have hEq : ⟪e i,T v⟫_ℂ = ⟪T (e i),v⟫_ℂ := (hT (e i) v).symm
      rw [hEq]
      simp only [v,lp.inner_single_right,RCLike.inner_apply',mul_one,Complex.norm_conj]
    have hV : ‖T v‖ ≤ ‖T‖ := by
      simpa only [v,lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞)),norm_one,mul_one] using T.le_opNorm v
    have h := he.sum_inner_products_le (s := s) (T v)
    simp only [hSide] at h
    exact h.trans (pow_le_pow_left₀ (norm_nonneg _) hV _)
  have hTotal (s : Finset ι) : (∑ i ∈ s, ‖W (T (e i))‖^2) ≤ ∑' n, (w n)^2*‖T‖^2 := calc
    _ = ∑ i ∈ s, ∑' n, term i n := by simp only [hNorm]
    _ = ∑' n, ∑ i ∈ s, term i n := (Summable.tsum_finsetSum (fun i _ => hSummable i)).symm
    _ ≤ _ := by
      have hFin : Summable (fun n => ∑ i ∈ s, term i n) :=
        (hasSum_sum (fun i _ => (hSummable i).hasSum)).summable
      apply hFin.tsum_le_tsum _ (hs.mul_right _)
      intro n
      simp only [term,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hBessel s n) (sq_nonneg _)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hTotal,
    tsum_le_of_sum_le' (tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) hTotal⟩

set_option maxHeartbeats 1200000 in
/-- Reciprocal squared spectral weights are summable on any
orthonormal family of real angular eigenvectors. No choice of an
ordering of the eigenvalues is needed. -/
theorem angularEigenvalue_inverseSquare_sum_bound {ι : Type*}
    (m : ℤ) (σ : ℝ) {α : ι → ℝ} {e : ι → AngularCoefficients}
    (he : Orthonormal ℂ e) (hd : ∀ i, SphericalDomain m (e i))
    (hEig : ∀ i, sphericalOperator m (e i) (hd i)+(σ:ℂ) • coefficientCosineSquared m (e i) =
      (α i:ℂ) • e i) :
    Summable (fun i => ((1+|α i|)^2)⁻¹) ∧
      (∑' i, ((1+|α i|)^2)⁻¹) ≤ 2*(1+|σ| ^ 2)*(∑' n : ℕ, ((1+(n:ℝ))⁻¹)^2) := by
  let w (n : ℕ) := (1+sphericalValue m n)⁻¹
  have hS₀ (n : ℕ) : 0 < 1+sphericalValue m n := by linarith [sphericalValue_nonneg m n]
  have hw (n : ℕ) : 0 ≤ w n := inv_nonneg.mpr (hS₀ n).le
  have hW₁ (n : ℕ) : w n ≤ 1 := (inv_le_one₀ (hS₀ n)).2
    (le_add_of_nonneg_right (sphericalValue_nonneg m n))
  have hWN (n : ℕ) : w n ≤ (1+(n:ℝ))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
    unfold sphericalValue
    have h : (n:ℝ) ≤ (m.natAbs:ℝ)+n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h' : (1:ℝ) ≤ (m.natAbs:ℝ)+n+1 := le_add_of_nonneg_left (by positivity)
    simpa only [mul_one] using mul_le_mul h h' (zero_le_one : (0:ℝ) ≤ 1) (by positivity)
  have hs₀ : Summable (fun n : ℕ => ((1+(n:ℝ))⁻¹)^2) := by
    have hs := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    apply (hs.comp_injective Nat.succ_injective).congr
    intro n
    simp only [Function.comp_apply,Nat.cast_succ,add_comm,inv_pow]
  have hs : Summable (fun n => (w n)^2) := hs₀.of_nonneg_of_le
    (fun n => sq_nonneg _) (fun n => pow_le_pow_left₀ (hw n) (hWN n) _)
  let W := multiplier (fun n => (w n:ℂ)) zero_le_one
    (fun n => by rw [Complex.norm_of_nonneg (hw n)]; exact hW₁ n)
  let T := coefficientCosineSquared m
  have hId : (ContinuousLinearMap.id ℂ AngularCoefficients).toLinearMap.IsSymmetric :=
    fun _ _ => rfl
  have hC : T.toLinearMap.IsSymmetric := coefficientCosineSquared_symmetric m
  let H := ∑' n : ℕ, ((1+(n:ℝ))⁻¹)^2
  have hWeight (F : CoefficientEnd) (hF : ‖F‖ ≤ 1) : (∑' n, (w n)^2*‖F‖^2) ≤ H := by
    apply (hs.mul_right _).tsum_le_tsum _ hs₀
    intro n
    have h : ‖F‖^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hF 2
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
    rw [mul_one]
    exact pow_le_pow_left₀ (hw n) (hWN n) 2
  have h1 :
      Summable (fun i => ‖W (e i)‖ ^ 2) ∧ (∑' i, ‖W (e i)‖ ^ 2) ≤ H := by
    have h := angularMultiplier_summable_norm_sq he (ContinuousLinearMap.id ℂ AngularCoefficients)
      hId hw hs zero_le_one hW₁
    exact ⟨h.1,h.2.trans (hWeight _ ContinuousLinearMap.norm_id_le)⟩
  have h2 :
      Summable (fun i => ‖W (T (e i))‖ ^ 2) ∧ (∑' i, ‖W (T (e i))‖ ^ 2) ≤ H := by
    have h := angularMultiplier_summable_norm_sq he T hC hw hs zero_le_one hW₁
    exact ⟨h.1,h.2.trans (hWeight T (coefficientCosineSquared_norm_le m))⟩
  have hDual (i : ι) :
      e i = ((1+α i:ℝ):ℂ) • W (e i)-(σ:ℂ) • W (T (e i)) := by
    apply lp.ext
    funext n
    have hE := congrArg (fun v : AngularCoefficients => v n) (hEig i)
    change (sphericalValue m n:ℂ)*e i n+(σ:ℂ)*T (e i) n = (α i:ℂ)*e i n at hE
    have hInv : (w n:ℂ)*(1+(sphericalValue m n:ℂ)) = 1 := by
      exact_mod_cast (inv_mul_cancel₀ (hS₀ n).ne')
    simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,W,multiplier_apply,
      ofReal_add,ofReal_one]
    calc
      e i n = ((w n:ℂ)*(1+(sphericalValue m n:ℂ)))*e i n := by rw [hInv,one_mul]
      _ = _ := by linear_combination (w n:ℂ)*hE
  have hMaj (i : ι) : ((1+|α i|)^2)⁻¹ ≤
      2*‖W (e i)‖^2+(2*|σ| ^2)*‖W (T (e i))‖^2 := by
    have hN : 1 ≤ |1+α i| *‖W (e i)‖+|σ| *‖W (T (e i))‖ := calc
      _ = ‖e i‖ := (he.1 i).symm
      _ ≤ ‖((1+α i:ℝ):ℂ) • W (e i)‖+‖(σ:ℂ) • W (T (e i))‖ := by
        conv_lhs => rw [hDual i]
        exact norm_sub_le _ _
      _ = _ := by rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hα : |1+α i| ≤ 1+|α i| := by simpa only [abs_one] using abs_add_le (1:ℝ) (α i)
    have hσ : 0 ≤ |σ| *‖W (T (e i))‖ := by positivity
    have hk : 0 < 1+|α i| := by positivity
    have hh : (1+|α i|)⁻¹ ≤ ‖W (e i)‖+|σ| *‖W (T (e i))‖ := by
      rw [← one_div,(div_le_iff₀ hk),add_mul,mul_comm ‖W (e i)‖]
      exact hN.trans (add_le_add (mul_le_mul_of_nonneg_right hα (norm_nonneg _))
        (le_mul_of_one_le_right hσ (by linarith [abs_nonneg (α i)])))
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hk.le) hh _).trans (by
      nlinarith only [sq_nonneg (‖W (e i)‖-|σ| *‖W (T (e i))‖)])
  have hF := (h1.1.mul_left 2).add (h2.1.mul_left (2*|σ| ^ 2))
  have hSum := hF.of_nonneg_of_le (fun _ => inv_nonneg.mpr (sq_nonneg _)) hMaj
  refine ⟨hSum,?_⟩
  calc
    _ ≤ ∑' i, (2*‖W (e i)‖^2+(2*|σ| ^ 2)*‖W (T (e i))‖^2) := hSum.tsum_le_tsum hMaj hF
    _ = 2*(∑' i, ‖W (e i)‖^2)+(2*|σ| ^ 2)*(∑' i, ‖W (T (e i))‖^2) := by
      rw [(h1.1.mul_left 2).tsum_add (h2.1.mul_left (2*|σ| ^ 2))]
      simp only [tsum_mul_left]
    _ ≤ 2*H+(2*|σ| ^ 2)*H := add_le_add (mul_le_mul_of_nonneg_left h1.2 (by positivity))
      (mul_le_mul_of_nonneg_left h2.2 (by positivity))
    _ = _ := by unfold H; ring

set_option maxHeartbeats 1200000 in
/-- The double angular series formed with the cosine-squared matrix
entries is absolutely summable when the other matrix factor grows
polynomially and the input coefficients have the corresponding
spectral decay. -/
theorem angularCosineSquared_double_sum_bound (P Q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (m : ℤ) (σ : ℝ) {α : ι → ℝ} {e : ι → AngularCoefficients}
      (_ : Orthonormal ℂ e) (hd : ∀ i, SphericalDomain m (e i)),
      (∀ i, sphericalOperator m (e i) (hd i)+(σ:ℂ) • coefficientCosineSquared m (e i) = (α i:ℂ) • e i) →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → ∀ {r : ι × ι → ℂ} {s : ι → ℂ},
      (∀ i j, ‖r (i,j)‖ ≤ B*((1+|α i|)^P*(1+|α j|)^Q)) →
      (∀ j, ‖s j‖ ≤ A/(1+|α j|)^(P+Q+5)) →
      let f (p : ι × ι) := ‖⟪e p.1,coefficientCosineSquared m (e p.2)⟫_ℂ*r p*s p.2‖
      Summable f ∧ (∑' p, f p) ≤ C*B*A*((1+(m.natAbs:ℝ))^2*(1+|σ|))^(P+2)*
        (1+|σ|)^(P+3)*(1+|σ| ^ 2)^2 := by
  let N := P+2
  obtain ⟨C,hC,hMat⟩ := angularCosineSquared_eigenmode_power_bound N
  let H := ∑' n : ℕ, ((1+(n:ℝ))⁻¹)^2
  have hH : 0 ≤ H := tsum_nonneg (fun _ => sq_nonneg _)
  let D := C*4*(1+H)^2
  refine ⟨D,by unfold D; positivity,?_⟩
  intro ι m σ α e he hd hEig A B hA hB r s hr hs f
  let X (i : ι) := 1+|α i|
  let v (i : ι) := (X i ^ 2)⁻¹
  have hX (i : ι) : 0 < X i := by unfold X; positivity
  have hv (i : ι) : 0 ≤ v i := inv_nonneg.mpr (sq_nonneg _)
  obtain ⟨hV,hVS⟩ := angularEigenvalue_inverseSquare_sum_bound m σ he hd hEig
  change Summable v at hV
  change (∑' i, v i) ≤ 2*(1+|σ| ^ 2)*H at hVS
  have hProd : Summable (fun p : ι × ι => v p.1*v p.2) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (hv p.1) (hv p.2))).2
      ⟨fun i => ?_,?_⟩
    · change Summable (fun j => v i*v j)
      exact hV.mul_left _
    · change Summable (fun i => ∑' j, v i*v j)
      simp only [tsum_mul_left]
      exact hV.mul_right _
  let K := C*((1+(m.natAbs:ℝ))^2*(1+|σ|))^N*(1+|σ|)^(N+1)
  have hK : 0 ≤ K := by unfold K; positivity
  have hM (i j : ι) : ‖⟪e i,coefficientCosineSquared m (e j)⟫_ℂ‖ ≤ K*(X j)^(N+1)/(X i)^N := by
    have h := hMat m σ (α i) (α j) (e i) (e j) (hd i) (hd j) (hEig i) (hEig j)
    rw [he.1 i,he.1 j,mul_one,mul_one] at h
    apply (le_div_iff₀ (pow_pos (hX i) _)).mpr
    rw [mul_comm]
    refine h.trans ?_
    have hE : 1+|α j|+|σ| ≤ (1+|σ|)*X j := by
      unfold X
      nlinarith only [mul_nonneg (abs_nonneg σ) (abs_nonneg (α j))]
    unfold K
    rw [mul_assoc (C*((1+(m.natAbs:ℝ))^2*(1+|σ|))^N),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hE _) (by positivity)
  have hPair (p : ι × ι) : f p ≤ (K*B*A)*(v p.1*v p.2) := by
    rcases p with ⟨i,j⟩
    dsimp only [f]
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (K*(X j)^(N+1)/(X i)^N)*(B*((X i)^P*(X j)^Q))*(A/(X j)^(P+Q+5)) :=
        mul_le_mul
          (mul_le_mul (hM i j) (hr i j) (norm_nonneg _) (by positivity))
          (hs j) (norm_nonneg _) (by positivity)
      _ = K*B*A*(v i*v j) := by
        unfold v N
        rw [show P+Q+5 = (P+2+1)+Q+2 by omega]
        rw [pow_add (X i) P 2,pow_add (X j) ((P+2+1)+Q) 2,pow_add (X j) (P+2+1) Q]
        field_simp [ne_of_gt (hX i),ne_of_gt (hX j)]
  have hMaj := hProd.mul_left (K*B*A)
  have hSum := hMaj.of_nonneg_of_le (fun p => norm_nonneg _) hPair
  refine ⟨hSum,?_⟩
  have hTotal : (∑' p : ι × ι, v p.1*v p.2) = (∑' i, v i)^2 := by
    rw [hProd.tsum_prod]
    simp only [tsum_mul_left,tsum_mul_right,pow_two]
  have hSpec : (∑' i, v i)^2 ≤ (2*(1+|σ| ^ 2)*(1+H))^2 :=
    pow_le_pow_left₀ (tsum_nonneg hv)
      (hVS.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))) 2
  calc
    _ ≤ ∑' p : ι × ι, (K*B*A)*(v p.1*v p.2) := hSum.tsum_le_tsum hPair hMaj
    _ = (K*B*A)*(∑' i, v i)^2 := by rw [tsum_mul_left,hTotal]
    _ ≤ (K*B*A)*(2*(1+|σ| ^ 2)*(1+H))^2 := mul_le_mul_of_nonneg_left hSpec (by positivity)
    _ = _ := by unfold D K N; ring

/-- For the physical Kerr angular operator, the off-diagonal
frequency-derivative series is absolutely summable under the
polynomial radial bound and the stated spectral decay of the input. -/
theorem kerrAngularOffDiagonal_series_summable {ι : Type*} [DecidableEq ι]
    (M ω : ℝ) (m : ℤ) {α : ι → ℝ} {e : ι → AngularCoefficients}
    (he : Orthonormal ℂ e) (hd : ∀ i, SphericalDomain m (e i))
    (hEig : ∀ i, sphericalOperator m (e i) (hd i)+
      kerrAngularPerturbation M (coefficientCosineSquared m) (ω:ℂ) (e i) = (α i:ℂ) • e i)
    (P Q : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {r : ι × ι → ℂ} {s : ι → ℂ}
    (hr : ∀ i j, ‖r (i,j)‖ ≤ B*((1+|α i|)^P*(1+|α j|)^Q))
    (hs : ∀ j, ‖s j‖ ≤ A/(1+|α j|)^(P+Q+5)) :
    let V' := (-2*(M:ℂ)^2*(ω:ℂ)) • coefficientCosineSquared m+
      (2*(M:ℂ)^2*(ω:ℂ)-2*M*(m:ℝ)) • ContinuousLinearMap.id ℂ AngularCoefficients
    Summable (fun p : ι × ι => if p.1 = p.2 then 0 else ‖⟪e p.1,V' (e p.2)⟫_ℂ*r p*s p.2‖) := by
  intro V'
  let σ : ℝ := -M^2*ω^2
  let c : ℂ := -2*(M:ℂ)^2*(ω:ℂ)
  have hEig' (i : ι) : sphericalOperator m (e i) (hd i)+(σ:ℂ) • coefficientCosineSquared m (e i) =
      (α i:ℂ) • e i := by
    simpa only [σ,ofReal_mul,ofReal_neg,ofReal_pow,kerrAngularPerturbation,smul_apply] using hEig i
  obtain ⟨_,_,hSum⟩ := angularCosineSquared_double_sum_bound P Q
  have h := (hSum m σ he hd hEig' hA hB hr hs).1
  apply (h.mul_left ‖c‖).of_nonneg_of_le
  · rintro ⟨i,j⟩
    split <;> positivity
  · rintro ⟨i,j⟩
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      positivity
    · rw [ite_eq_right hij]
      have hCross : ⟪e i,e j⟫_ℂ = 0 := he.2 hij
      have hCoef : ⟪e i,V' (e j)⟫_ℂ = c*⟪e i,coefficientCosineSquared m (e j)⟫_ℂ := by
        simp only [V',c,add_apply,smul_apply,id_apply,inner_add_right,inner_smul_right,hCross,mul_zero,add_zero]
      rw [hCoef]
      simp only [norm_mul,mul_assoc,le_refl]

end
end ExtremalKerr.AngularSpectral

