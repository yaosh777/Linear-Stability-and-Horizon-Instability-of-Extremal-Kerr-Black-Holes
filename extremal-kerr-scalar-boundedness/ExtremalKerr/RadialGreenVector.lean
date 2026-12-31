import ExtremalKerr.RadialGreen

/-! The radial Green equation for a source taking values in an angular coefficient space. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Set Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def radialInverseVector (H G : ℝ → ℂ) (p : ℝ → E) (W : ℂ) (y : ℝ) : E :=
  W⁻¹ • (G y • leftIntegral (fun x => H x • p x) y + H y • rightIntegral (fun x => G x • p x) y)

def radialInverseVectorDeriv (H dH G dG : ℝ → ℂ) (p : ℝ → E) (W : ℂ) (y : ℝ) : E :=
  W⁻¹ • (dG y • leftIntegral (fun x => H x • p x) y + dH y • rightIntegral (fun x => G x • p x) y)

variable {q H dH G dG : ℝ → ℂ} {p : ℝ → E} {W : ℂ}

theorem radialInverseVector_deriv (hH : Solves q H dH) (hG : Solves q G dG) (hp : Continuous p)
    (hL : ∀ y, IntegrableOn (fun x => H x • p x) (Iio y))
    (hR : ∀ y, IntegrableOn (fun x => G x • p x) (Ioi y)) (y : ℝ) :
    HasDerivAt (radialInverseVector H G p W) (radialInverseVectorDeriv H dH G dG p W y) y := by
  have h₁ := leftIntegral_deriv
    ((continuous_iff_continuousAt.mpr fun y => (hH.first y).continuousAt).smul hp) hL y
  have h₂ := rightIntegral_deriv
    ((continuous_iff_continuousAt.mpr fun y => (hG.first y).continuousAt).smul hp) hR y
  have h := (((hG.first y).smul h₁).add ((hH.first y).smul h₂)).const_smul W⁻¹
  apply h.congr_deriv
  unfold radialInverseVectorDeriv
  change W⁻¹ • ((G y • (H y • p y) + dG y • leftIntegral (fun x => H x • p x) y) +
      (H y • (-(G y • p y)) + dH y • rightIntegral (fun x => G x • p x) y)) = _
  congr 1
  simp only [smul_neg,smul_smul,mul_comm (G y) (H y)]
  abel

theorem radialInverseVector_equation (hH : Solves q H dH) (hG : Solves q G dG)
    (hW : ∀ y, wr (H y) (dH y) (G y) (dG y) = W) (hW₀ : W ≠ 0) (hp : Continuous p)
    (hL : ∀ y, IntegrableOn (fun x => H x • p x) (Iio y))
    (hR : ∀ y, IntegrableOn (fun x => G x • p x) (Ioi y)) (y : ℝ) :
    HasDerivAt (radialInverseVectorDeriv H dH G dG p W)
      (p y - q y • radialInverseVector H G p W y) y := by
  have h₁ := leftIntegral_deriv
    ((continuous_iff_continuousAt.mpr fun y => (hH.first y).continuousAt).smul hp) hL y
  have h₂ := rightIntegral_deriv
    ((continuous_iff_continuousAt.mpr fun y => (hG.first y).continuousAt).smul hp) hR y
  have h := (((hG.second y).smul h₁).add ((hH.second y).smul h₂)).const_smul W⁻¹
  apply h.congr_deriv
  let L := leftIntegral (fun x => H x • p x) y
  let R := rightIntegral (fun x => G x • p x) y
  have hW' : dG y*H y-dH y*G y = W := by rw [mul_comm (dG y),← wr,hW]
  have hC : W⁻¹*(dG y*H y)-W⁻¹*(dH y*G y) = 1 := by
    rw [← mul_sub,hW',inv_mul_cancel₀ hW₀]
  change W⁻¹ • ((dG y • (H y • p y) + (-q y*G y) • L) +
      (dH y • (-(G y • p y)) + (-q y*H y) • R)) =
    p y - q y • (W⁻¹ • (G y • L+H y • R))
  simp only [smul_add,smul_neg,smul_smul,neg_mul,neg_smul,sub_eq_add_neg]
  rw [show W⁻¹ * (q y * G y) = q y * (W⁻¹ * G y) by ring,
    show W⁻¹ * (q y * H y) = q y * (W⁻¹ * H y) by ring]
  have he : (W⁻¹ * (dG y * H y)) • p y - (W⁻¹ * (dH y * G y)) • p y = p y := by
    rw [← sub_smul,hC,one_smul]
  calc
    _ = ((W⁻¹ * (dG y * H y)) • p y - (W⁻¹ * (dH y * G y)) • p y) -
        (q y * (W⁻¹ * G y)) • L - (q y * (W⁻¹ * H y)) • R := by abel
    _ = _ := by rw [he]; abel

theorem radialInverseVector_integral
    (hL : ∀ y, IntegrableOn (fun x => H x • p x) (Iio y))
    (hR : ∀ y, IntegrableOn (fun x => G x • p x) (Ioi y)) (y : ℝ) :
    Integrable (fun x => greenKernel H G W y x • p x) ∧
      (∫ x, greenKernel H G W y x • p x) = radialInverseVector H G p W y := by
  let K := fun x => greenKernel H G W y x • p x
  let A := fun x => (W⁻¹*G y) • (H x • p x)
  let B := fun x => (W⁻¹*H y) • (G x • p x)
  have h₁ : EqOn K A (Iio y) := by
    intro x hx
    dsimp [K,A]
    rw [kernel_on_right hx.le,smul_smul]
    congr 1
    ring
  have h₂ : EqOn K B (Ioi y) := by
    intro x hx
    dsimp [K,B]
    rw [kernel_on_left hx.le,smul_smul]
    congr 1
    ring
  have hLI : IntegrableOn K (Iio y) :=
    (integrableOn_congr_fun h₁ measurableSet_Iio).mpr (Integrable.smul (W⁻¹*G y) (hL y))
  have hRI' : IntegrableOn K (Ioi y) :=
    (integrableOn_congr_fun h₂ measurableSet_Ioi).mpr (Integrable.smul (W⁻¹*H y) (hR y))
  have hRI : IntegrableOn K (Ici y) := (integrableOn_Ici_iff_integrableOn_Ioi (f := K) (μ := volume)).mpr hRI'
  have hI : Integrable K := by
    rw [← integrableOn_univ,← union_compl_self (Iio y),compl_Iio,integrableOn_union]
    exact ⟨hLI,hRI⟩
  refine ⟨hI,?_⟩
  change ∫ x, K x = _
  calc
    _ = (∫ x in Iio y, K x)+(∫ x in Ici y, K x) := by
      have hD : Disjoint (Iio y) (Ici y) := disjoint_left.mpr fun x hx hx' =>
        (not_lt_of_ge (show y ≤ x from hx')) (show x < y from hx)
      rw [← setIntegral_univ,← union_compl_self (Iio y),compl_Iio]
      exact setIntegral_union hD measurableSet_Ici hLI hRI
    _ = (∫ x in Iio y, A x)+(∫ x in Ioi y, B x) := by
      rw [integral_Ici_eq_integral_Ioi,setIntegral_congr_fun measurableSet_Iio h₁,
        setIntegral_congr_fun measurableSet_Ioi h₂]
    _ = _ := by
      have hA : (∫ x in Iio y, A x) = (W⁻¹*G y) • leftIntegral (fun x => H x • p x) y :=
        (hL y).integral_smul _
      have hB : (∫ x in Ioi y, B x) = (W⁻¹*H y) • rightIntegral (fun x => G x • p x) y :=
        (hR y).integral_smul _
      rw [hA,hB,radialInverseVector,smul_add,smul_smul,smul_smul]

end
end ExtremalKerr.Radial
