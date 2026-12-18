import ExtremalKerr.SliceSobolev

/-! Spatial frame words are controlled by the induced Sobolev densities on
the closed initial collar. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Filter
open scoped ContDiff

private abbrev CartesianSmooth :=
  {F : SliceCartesian → ℝ // ContDiffOn ℝ ∞ F positiveRadius}

private def coordinateIterate (F : SliceCartesian → ℝ) :
    List (Fin 3) → SliceCartesian → ℝ
  | [] => F
  | i :: s => cartesianPartial i (coordinateIterate F s)

private theorem coordinateIterate_smooth (F : CartesianSmooth) (s : List (Fin 3)) :
    ContDiffOn ℝ ∞ (coordinateIterate F.val s) positiveRadius := by
  induction s with
  | nil => exact F.property
  | cons i s ih => exact cartesianPartial_smooth i ih

private inductive CoordinateRep (n : ℕ) : (CartesianSmooth → SliceCartesian → ℝ) → Prop
  | word (s : List (Fin 3)) (h : s.length ≤ n) :
      CoordinateRep n (fun F => coordinateIterate F.val s)
  | add {E G} (hE : CoordinateRep n E) (hG : CoordinateRep n G) :
      CoordinateRep n (fun F x => E F x+G F x)
  | mul {E} (a : CartesianSmooth) (hE : CoordinateRep n E) :
      CoordinateRep n (fun F x => a.val x*E F x)
  | congr {E G} (hE : CoordinateRep n E)
      (h : ∀ F, EqOn (E F) (G F) positiveRadius) : CoordinateRep n G

private theorem CoordinateRep.smooth {n : ℕ} {E} (h : CoordinateRep n E)
    (F : CartesianSmooth) : ContDiffOn ℝ ∞ (E F) positiveRadius := by
  induction h with
  | word s _ => exact coordinateIterate_smooth F s
  | add _ _ hE hG => exact hE.add hG
  | mul a _ hE => exact a.property.mul hE
  | congr _ he hE => exact hE.congr (he F).symm

private theorem CoordinateRep.mono {n m : ℕ} {E} (h : CoordinateRep n E) (hn : n ≤ m) :
    CoordinateRep m E := by
  induction h with
  | word s hs => exact .word s (hs.trans hn)
  | add _ _ hE hG => exact hE.add hG
  | mul a _ hE => exact .mul a hE
  | congr _ he hE => exact hE.congr he

private theorem cartesianPartial_add (i : Fin 3) {F G : SliceCartesian → ℝ}
    {x : SliceCartesian} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    cartesianPartial i (fun y => F y+G y) x =
      cartesianPartial i F x+cartesianPartial i G x := by
  change (fderiv ℝ (F+G) x) (cartesianBasis i) = _
  rw [fderiv_add hF hG]
  rfl

private theorem CoordinateRep.differentiate {n : ℕ} {E} (h : CoordinateRep n E)
    (i : Fin 3) : CoordinateRep (n+1) (fun F => cartesianPartial i (E F)) := by
  induction h with
  | word s hs => exact .word (i :: s) (Nat.succ_le_succ hs)
  | add hE hG ihE ihG =>
    refine (ihE.add ihG).congr (fun F x hx => ?_)
    exact (cartesianPartial_add i (cartesianSmooth_differentiableAt (hE.smooth F) hx)
      (cartesianSmooth_differentiableAt (hG.smooth F) hx)).symm
  | mul a hE ih =>
    let a' : CartesianSmooth := ⟨cartesianPartial i a.val,cartesianPartial_smooth i a.property⟩
    refine ((CoordinateRep.mul a' (hE.mono (Nat.le_succ n))).add (CoordinateRep.mul a ih)).congr
      (fun F x hx => ?_)
    exact (cartesianPartial_mul i (cartesianSmooth_differentiableAt a.property hx)
      (cartesianSmooth_differentiableAt (hE.smooth F) hx)).symm
  | congr _ he ih =>
    refine ih.congr (fun F x hx => ?_)
    have hfg := (he F).eventuallyEq_of_mem (positiveRadius_open.mem_nhds hx)
    exact congrArg (fun D : SliceCartesian →L[ℝ] ℝ => D (cartesianBasis i))
      (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hfg)

private theorem cartesianDifferentiate_coordinates (i : SpatialDir) (F : SliceCartesian → ℝ)
    (x : SliceCartesian) :
    cartesianDifferentiate i F x =
      ∑ j, cartesianDirection i x j*cartesianPartial j F x := by
  unfold cartesianDifferentiate cartesianPartial
  conv_lhs => rw [← cartesianBasis_expansion (cartesianDirection i x)]
  simp only [map_sum,map_smul,smul_eq_mul]

private theorem cartesianIterate_rep (s : SpatialWord) :
    CoordinateRep s.length (fun F => cartesianIterate F.val s) := by
  induction s with
  | nil => exact .word [] (Nat.zero_le _)
  | cons i s ih =>
    let a (j : Fin 3) : CartesianSmooth :=
      ⟨fun x => cartesianDirection i x j,(contDiffOn_pi.mp (cartesianDirection_smooth i)) j⟩
    refine CoordinateRep.congr
      (.add (.add (.mul (a 0) (ih.differentiate 0)) (.mul (a 1) (ih.differentiate 1)))
        (.mul (a 2) (ih.differentiate 2))) ?_
    intro F x _
    rw [cartesianIterate,cartesianDifferentiate_coordinates,Fin.sum_univ_three]

private theorem CoordinateRep.bound {M R : ℝ} (hM : 0 < M) {n : ℕ} {E}
    (h : CoordinateRep n E) {D : CartesianSmooth → SliceCartesian → ℝ}
    (hC : ∀ F s, s.length ≤ n → ∀ x ∈ cartesianSliceShell M R,
      |coordinateIterate F.val s x| ≤ D F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F x, x ∈ cartesianSliceShell M R → |E F x| ≤ C*D F x := by
  induction h with
  | word s hs => exact ⟨1,zero_le_one,fun F x hx => by simpa using hC F s hs x hx⟩
  | add _ _ ihE ihG =>
    obtain ⟨A,hA,hE⟩ := ihE
    obtain ⟨B,hB,hG⟩ := ihG
    refine ⟨A+B,add_nonneg hA hB,fun F x hx => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hE F x hx) (hG F x hx))
  | mul a _ ih =>
    have hs : cartesianSliceShell M R ⊆ positiveRadius := fun _ hx => hM.trans_le hx.1
    obtain ⟨A,hA⟩ := (cartesianSliceShell_compact M R).exists_bound_of_continuousOn
      (a.property.continuousOn.mono hs)
    obtain ⟨B,hB,hE⟩ := ih
    refine ⟨|A| * B,mul_nonneg (abs_nonneg A) hB,fun F x hx => ?_⟩
    rw [abs_mul,mul_assoc]
    have ha : |a.val x| ≤ |A| := (by simpa only [Real.norm_eq_abs] using hA x hx :
      |a.val x| ≤ A).trans (le_abs_self A)
    exact mul_le_mul ha (hE F x hx) (abs_nonneg _) (abs_nonneg A)
  | congr _ he ih =>
    obtain ⟨A,hA,hE⟩ := ih
    exact ⟨A,hA,fun F x hx => he F (hM.trans_le hx.1) ▸ hE F x hx⟩

/-- The length-at-most-two frame words are controlled by the pointwise
order-two induced Sobolev density. -/
theorem cartesianIterate_sobolev_two {M R : ℝ} (hM : 0 < M)
    (s : SpatialWord) (hs : s.length ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : SliceCartesian → ℝ, ContDiffOn ℝ ∞ F positiveRadius →
      ∀ x ∈ cartesianSliceShell M R,
        |cartesianIterate F s x| ≤ C*√(cartesianSobolevDensity₂ M F x) := by
  obtain ⟨B,hB,h⟩ := cartesianPartial_sobolev_two (R := R) hM
  have hb : 0 ≤ B := (zero_le_one : (0:ℝ) ≤ 1).trans hB
  let K := 1+B^2+(1+3*B)*B^2
  let D (F : CartesianSmooth) (x : SliceCartesian) := K*√(cartesianSobolevDensity₂ M F.val x)
  have hc (F : CartesianSmooth) (w : List (Fin 3)) (hw : w.length ≤ 2)
      (x : SliceCartesian) (hx : x ∈ cartesianSliceShell M R) :
      |coordinateIterate F.val w x| ≤ D F x := by
    obtain ⟨h₀,h₁,h₂⟩ := h F.val x hx
    have hle (a : ℝ) (ha : a ≤ K) :
        a*√(cartesianSobolevDensity₂ M F.val x) ≤ D F x :=
      mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
    have hq : 0 ≤ (1+3*B)*B^2 := by positivity
    rcases w with _ | ⟨i,_ | ⟨j,_ | ⟨k,w⟩⟩⟩
    · exact h₀.trans (by simpa only [one_mul] using hle 1 (by dsimp [K]; linarith [sq_nonneg B]))
    · exact (h₁ i).trans (hle (B^2) (by dsimp [K]; linarith))
    · exact (h₂ i j).trans (by rw [← mul_assoc]; exact hle _ (by dsimp [K]; linarith [sq_nonneg B]))
    · simp only [List.length_cons] at hw
      omega
  obtain ⟨A,hA,hbound⟩ := ((cartesianIterate_rep s).mono hs).bound hM
    (D := D) hc
  refine ⟨A*K,mul_nonneg hA (by dsimp [K]; positivity),fun F hF x hx => ?_⟩
  rw [mul_assoc]
  exact hbound ⟨F,hF⟩ x hx

/-- The length-at-most-three frame words are controlled by the pointwise
order-three induced Sobolev density. -/
theorem cartesianIterate_sobolev_three {M R : ℝ} (hM : 0 < M)
    (s : SpatialWord) (hs : s.length ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : SliceCartesian → ℝ, ContDiffOn ℝ ∞ F positiveRadius →
      ∀ x ∈ cartesianSliceShell M R,
        |cartesianIterate F s x| ≤ C*√(cartesianSobolevDensity₃ M F x) := by
  obtain ⟨B,hB,h⟩ := cartesianPartial_sobolev_three (R := R) hM
  have hb : 0 ≤ B := (zero_le_one : (0:ℝ) ≤ 1).trans hB
  let K := 1+B^2+(1+3*B)*B^2+(1+12*B+9*B^2)*B^2
  let D (F : CartesianSmooth) (x : SliceCartesian) := K*√(cartesianSobolevDensity₃ M F.val x)
  have hc (F : CartesianSmooth) (w : List (Fin 3)) (hw : w.length ≤ 3)
      (x : SliceCartesian) (hx : x ∈ cartesianSliceShell M R) :
      |coordinateIterate F.val w x| ≤ D F x := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h F.val F.property x hx
    have hle (a : ℝ) (ha : a ≤ K) :
        a*√(cartesianSobolevDensity₃ M F.val x) ≤ D F x :=
      mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
    have hq : 0 ≤ (1+3*B)*B^2 := by positivity
    have ht : 0 ≤ (1+12*B+9*B^2)*B^2 := by positivity
    rcases w with _ | ⟨i,_ | ⟨j,_ | ⟨k,_ | ⟨l,w⟩⟩⟩⟩
    · exact h₀.trans (by simpa only [one_mul] using hle 1 (by dsimp [K]; linarith [sq_nonneg B]))
    · exact (h₁ i).trans (hle (B^2) (by dsimp [K]; linarith))
    · exact (h₂ i j).trans (by rw [← mul_assoc]; exact hle _ (by dsimp [K]; linarith [sq_nonneg B]))
    · exact (h₃ i j k).trans (by rw [← mul_assoc]; exact hle _ (by dsimp [K]; linarith [sq_nonneg B]))
    · simp only [List.length_cons] at hw
      omega
  obtain ⟨A,hA,hbound⟩ := ((cartesianIterate_rep s).mono hs).bound hM
    (D := D) hc
  refine ⟨A*K,mul_nonneg hA (by dsimp [K]; positivity),fun F hF x hx => ?_⟩
  rw [mul_assoc]
  exact hbound ⟨F,hF⟩ x hx

end
end ExtremalKerr.Chart.Energy.Frame
