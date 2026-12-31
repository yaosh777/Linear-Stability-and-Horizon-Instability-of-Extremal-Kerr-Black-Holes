import ExtremalKerr.AngularSeriesOperator

/-! The analytic representatives of Kerr angular eigenvectors satisfy the polar pairing hypotheses. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

private theorem cosine_eqOn_of_jacobi_ae (m : ℤ) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ioo (-1:ℝ) 1)) (hg : ContinuousOn g (Ioo (-1:ℝ) 1))
    (h : ∀ᵐ x : ClosedCosineInterval ∂jacobiMeasure m, f x = g x) : EqOn f g (Ioo (-1:ℝ) 1) := by
  have hE : MeasurableEmbedding (Subtype.val : ClosedCosineInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hLine : f =ᵐ[lineJacobiMeasure m] g := by
    change ∀ᵐ x ∂lineJacobiMeasure m, f x = g x
    rw [← (jacobiMeasure_subtype_val m).map_eq,hE.ae_map_iff]
    exact h
  exact Measure.eqOn_open_of_ae_eq ((cosineMeasure_absolutelyContinuous m).ae_le hLine) isOpen_Ioo hf hg

set_option maxHeartbeats 1000000 in
/-- A normalized, rapidly decaying Kerr angular eigenvector gives a classical polar eigenfunction. -/
theorem jacobiSeries_kerrEigenfunction (M : ℝ) (m : ℤ) (ζ ν : ℂ) (u : AngularCoefficients)
    (hDom : SphericalDomain m u)
    (hu : ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C)
    (hNorm : ‖u‖ = 1)
    (hEig : sphericalOperator m u hDom + kerrAngularPerturbation M (coefficientCosineSquared m) ζ u =
      ν • u) :
    let g := jacobiSeries m u
    Radial.Eigenfunction M (m:ℝ) ζ (ν+(M:ℂ)^2*ζ^2-2*M*(m:ℝ)*ζ)
      (polarLift m.natAbs (fun x : ℝ => g x))
      (polarSlope m.natAbs (fun x : ℝ => g x) (fun x : ℝ => deriv g x)) := by
  let g := jacobiSeries m u
  let p : ℝ → ℂ := fun x => g x
  let q : ℝ → ℂ := fun x => deriv g x
  let w : ℝ → ℂ := fun x => deriv (deriv g) x
  let σ := -(M:ℂ)^2*ζ^2
  obtain ⟨hg,hRep⟩ := jacobiFourier_analytic m u hu
  have hBall (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : (x:ℂ) ∈ ball 0 2 := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_le_of_lt (abs_le.mpr hx) (by norm_num)
  have hP (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : HasDerivAt p (q x) x :=
    (hg _ (hBall x hx)).differentiableAt.hasDerivAt.comp_ofReal
  have hQ (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : HasDerivAt q (w x) x :=
    (hg.deriv _ (hBall x hx)).differentiableAt.hasDerivAt.comp_ofReal
  have hW (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : ContinuousAt w x :=
    ((hg.deriv.deriv _ (hBall x hx)).differentiableAt.hasDerivAt.comp_ofReal).continuousAt
  have hCosP : Continuous (fun θ => p (Real.cos θ)) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (hP _ (Real.cos_mem_Icc θ)).continuousAt.comp Real.continuous_cos.continuousAt
  have hCosQ : Continuous (fun θ => q (Real.cos θ)) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (hQ _ (Real.cos_mem_Icc θ)).continuousAt.comp Real.continuous_cos.continuousAt
  have hf : Continuous (polarLift m.natAbs p) :=
    ((continuous_ofReal.comp Real.continuous_sin).pow _).mul hCosP
  have hdf := polarSlope_continuous_of_cosine m.natAbs hCosP hCosQ
  have hAe := jacobiFourier_angularOperator_ae m σ u hDom hu
  have hEq : sphericalOperator m u hDom+σ • coefficientCosineSquared m u = ν • u := hEig
  rw [hEq,map_smul] at hAe
  have he : ∀ᵐ x : ClosedCosineInterval ∂jacobiMeasure m,
      jacobiExpression m.natAbs p q w x + σ*(x:ℝ)^2*p x = ν*p x := by
    filter_upwards [hAe,hRep,Lp.coeFn_smul ν ((jacobiFourier m).symm u)] with x h₁ h₂ h₃
    exact h₁.symm.trans (by rw [h₃,Pi.smul_apply,smul_eq_mul,h₂])
  have hClassical : EqOn (fun x : ℝ => jacobiExpression m.natAbs p q w x + σ*(x:ℂ)^2*p x)
      (fun x => ν*p x) (Ioo (-1:ℝ) 1) := by
    have hp : ContinuousOn p (Ioo (-1:ℝ) 1) := fun x hx =>
      (hP x (Ioo_subset_Icc_self hx)).continuousAt.continuousWithinAt
    have hq : ContinuousOn q (Ioo (-1:ℝ) 1) := fun x hx =>
      (hQ x (Ioo_subset_Icc_self hx)).continuousAt.continuousWithinAt
    have hw : ContinuousOn w (Ioo (-1:ℝ) 1) := fun x hx =>
      (hW x (Ioo_subset_Icc_self hx)).continuousWithinAt
    have hX : ContinuousOn (fun x : ℝ => (x:ℂ)) (Ioo (-1:ℝ) 1) := continuous_ofReal.continuousOn
    change ∀ᵐ x : ClosedCosineInterval ∂jacobiMeasure m,
      jacobiExpression m.natAbs p q w x + σ*((x:ℝ):ℂ)^2*p x = ν*p x at he
    refine cosine_eqOn_of_jacobi_ae m ?_ ?_ he
    · unfold jacobiExpression
      exact ((((continuousOn_const.sub (hX.pow 2)).neg.mul hw).add
        ((continuousOn_const.mul hX).mul hq)).add (continuousOn_const.mul hp)).add
          ((continuousOn_const.mul (hX.pow 2)).mul hp)
    · exact continuousOn_const.mul hp
  refine ⟨hf.continuousOn,hdf.continuousOn,?_,?_,?_,polarLift_finite_energy_of_cosine m hCosP hCosQ⟩
  · intro θ _
    exact polarLift_deriv (hP _ (Real.cos_mem_Icc θ))
  · intro θ hθ
    apply polarLift_kerr_equation hθ (hP _ (Real.cos_mem_Icc θ)) (hQ _ (Real.cos_mem_Icc θ))
    have he := hClassical (Real.mapsTo_cos_Ioo hθ)
    dsimp [σ] at he
    linear_combination he
  · let v := (polarFourier m).symm u
    have hv : ‖v‖ = 1 := ((polarFourier m).symm.norm_map u).trans hNorm
    have hV : v =ᵐ[polarArea] polarLift m.natAbs p := by
      change polarProfileVector ((jacobiFourier m).symm u) =ᵐ[polarArea] _
      filter_upwards [polarProfileVector_ae ((jacobiFourier m).symm u),cosinePoint_ae hRep] with θ h₁ h₂
      rw [h₁,h₂]
      rfl
    have hI : (∫ θ, normSq (polarLift m.natAbs p θ) ∂polarArea) = ‖v‖^2 :=
      (integral_congr_ae (hV.mono (fun _ h => congrArg normSq h.symm))).trans (norm_sq_Lp_normSq v).symm
    rw [hv,one_pow] at hI
    rw [← hI,polarArea,integral_withDensity_eq_integral_toReal_smul₀
      Real.continuous_sin.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with θ hθ
    rw [ENNReal.toReal_ofReal (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le,smul_eq_mul,Radial.mass]

/-- A Kerr contour eigenvector supplies the angular data required by the radial mode argument. -/
theorem angularContour_kerrEigenfunction (M : ℝ) (m : ℤ) (ζ ν : ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hSep : ∀ z ∈ sphere c r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere c r, IsUnit
      (neumannFactor m (kerrAngularPerturbation M (coefficientCosineSquared m) ζ) z))
    (hP : let P := normalizedCircle
            (angularResolvent m (kerrAngularPerturbation M (coefficientCosineSquared m) ζ)) c r
          P*P = P)
    (u : AngularCoefficients) (hNorm : ‖u‖ = 1)
    (hu : u ∈ LinearMap.range (normalizedCircle
      (angularResolvent m (kerrAngularPerturbation M (coefficientCosineSquared m) ζ)) c r).toLinearMap)
    (he : normalizedCircle
      (fun z => z • angularResolvent m (kerrAngularPerturbation M (coefficientCosineSquared m) ζ) z) c r u = ν • u) :
    let g := jacobiSeries m u
    Radial.Eigenfunction M (m:ℝ) ζ (ν+(M:ℂ)^2*ζ^2-2*M*(m:ℝ)*ζ)
      (polarLift m.natAbs (fun x : ℝ => g x))
      (polarSlope m.natAbs (fun x : ℝ => g x) (fun x : ℝ => deriv g x)) := by
  let σ := -(M:ℂ)^2*ζ^2
  let V := kerrAngularPerturbation M (coefficientCosineSquared m) ζ
  let P := normalizedCircle (angularResolvent m V) c r
  obtain ⟨hDom,hAction⟩ := angularContour_domain_and_action hr hSep hUnit u
  change SphericalDomain m (P u) at hDom
  have hFixed : P u = u := projection_fixed hP hu
  have hDom' : SphericalDomain m u := hFixed ▸ hDom
  have hsub : (⟨P u,hDom⟩ : {v // SphericalDomain m v}) = ⟨u,hDom'⟩ := Subtype.ext hFixed
  have hEig : sphericalOperator m u hDom' + V u = ν • u :=
    (congrArg (fun v : {v // SphericalDomain m v} => sphericalOperator m v v.property+V v) hsub).symm.trans
      (hAction.trans he)
  apply jacobiSeries_kerrEigenfunction M m ζ ν u hDom' _ hNorm hEig
  intro a ha
  obtain ⟨C,hC,h⟩ := angularContour_exponential m σ hr hSep hUnit hP ha
  exact ⟨C*‖u‖,by positivity,h u hu⟩

end
end ExtremalKerr.AngularSpectral
