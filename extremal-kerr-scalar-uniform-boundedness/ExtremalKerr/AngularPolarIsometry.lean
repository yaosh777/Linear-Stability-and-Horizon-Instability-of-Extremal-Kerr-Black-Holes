import ExtremalKerr.AngularPolarLp
import ExtremalKerr.AngularSphericalModes
import ExtremalKerr.AngularPhysicalPotential

/-! The Jacobi and polar Hilbert spaces are isometrically equivalent in each azimuthal mode. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Classical Real ENNReal InnerProductSpace

abbrev PolarHilbert := Lp ℂ 2 polarArea

def cosinePoint (θ : ℝ) : ClosedCosineInterval :=
  ⟨Real.cos θ,Real.neg_one_le_cos θ,Real.cos_le_one θ⟩

def extendCosineProfile (f : ClosedCosineInterval → ℂ) : ℝ → ℂ :=
  Function.extend Subtype.val f 0

theorem extendCosineProfile_measurable {f : ClosedCosineInterval → ℂ} (hf : Measurable f) :
    Measurable (extendCosineProfile f) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend hf measurable_const

@[simp] theorem extendCosineProfile_apply (f : ClosedCosineInterval → ℂ) (x : ClosedCosineInterval) :
    extendCosineProfile f x = f x := Subtype.val_injective.extend_apply f 0 x

theorem cosineMeasure_absolutelyContinuous (m : ℤ) : cosineMeasure ≪ lineJacobiMeasure m := by
  unfold lineJacobiMeasure
  apply withDensity_absolutelyContinuous' (by unfold weightReal; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with x hx
  have hw : 0 < weightReal m x := pow_pos
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx))) _
  exact ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hw).ne'

theorem cosinePoint_ae {m : ℤ} {P : ClosedCosineInterval → Prop}
    (h : ∀ᵐ x ∂jacobiMeasure m, P x) : ∀ᵐ θ ∂polarArea, P (cosinePoint θ) := by
  have hE : MeasurableEmbedding (Subtype.val : ClosedCosineInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let Q := fun x : ℝ => ∀ hx : x ∈ Icc (-1:ℝ) 1, P ⟨x,hx⟩
  have hLine : ∀ᵐ x ∂lineJacobiMeasure m, Q x := by
    rw [← (jacobiMeasure_subtype_val m).map_eq,hE.ae_map_iff]
    exact h.mono (fun x hx _ => hx)
  exact (cos_measurePreserving.quasiMeasurePreserving.ae ((cosineMeasure_absolutelyContinuous m).ae_le hLine)).mono
    (fun θ hθ => hθ (cosinePoint θ).property)

private theorem polarProfileMem {m : ℤ} (u : JacobiHilbert m) :
    MemLp (polarLift m.natAbs (extendCosineProfile u)) 2 polarArea := by
  apply (polarLift_memLp_jacobi_iff m (extendCosineProfile_measurable (Lp.stronglyMeasurable u).measurable)).mpr
  simpa only [extendCosineProfile_apply] using Lp.memLp u

def polarProfileVector {m : ℤ} (u : JacobiHilbert m) : PolarHilbert :=
  (polarProfileMem u).toLp _

theorem polarProfileVector_ae {m : ℤ} (u : JacobiHilbert m) :
    polarProfileVector u =ᵐ[polarArea] fun θ => (Real.sin θ:ℂ)^m.natAbs*u (cosinePoint θ) := by
  apply (MemLp.coeFn_toLp (polarProfileMem u)).trans
  apply Eventually.of_forall
  intro θ
  change (Real.sin θ:ℂ)^m.natAbs*extendCosineProfile u (cosinePoint θ) = _
  rw [extendCosineProfile_apply]

theorem norm_sq_Lp_normSq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℂ 2 μ) :
    ‖u‖^2 = ∫ x, normSq (u x) ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ,L2.inner_def]
  change Complex.reCLM (∫ x, ⟪u x,u x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
  congr 1
  funext x
  rw [normSq_eq_norm_sq]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm

def polarProfileLI (m : ℤ) : JacobiHilbert m →ₗᵢ[ℂ] PolarHilbert where
  toFun := polarProfileVector
  map_add' u v := by
    apply Lp.ext
    filter_upwards [polarProfileVector_ae (u+v),polarProfileVector_ae u,polarProfileVector_ae v,
      cosinePoint_ae (Lp.coeFn_add u v),Lp.coeFn_add (polarProfileVector u) (polarProfileVector v)]
      with θ h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,h₄,Pi.add_apply,Pi.add_apply,h₂,h₃,mul_add]
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [polarProfileVector_ae (a • u),polarProfileVector_ae u,
      cosinePoint_ae (Lp.coeFn_smul a u),Lp.coeFn_smul a (polarProfileVector u)]
      with θ h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁,h₄,h₃,Pi.smul_apply,Pi.smul_apply,h₂,smul_eq_mul,smul_eq_mul]
    ring
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_Lp_normSq,norm_sq_Lp_normSq]
    calc
      _ = ∫ θ, normSq (polarLift m.natAbs (extendCosineProfile u) θ) ∂polarArea :=
        integral_congr_ae ((MemLp.coeFn_toLp (polarProfileMem u)).mono (fun _ h => congrArg normSq h))
      _ = ∫ θ, Radial.mass (polarLift m.natAbs (extendCosineProfile u)) θ ∂Radial.polarMeasure := by
        rw [polarArea,integral_withDensity_eq_integral_toReal_smul₀
          Real.continuous_sin.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with θ hθ
        rw [ENNReal.toReal_ofReal (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le,smul_eq_mul,Radial.mass]
      _ = _ := by rw [polarLift_mass_jacobi]; simp only [extendCosineProfile_apply]

theorem polarProfileLI_surjective (m : ℤ) : Function.Surjective (polarProfileLI m) := by
  intro f
  let p := polarUnlift m.natAbs (f : ℝ → ℂ)
  have hp := polarUnlift_memLp m (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  have hSub : MemLp (fun x : ClosedCosineInterval => p x) 2 (jacobiMeasure m) :=
    hp.comp_measurePreserving (jacobiMeasure_subtype_val m)
  let u := hSub.toLp _
  refine ⟨u,?_⟩
  apply Lp.ext
  filter_upwards [polarProfileVector_ae u,cosinePoint_ae hSub.coeFn_toLp,polarArea_ae_polarInterval]
    with θ h₁ h₂ h₃
  change polarProfileVector u θ = f θ
  rw [h₁,h₂]
  exact polarLift_unlift m.natAbs f h₃

def jacobiPolarIsometry (m : ℤ) : JacobiHilbert m ≃ₗᵢ[ℂ] PolarHilbert :=
  LinearIsometryEquiv.ofSurjective (polarProfileLI m) (polarProfileLI_surjective m)

def polarFourier (m : ℤ) : PolarHilbert ≃ₗᵢ[ℂ] AngularCoefficients :=
  (jacobiPolarIsometry m).symm.trans (jacobiFourier m)

def sphericalPolarBasis (m : ℤ) : HilbertBasis ℕ ℂ PolarHilbert :=
  HilbertBasis.ofRepr (polarFourier m)

theorem normalizedJacobiVector_ae (m : ℤ) (n : ℕ) :
    normalizedJacobiVector m n =ᵐ[jacobiMeasure m] fun x => normalizedJacobiProfile m n 0 x := by
  have h : jacobiVector m n =ᵐ[jacobiMeasure m] (intervalPolynomial (jacobiComplexSequence m n)
      : ClosedCosineInterval → ℂ) :=
    (intervalPolynomial (jacobiComplexSequence m n)).coeFn_toLp (p := 2) (𝕜 := ℂ) (jacobiMeasure m)
  filter_upwards [h,Lp.coeFn_smul ((‖jacobiVector m n‖:ℂ)⁻¹) (jacobiVector m n)] with x hx hy
  rw [normalizedJacobiVector,hy,Pi.smul_apply,smul_eq_mul,hx,intervalPolynomial_jacobi,
    normalizedJacobiProfile,Function.iterate_zero_apply]

theorem sphericalPolarBasis_ae (m : ℤ) (n : ℕ) :
    sphericalPolarBasis m n =ᵐ[polarArea] sphericalPolarMode m n := by
  have h : sphericalPolarBasis m n = polarProfileVector (normalizedJacobiVector m n) := by
    rw [← (sphericalPolarBasis m).repr_symm_single n]
    change (jacobiPolarIsometry m) ((jacobiFourier m).symm (lp.single 2 n 1)) = _
    have he := (jacobiHilbertBasis m).repr_self n
    change jacobiFourier m (jacobiHilbertBasis m n) = _ at he
    rw [← he,LinearIsometryEquiv.symm_apply_apply,jacobiHilbertBasis_apply]
    rfl
  rw [h]
  filter_upwards [polarProfileVector_ae (normalizedJacobiVector m n),
    cosinePoint_ae (normalizedJacobiVector_ae m n)] with θ hp hu
  rw [hp,hu]
  rfl

theorem jacobiPolarIsometry_cosineSquared (m : ℤ) (u : JacobiHilbert m) :
    jacobiPolarIsometry m (jacobiCosineSquared m u) =ᵐ[polarArea]
      fun θ => (Real.cos θ:ℂ)^2*jacobiPolarIsometry m u θ := by
  filter_upwards [polarProfileVector_ae u,polarProfileVector_ae (jacobiCosineSquared m u),
    cosinePoint_ae (jacobiCosineSquared_ae m u)] with θ hu hV hC
  change polarProfileVector (jacobiCosineSquared m u) θ =
    (Real.cos θ:ℂ)^2*polarProfileVector u θ
  rw [hu,hV,hC,cosineSquared]
  change (Real.sin θ:ℂ)^m.natAbs*((Real.cos θ:ℂ)^2*u (cosinePoint θ)) =
    (Real.cos θ:ℂ)^2*((Real.sin θ:ℂ)^m.natAbs*u (cosinePoint θ))
  ring

end
end ExtremalKerr.AngularSpectral
