import ExtremalKerr.AngularRegularEigenfunction
import ExtremalKerr.AngularPolarUniqueness
import ExtremalKerr.AngularRealSpectrum

/-! The polar boundary conditions make every Kerr angular eigenspace
inside a finite Riesz projection one-dimensional. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory Metric Set
open scoped Real InnerProductSpace

private theorem polarFourier_ae_of_rapid (m : ℤ) (u : AngularCoefficients)
    (hu : ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖u n‖ ≤ C) :
    (polarFourier m).symm u =ᵐ[polarArea]
      polarLift m.natAbs (fun x : ℝ => jacobiSeries m u x) := by
  obtain ⟨_,hRep⟩ := jacobiFourier_analytic m u hu
  change polarProfileVector ((jacobiFourier m).symm u) =ᵐ[polarArea] _
  filter_upwards [polarProfileVector_ae ((jacobiFourier m).symm u),cosinePoint_ae hRep] with θ h₁ h₂
  rw [h₁,h₂]
  rfl

/-- Two unit coefficient eigenvectors in the same physical Riesz subspace,
at the same eigenvalue, differ by a complex scalar. -/
theorem angularContour_kerrEigenvectors_proportional
    (M : ℝ) (m : ℤ) (ζ ν : ℂ) {a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere a r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere a r, IsUnit
      (neumannFactor m (kerrAngularPerturbation M (coefficientCosineSquared m) ζ) z))
    (hP : let P := normalizedCircle
            (angularResolvent m (kerrAngularPerturbation M (coefficientCosineSquared m) ζ)) a r
          P*P = P) :
    let V := kerrAngularPerturbation M (coefficientCosineSquared m) ζ
    let P := normalizedCircle (angularResolvent m V) a r
    let T := normalizedCircle (fun z => z • angularResolvent m V z) a r
    ∀ {u v : AngularCoefficients}, ‖u‖ = 1 → ‖v‖ = 1 →
      u ∈ LinearMap.range P.toLinearMap → v ∈ LinearMap.range P.toLinearMap →
      T u = ν • u → T v = ν • v → ∃ c : ℂ, v = c • u := by
  intro V P T u v huN hvN hu hv hTu hTv
  have hf := angularContour_kerrEigenfunction M m ζ ν hr hSep hUnit hP u huN hu hTu
  have hg := angularContour_kerrEigenfunction M m ζ ν hr hSep hUnit hP v hvN hv hTv
  obtain ⟨c,hc⟩ := hf.proportional hg
  refine ⟨c,?_⟩
  have hRapid (w : AngularCoefficients) (hw : w ∈ LinearMap.range P.toLinearMap) :
      ∀ a : ℝ, 1 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a^n*‖w n‖ ≤ C := by
    intro b hb
    obtain ⟨C,hC,h⟩ := angularContour_exponential m (-(M:ℂ)^2*ζ^2) hr hSep hUnit hP hb
    exact ⟨C*‖w‖,mul_nonneg hC (norm_nonneg _),h w hw⟩
  have hIoo : ∀ᵐ t ∂polarArea, t ∈ Ioo 0 π :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo)
  have hLp : (polarFourier m).symm v = c • (polarFourier m).symm u := by
    apply Lp.ext
    filter_upwards [polarFourier_ae_of_rapid m u (hRapid u hu),
      polarFourier_ae_of_rapid m v (hRapid v hv),Lp.coeFn_smul c ((polarFourier m).symm u),
      hIoo] with θ hθu hθv hsm hθ
    rw [hθv,hsm,Pi.smul_apply,hθu,smul_eq_mul]
    exact hc hθ
  apply (polarFourier m).symm.injective
  rw [map_smul]
  exact hLp

/-- An orthonormal angular eigenbasis of a Kerr contour has pairwise
distinct eigenvalues, including at the real critical frequencies. -/
theorem angularContour_kerrOrthonormalEigenvalues_injective
    (M : ℝ) (m : ℤ) (ζ : ℂ) {a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hSep : ∀ z ∈ sphere a r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere a r, IsUnit
      (neumannFactor m (kerrAngularPerturbation M (coefficientCosineSquared m) ζ) z))
    (hP : let P := normalizedCircle
            (angularResolvent m (kerrAngularPerturbation M (coefficientCosineSquared m) ζ)) a r
          P*P = P) :
    let V := kerrAngularPerturbation M (coefficientCosineSquared m) ζ
    let P := normalizedCircle (angularResolvent m V) a r
    let T := normalizedCircle (fun z => z • angularResolvent m V z) a r
    ∀ {ι : Type*} (u : ι → AngularCoefficients) (lam : ι → ℂ), Orthonormal ℂ u →
      (∀ j, u j ∈ LinearMap.range P.toLinearMap) → (∀ j, T (u j) = lam j • u j) →
      Function.Injective lam := by
  intro V P T ι u lam ho hMem hT i j he
  by_contra hij
  have hTj : T (u j) = lam i • u j := (hT j).trans (by rw [he])
  obtain ⟨c,hc⟩ := angularContour_kerrEigenvectors_proportional M m ζ (lam i)
    hr hSep hUnit hP (ho.1 i) (ho.1 j) (hMem i) (hMem j) (hT i) hTj
  have hOrth := ho.inner_eq_zero hij
  rw [hc,inner_smul_right,inner_self_eq_norm_sq_to_K,ho.1 i] at hOrth
  have hc₀ : c = 0 := by simpa using hOrth
  have hzero : u j = 0 := by rw [hc,hc₀,zero_smul]
  exact zero_ne_one (by simpa only [hzero,norm_zero] using ho.1 j)

/-- At a real frequency every admissible finite angular contour has an
orthonormal eigenbasis with distinct real separation eigenvalues. -/
theorem angularContour_kerrReal_simple_eigenbasis
    (M : ℝ) (m : ℤ) (ω : ℝ) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ z ∈ sphere a r, uniformlySeparated m z)
    (hUnit : ∀ z ∈ sphere a r, IsUnit
      (neumannFactor m (kerrAngularPerturbation M (coefficientCosineSquared m) (ω:ℂ)) z)) :
    let V := kerrAngularPerturbation M (coefficientCosineSquared m) (ω:ℂ)
    let P := normalizedCircle (angularResolvent m V) a r
    let S := LinearMap.range P.toLinearMap
    let d := Module.finrank ℂ S
    FiniteDimensional ℂ S →
    ∃ (e : OrthonormalBasis (Fin d) ℂ S) (lam : Fin d → ℝ),
      Function.Injective lam ∧ ∀ i, (lam i:ℂ) ∈ ball a r ∧
        ∃ h : SphericalDomain m (e i : AngularCoefficients),
          sphericalOperator m (e i) h + V (e i) = (lam i:ℂ) • (e i : AngularCoefficients) := by
  intro V P S d hS
  have hSym : V.toLinearMap.IsSymmetric := by
    change ((-(M:ℂ)^2*(ω:ℂ)^2) • (coefficientCosineSquared m).toLinearMap).IsSymmetric
    apply LinearMap.IsSymmetric.smul _ (T := (coefficientCosineSquared m).toLinearMap)
      (coefficientCosineSquared_symmetric m)
    simp
  obtain ⟨e,lam,hEig⟩ := angularContour_symmetric_eigenbasis m V hSym hr hSep hUnit hS
  refine ⟨e,lam,?_,hEig⟩
  let T := normalizedCircle (fun z => z • angularResolvent m V z) a r
  let u := fun j => (e j : AngularCoefficients)
  have ho : Orthonormal ℂ u := ⟨fun i => e.orthonormal.1 i,
    fun _ _ hij => e.orthonormal.2 hij⟩
  have hMem (i : Fin d) : u i ∈ S := (e i).property
  have hP : P*P = P := angularContour_projection hr hSep hUnit
  have hT (i : Fin d) : T (u i) = (lam i:ℂ) • u i := by
    obtain ⟨hd,hAct⟩ := angularContour_domain_and_action hr.le hSep hUnit (u i)
    obtain ⟨hi,h⟩ := (hEig i).2
    have he : (⟨P (u i),hd⟩ : {w // SphericalDomain m w}) = ⟨u i,hi⟩ :=
      Subtype.ext (projection_fixed hP (hMem i))
    change T (u i) = _
    exact hAct.symm.trans ((congrArg
      (fun w : {x // SphericalDomain m x} => sphericalOperator m w w.property+V w)
      he).trans h)
  have hInj := angularContour_kerrOrthonormalEigenvalues_injective M m (ω:ℂ)
    hr.le hSep hUnit hP u (fun i => (lam i:ℂ)) ho hMem hT
  exact fun {_ _} h => hInj (congrArg Complex.ofReal h)

end
end ExtremalKerr.AngularSpectral
