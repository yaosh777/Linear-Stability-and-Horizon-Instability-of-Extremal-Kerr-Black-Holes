import ExtremalKerr.AngularBandwidth
import ExtremalKerr.RadialFluxEstimate

/-! The high-real-frequency imaginary-part estimate for the coupled Kerr
radial and angular equation in logarithmic radius. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

/-- The coefficient of frequency in the separated radial momentum. -/
def kerrAxisLength (M y : ℝ) : ℝ := Real.exp y+2*M+2*M^2/Real.exp y

theorem kerrAxisLength_pos {M : ℝ} (hM : 0 < M) (y : ℝ) :
    0 < kerrAxisLength M y := by
  unfold kerrAxisLength
  positivity

/-- The scalar part of the coupled radial potential with the spherical
operator and the bounded Kerr angular perturbation excluded. -/
def kerrAxisScalar (M m : ℝ) (ζ : ℂ) (y : ℝ) : ℂ :=
  (ζ*(kerrAxisLength M y:ℂ)-(M*m/Real.exp y:ℝ))^2-(M:ℂ)^2*ζ^2+2*M*m*ζ-1/4

/-- The potential in the forced equation (w''+Qw=S) on the real radial axis. -/
def kerrAxisAction (M : ℝ) (m : ℤ) (ζ : ℂ) (y : ℝ) (w : AngularCoefficients)
    (hw : SphericalDomain m w) : AngularCoefficients :=
  kerrAxisScalar M (m:ℝ) ζ y • w -
    (sphericalOperator m w hw + kerrAngularPerturbation M (coefficientCosineSquared m) ζ w)

private theorem kerrAxisScalar_im (M m : ℝ) (ζ : ℂ) (y : ℝ) :
    (kerrAxisScalar M m ζ y).im =
      2*ζ.im*(ζ.re*((kerrAxisLength M y)^2-M^2)-M*m*(kerrAxisLength M y/Real.exp y-1)) := by
  unfold kerrAxisScalar
  simp only [pow_two,div_ofNat_im,sub_im,add_im,mul_im,mul_re,sub_re,ofReal_im,ofReal_re,
    one_im,im_ofNat,re_ofNat,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
  ring

private theorem inner_im_eq_zero_of_swap {u v : AngularCoefficients}
    (h : ⟪v,u⟫_ℂ = ⟪u,v⟫_ℂ) : (⟪u,v⟫_ℂ).im = 0 := by
  have he := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) u v)
  rw [h,Complex.conj_im] at he
  linarith only [he]

private theorem kerrAxisAction_inner_im (M : ℝ) (m : ℤ) (ζ : ℂ) (y : ℝ)
    (w : AngularCoefficients) (hw : SphericalDomain m w) :
    (⟪w,kerrAxisAction M m ζ y w hw⟫_ℂ).im =
      2*ζ.im*(ζ.re*(((kerrAxisLength M y)^2-M^2)*‖w‖^2+
        M^2*(⟪w,coefficientCosineSquared m w⟫_ℂ).re) -
        M*(m:ℝ)*(kerrAxisLength M y/Real.exp y-1)*‖w‖^2) := by
  have hSphere := inner_im_eq_zero_of_swap (sphericalOperator_inner_symm m w w hw hw)
  have hCosine := inner_im_eq_zero_of_swap (coefficientCosineSquared_symmetric m w w)
  have hScalar : (⟪w,kerrAxisScalar M (m:ℝ) ζ y • w⟫_ℂ).im =
      (kerrAxisScalar M (m:ℝ) ζ y).im*‖w‖^2 := by
    have him : (⟪w,w⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) w
    have hre : (⟪w,w⟫_ℂ).re = ‖w‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
    rw [inner_smul_right,Complex.mul_im,him,hre,mul_zero,zero_add]
  have hPotential : (⟪w,kerrAngularPerturbation M (coefficientCosineSquared m) ζ w⟫_ℂ).im =
      -(2*M^2*ζ.re*ζ.im)*(⟪w,coefficientCosineSquared m w⟫_ℂ).re := by
    simp only [kerrAngularPerturbation,smul_apply,inner_smul_right,
      pow_two,Complex.mul_im,Complex.mul_re,hCosine,neg_im,neg_re,ofReal_im,ofReal_re,
      mul_zero,zero_mul,sub_zero,add_zero,zero_add]
    ring
  rw [kerrAxisAction,inner_sub_right,inner_add_right,Complex.sub_im,Complex.add_im,
    hSphere,zero_add,hPotential,hScalar,kerrAxisScalar_im]
  ring

/-- The signed imaginary part controls the full weighted angular norm on
the real radial axis at high real frequency. -/
theorem kerrAxisAction_highFrequency_im {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ : ℂ}
    (hη : 0 < ζ.im) (hhigh : 2*|(m:ℝ)| ≤ M*|ζ.re|) {σ : ℝ}
    (hσ : |σ| = 1) (hσu : σ*ζ.re = |ζ.re|) (y : ℝ) (w : AngularCoefficients)
    (hw : SphericalDomain m w) :
    (ζ.im*|ζ.re|/2)*(kerrAxisLength M y*‖w‖)^2 ≤ (σ*(⟪w,kerrAxisAction M m ζ y w hw⟫_ℂ).im) := by
  let x := Real.exp y
  let L := kerrAxisLength M y
  let D := L/x-1
  let b := (⟪w,coefficientCosineSquared m w⟫_ℂ).re
  let N := ‖w‖^2
  have hx : 0 < x := Real.exp_pos _
  have hM2 : 0 < 2*M := by positivity
  have hL : 0 < L := kerrAxisLength_pos hM _
  have hN : 0 ≤ N := sq_nonneg _
  have h2M : 2*M ≤ L := by
    change 2*M ≤ x+2*M+2*M^2/x
    linarith only [hx.le,show 0 ≤ 2*M^2/x by positivity]
  have hDx : 0 ≤ D := by
    have h : x ≤ L := by
      change x ≤ x+2*M+2*M^2/x
      linarith only [hM.le,show 0 ≤ 2*M^2/x by positivity]
    exact sub_nonneg.mpr ((one_le_div hx).mpr h)
  have hML : M/x ≤ L/(2*M) := by
    apply (le_div_iff₀ hM2).2
    calc
      _ = 2*M^2/x := by ring
      _ ≤ L := by change 2*M^2/x ≤ x+2*M+2*M^2/x; linarith
  have hD : M*D ≤ L^2/(2*M) := calc
    _ = L*(M/x)-M := by dsimp [D]; ring
    _ ≤ L*(M/x) := sub_le_self _ hM.le
    _ ≤ L*(L/(2*M)) := mul_le_mul_of_nonneg_left hML hL.le
    _ = _ := by ring
  have hMfreq : |(m:ℝ)|/(2*M) ≤ |ζ.re|/4 := by
    apply (div_le_iff₀ hM2).2
    nlinarith only [hhigh]
  have hRot : σ*(M*(m:ℝ)*D*N) ≤ (|ζ.re|/4)*L^2*N := calc
    _ ≤ |σ*(M*(m:ℝ)*D*N)| := le_abs_self _
    _ = |(m:ℝ)| * (M*D)*N := by
      simp only [abs_mul,hσ,one_mul,abs_of_pos hM,abs_of_nonneg hDx,abs_of_nonneg hN]
      ring
    _ ≤ (|(m:ℝ)| * (L^2/(2*M)))*N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) hN
    _ = (|(m:ℝ)|/(2*M))*L^2*N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMfreq (sq_nonneg _)) hN
  have hb : -N ≤ b := by
    have hb1 : ‖coefficientCosineSquared m w‖ ≤ ‖w‖ := by
      simpa only [one_mul] using
        (coefficientCosineSquared m).le_of_opNorm_le (coefficientCosineSquared_norm_le m) w
    have hb2 : |b| ≤ N := calc
      _ ≤ ‖⟪w,coefficientCosineSquared m w⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖w‖*‖coefficientCosineSquared m w‖ := norm_inner_le_norm _ _
      _ ≤ N := by rw [show N = ‖w‖*‖w‖ by dsimp [N]; ring]; exact
        mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)
    exact (abs_le.mp hb2).1
  have hL2 : L^2/2 ≤ L^2-2*M^2 := by
    nlinarith only [pow_le_pow_left₀ hM2.le h2M 2]
  have hAngular : L^2/2*N ≤ (L^2-M^2)*N+M^2*b := by
    nlinarith only [mul_le_mul_of_nonneg_right hL2 hN,
      mul_le_mul_of_nonneg_left hb (sq_nonneg M)]
  rw [kerrAxisAction_inner_im]
  change (ζ.im*|ζ.re|/2)*(L*‖w‖)^2 ≤
    σ*(2*ζ.im*(ζ.re*((L^2-M^2)*N+M^2*b)-M*(m:ℝ)*D*N))
  calc
    _ = 2*ζ.im*(|ζ.re| * (L^2/2*N)-(|ζ.re|/4)*L^2*N) := by dsimp [N]; ring
    _ ≤ 2*ζ.im*(|ζ.re| * ((L^2-M^2)*N+M^2*b)-σ*(M*(m:ℝ)*D*N)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub
        (mul_le_mul_of_nonneg_left hAngular (abs_nonneg _)) hRot) (by positivity)
    _ = _ := by rw [← hσu]; ring

/-- High-real-frequency estimate for the forced coupled radial equation with
vanishing currents at its two ends. -/
theorem kerrAxisAction_highFrequency_sq {M : ℝ} (hM : 0 < M) (m : ℤ) {ζ : ℂ}
    (hη : 0 < ζ.im) (hreal : ζ.re ≠ 0) (hhigh : 2*|(m:ℝ)| ≤ M*|ζ.re|)
    {w v S : ℝ → AngularCoefficients} (hS : Continuous S)
    (hDom : ∀ y, SphericalDomain m (w y))
    (hw : ∀ y, HasDerivAt w (v y) y)
    (hv : ∀ y, HasDerivAt v (S y-kerrAxisAction M m ζ y (w y) (hDom y)) y)
    (hl : Tendsto (fun y => (⟪w y,v y⟫_ℂ).im) atBot (𝓝 0))
    (hr : Tendsto (fun y => (⟪w y,v y⟫_ℂ).im) atTop (𝓝 0))
    (hInt : Integrable (fun y => (‖S y‖/kerrAxisLength M y)^2)) :
    Integrable (fun y => (kerrAxisLength M y*‖w y‖)^2) ∧
      (ζ.im*|ζ.re|/2)^2*(∫ y, (kerrAxisLength M y*‖w y‖)^2) ≤
        ∫ y, (‖S y‖/kerrAxisLength M y)^2 := by
  let σ := ζ.re/|ζ.re|
  have hpos : 0 < |ζ.re| := abs_pos.mpr hreal
  have hσ : |σ| = 1 := by dsimp [σ]; rw [abs_div,abs_abs,div_self hpos.ne']
  have hσu : σ*ζ.re = |ζ.re| := by
    dsimp [σ]
    rw [div_mul_eq_mul_div,← pow_two,← sq_abs,pow_two,mul_div_cancel_left₀ _ hpos.ne']
  have hL : Continuous (kerrAxisLength M) := by
    unfold kerrAxisLength
    exact (Real.continuous_exp.add continuous_const).add
      (continuous_const.div Real.continuous_exp fun y => (Real.exp_pos y).ne')
  have hW : Continuous w := continuous_iff_continuousAt.2 fun y => (hw y).continuousAt
  have hQ : Continuous (fun y => (⟪w y,kerrAxisAction M m ζ y (w y) (hDom y)⟫_ℂ).im) := by
    simp only [kerrAxisAction_inner_im]
    have hD : Continuous (fun y => kerrAxisLength M y/Real.exp y) :=
      hL.div Real.continuous_exp Real.exp_ne_zero
    have hCosine : Continuous (fun y => (⟪w y,coefficientCosineSquared m (w y)⟫_ℂ).re) :=
      Complex.continuous_re.comp (hW.inner ((coefficientCosineSquared m).continuous.comp hW))
    fun_prop
  exact Radial.radialWeighted_sq_estimate hL (kerrAxisLength_pos hM)
    (by positivity) hσ.le hS hQ hw hv hl hr hInt
    (fun y => kerrAxisAction_highFrequency_im hM m hη hhigh hσ hσu y (w y) (hDom y))

end
end ExtremalKerr.AngularSpectral
