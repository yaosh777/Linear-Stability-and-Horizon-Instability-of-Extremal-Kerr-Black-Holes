import ExtremalKerr.SliceCartesian

/-! The induced Levi-Civita connection and the correction terms for the
second and third covariant derivatives in Cartesian slice coordinates. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set
open scoped ContDiff

def cartesianPartial (i : Fin 3) (F : SliceCartesian → ℝ) (x : SliceCartesian) : ℝ :=
  fderiv ℝ F x (cartesianBasis i)

theorem cartesianPartial_smooth (i : Fin 3) {F : SliceCartesian → ℝ}
    (hF : ContDiffOn ℝ ∞ F positiveRadius) :
    ContDiffOn ℝ ∞ (cartesianPartial i F) positiveRadius :=
  (hF.fderiv_of_isOpen positiveRadius_open (by simp)).clm_apply contDiffOn_const

def cartesianMetricComponent (M : ℝ) (i j : Fin 3) (x : SliceCartesian) : ℝ :=
  cartesianMetric M x (cartesianBasis i) (cartesianBasis j)

theorem cartesianMetricComponent_smooth (M : ℝ) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (cartesianMetricComponent M i j) positiveRadius :=
  cartesianMetric_smooth M _ _

theorem cartesianMetric_symm (M : ℝ) (x u v : SliceCartesian) :
    cartesianMetric M x u v = cartesianMetric M x v u := by
  unfold cartesianMetric cartesianDot
  simp only [mul_comm (cartesianAngular x u _)]
  ring

theorem cartesianMetricComponent_symm (M : ℝ) (i j : Fin 3) :
    cartesianMetricComponent M i j = cartesianMetricComponent M j i :=
  funext fun x => cartesianMetric_symm M x _ _

/-- Christoffel symbols of the first kind, as a covector in coordinate
directions. The coordinate vector fields have zero brackets. -/
def cartesianChristoffelLower (M : ℝ) (i j : Fin 3) (x : SliceCartesian) : SliceCartesian :=
  fun k => (cartesianPartial i (cartesianMetricComponent M j k) x+
    cartesianPartial j (cartesianMetricComponent M i k) x-
      cartesianPartial k (cartesianMetricComponent M i j) x)/2

/-- Christoffel symbols of the second kind, obtained by raising the
covector index with the orthonormal frame. -/
def cartesianChristoffel (M : ℝ) (i j : Fin 3) (x : SliceCartesian) : SliceCartesian :=
  ∑ k, cartesianDot (cartesianChristoffelLower M i j x) (cartesianOrthonormalFrame M x k) •
    cartesianOrthonormalFrame M x k

theorem cartesianChristoffel_lower {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (i j k : Fin 3) :
    cartesianMetric M x (cartesianChristoffel M i j x) (cartesianBasis k) =
      cartesianChristoffelLower M i j x k := by
  rw [cartesianChristoffel,cartesianMetric_raise hM hx]
  simp [cartesianDot,cartesianBasis,mul_ite]

theorem cartesianChristoffel_symm (M : ℝ) (i j : Fin 3) (x : SliceCartesian) :
    cartesianChristoffel M i j x = cartesianChristoffel M j i x := by
  have e : cartesianChristoffelLower M i j x = cartesianChristoffelLower M j i x := by
    funext k
    unfold cartesianChristoffelLower
    rw [cartesianMetricComponent_symm M i j]
    ring
  simp only [cartesianChristoffel,e]

theorem cartesianChristoffel_metric_compatible {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (i j k : Fin 3) :
    cartesianMetric M x (cartesianChristoffel M i j x) (cartesianBasis k)+
      cartesianMetric M x (cartesianBasis j) (cartesianChristoffel M i k x) =
      cartesianPartial i (cartesianMetricComponent M j k) x := by
  rw [cartesianChristoffel_lower hM hx,
    cartesianMetric_symm M x (cartesianBasis j) (cartesianChristoffel M i k x),
    cartesianChristoffel_lower hM hx]
  unfold cartesianChristoffelLower
  rw [cartesianMetricComponent_symm M k j]
  ring

theorem cartesianChristoffel_smooth {M : ℝ} (hM : 0 < M) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (cartesianChristoffel M i j) positiveRadius := by
  have hL : ContDiffOn ℝ ∞ (cartesianChristoffelLower M i j) positiveRadius := by
    apply contDiffOn_pi.mpr
    intro k
    have h₁ := cartesianPartial_smooth i (cartesianMetricComponent_smooth M j k)
    have h₂ := cartesianPartial_smooth j (cartesianMetricComponent_smooth M i k)
    have h₃ := cartesianPartial_smooth k (cartesianMetricComponent_smooth M i j)
    exact ((h₁.add h₂).sub h₃).div_const 2
  have hDot : ContDiff ℝ ∞ (fun p : SliceCartesian × SliceCartesian => cartesianDot p.1 p.2) := by
    unfold cartesianDot
    fun_prop
  unfold cartesianChristoffel
  apply ContDiffOn.sum
  intro k _
  have hf := cartesianOrthonormalFrame_smooth hM k
  exact (hDot.comp_contDiffOn (hL.prodMk hf)).smul hf

/-- The Hessian of a scalar in the induced slice metric. -/
def cartesianHessian (M : ℝ) (F : SliceCartesian → ℝ) (i j : Fin 3) (x : SliceCartesian) : ℝ :=
  cartesianPartial i (cartesianPartial j F) x-
    ∑ k, cartesianChristoffel M i j x k*cartesianPartial k F x

/-- The third covariant derivative, with the first slot the derivative of
the Hessian. -/
def cartesianThird (M : ℝ) (F : SliceCartesian → ℝ) (i j k : Fin 3) (x : SliceCartesian) : ℝ :=
  cartesianPartial i (cartesianHessian M F j k) x-
    ((∑ l, cartesianChristoffel M i j x l*cartesianHessian M F l k x)+
     (∑ l, cartesianChristoffel M i k x l*cartesianHessian M F j l x))

theorem cartesianPartial_second (M : ℝ) (F : SliceCartesian → ℝ) (i j : Fin 3) (x : SliceCartesian) :
    cartesianPartial i (cartesianPartial j F) x =
      cartesianHessian M F i j x+∑ k, cartesianChristoffel M i j x k*cartesianPartial k F x := by
  rw [cartesianHessian,sub_add_cancel]

theorem cartesianSmooth_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SliceCartesian → E} (hF : ContDiffOn ℝ ∞ F positiveRadius)
    {x : SliceCartesian} (hx : x ∈ positiveRadius) : DifferentiableAt ℝ F x :=
  (hF.differentiableOn (by simp) x hx).differentiableAt (positiveRadius_open.mem_nhds hx)

private theorem cartesianPartial_sub (i : Fin 3) {F G : SliceCartesian → ℝ} {x : SliceCartesian}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    cartesianPartial i (fun y => F y-G y) x = cartesianPartial i F x-cartesianPartial i G x := by
  change (fderiv ℝ (F-G) x) (cartesianBasis i) = _
  rw [fderiv_sub hF hG]
  rfl

theorem cartesianPartial_mul (i : Fin 3) {F G : SliceCartesian → ℝ} {x : SliceCartesian}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    cartesianPartial i (fun y => F y*G y) x =
      cartesianPartial i F x*G x+F x*cartesianPartial i G x := by
  change (fderiv ℝ (F*G) x) (cartesianBasis i) = _
  rw [fderiv_mul hF hG]
  change F x*(fderiv ℝ G x) (cartesianBasis i)+G x*(fderiv ℝ F x) (cartesianBasis i) = _
  unfold cartesianPartial
  ring

private theorem cartesianPartial_sum {ι : Type*} (i : Fin 3) (s : Finset ι)
    {F : ι → SliceCartesian → ℝ} {x : SliceCartesian}
    (hF : ∀ j ∈ s, DifferentiableAt ℝ (F j) x) :
    cartesianPartial i (fun y => ∑ j ∈ s, F j y) x =
      ∑ j ∈ s, cartesianPartial i (F j) x := by
  unfold cartesianPartial
  rw [fderiv_fun_sum hF]
  simp

/-- The correction from ordinary third partial derivatives to third covariant
derivatives consists of bounded-order connection terms. -/
theorem cartesianPartial_third {M : ℝ} (hM : 0 < M) {F : SliceCartesian → ℝ}
    (hF : ContDiffOn ℝ ∞ F positiveRadius) {x : SliceCartesian} (hx : x ∈ positiveRadius)
    (i j k : Fin 3) :
    cartesianPartial i (cartesianPartial j (cartesianPartial k F)) x =
      cartesianThird M F i j k x+
      (∑ l, cartesianChristoffel M i j x l*cartesianHessian M F l k x)+
      (∑ l, cartesianChristoffel M i k x l*cartesianHessian M F j l x)+
      ∑ l, (cartesianPartial i (fun y => cartesianChristoffel M j k y l) x*cartesianPartial l F x+
        cartesianChristoffel M j k x l*cartesianPartial i (cartesianPartial l F) x) := by
  have hΓ (l : Fin 3) : DifferentiableAt ℝ (fun y => cartesianChristoffel M j k y l) x :=
    cartesianSmooth_differentiableAt ((contDiffOn_pi.mp (cartesianChristoffel_smooth hM j k)) l) hx
  have hD (l : Fin 3) : DifferentiableAt ℝ (cartesianPartial l F) x :=
    cartesianSmooth_differentiableAt (cartesianPartial_smooth l hF) hx
  have hS : DifferentiableAt ℝ (fun y => ∑ l, cartesianChristoffel M j k y l*cartesianPartial l F y) x :=
    DifferentiableAt.fun_sum (fun l _ => (hΓ l).mul (hD l))
  have hDD : DifferentiableAt ℝ (cartesianPartial j (cartesianPartial k F)) x :=
    cartesianSmooth_differentiableAt (cartesianPartial_smooth j (cartesianPartial_smooth k hF)) hx
  have hH : cartesianHessian M F j k = (fun y => cartesianPartial j (cartesianPartial k F) y-
      ∑ l, cartesianChristoffel M j k y l*cartesianPartial l F y) := rfl
  rw [cartesianThird,hH,cartesianPartial_sub i hDD hS]
  have hsum : cartesianPartial i (fun y => ∑ l, cartesianChristoffel M j k y l*cartesianPartial l F y) x =
      ∑ l, (cartesianPartial i (fun y => cartesianChristoffel M j k y l) x*cartesianPartial l F x+
        cartesianChristoffel M j k x l*cartesianPartial i (cartesianPartial l F) x) := by
    rw [cartesianPartial_sum i Finset.univ
      (F := fun l y => cartesianChristoffel M j k y l*cartesianPartial l F y)
      (fun l _ => (hΓ l).mul (hD l))]
    exact Finset.sum_congr rfl (fun l _ => cartesianPartial_mul i (hΓ l) (hD l))
  rw [hsum]
  ring

end
end ExtremalKerr.Chart.Energy.Frame
