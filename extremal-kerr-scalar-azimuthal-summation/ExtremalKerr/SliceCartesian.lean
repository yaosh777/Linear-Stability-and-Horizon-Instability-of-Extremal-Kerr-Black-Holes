import ExtremalKerr.SliceMetric
import ExtremalKerr.CauchyTimeJets

/-! The slice metric and the spatial differentiations in the Cartesian chart
on the punctured three-dimensional space. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set
open scoped ContDiff

abbrev SliceCartesian := Fin 3 → ℝ

def cartesianDot (u v : SliceCartesian) : ℝ := ∑ j, u j*v j

def cartesianRadius (x : SliceCartesian) : ℝ := √(cartesianDot x x)

def positiveRadius : Set SliceCartesian := {x | 0 < cartesianRadius x}

def cartesianNormal (x : SliceCartesian) : SliceCartesian :=
  (cartesianRadius x)⁻¹ • x

def cartesianRadial (x v : SliceCartesian) : ℝ := cartesianDot (cartesianNormal x) v

def cartesianAngular (x v : SliceCartesian) : SliceCartesian :=
  (cartesianRadius x)⁻¹ • (v-cartesianRadial x v • cartesianNormal x)

def cartesianAxialForm (x v : SliceCartesian) : ℝ :=
  cartesianNormal x 0*cartesianAngular x v 1-cartesianNormal x 1*cartesianAngular x v 0

def cartesianRho2 (M : ℝ) (x : SliceCartesian) : ℝ :=
  cartesianRadius x^2+M^2*(cartesianNormal x 2)^2

def cartesianLapseInvSq (M : ℝ) (x : SliceCartesian) : ℝ :=
  1+2*M*cartesianRadius x/cartesianRho2 M x

def cartesianShiftedRadial (M : ℝ) (x v : SliceCartesian) : ℝ :=
  cartesianRadial x v-M*cartesianAxialForm x v

/-- The induced metric in a single regular spatial chart, with no factor
of the inverse sine of the polar angle. -/
def cartesianMetric (M : ℝ) (x u v : SliceCartesian) : ℝ :=
  cartesianLapseInvSq M x*cartesianShiftedRadial M x u*cartesianShiftedRadial M x v+
    cartesianRho2 M x*cartesianDot (cartesianAngular x u) (cartesianAngular x v)

private theorem dot_smul_left (a : ℝ) (u v : SliceCartesian) :
    cartesianDot (a • u) v = a*cartesianDot u v := by
  simp only [cartesianDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem dot_smul_right (a : ℝ) (u v : SliceCartesian) :
    cartesianDot u (a • v) = a*cartesianDot u v := by
  simp only [cartesianDot,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,Finset.mul_sum]

private theorem dot_add_left (u v w : SliceCartesian) :
    cartesianDot (u+v) w = cartesianDot u w+cartesianDot v w := by
  simp only [cartesianDot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem dot_add_right (u v w : SliceCartesian) :
    cartesianDot u (v+w) = cartesianDot u v+cartesianDot u w := by
  simp only [cartesianDot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem dot_sub_left (u v w : SliceCartesian) :
    cartesianDot (u-v) w = cartesianDot u w-cartesianDot v w := by
  simp only [cartesianDot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

private theorem dot_sub_right (u v w : SliceCartesian) :
    cartesianDot u (v-w) = cartesianDot u v-cartesianDot u w := by
  simp only [cartesianDot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem dot_comm (u v : SliceCartesian) : cartesianDot u v = cartesianDot v u := by
  unfold cartesianDot
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem dot_self_nonneg (v : SliceCartesian) : 0 ≤ cartesianDot v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem dot_self_eq_zero {v : SliceCartesian} :
    cartesianDot v v = 0 → v = 0 := by
  intro h
  funext i
  have hi : v i*v i ≤ cartesianDot v v :=
    Finset.single_le_sum (f := fun j : Fin 3 => v j*v j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hz : v i*v i = 0 := le_antisymm (hi.trans_eq h) (mul_self_nonneg _)
  exact (mul_eq_zero.mp hz).elim id id

theorem cartesianRadius_sq (x : SliceCartesian) : cartesianRadius x^2 = cartesianDot x x :=
  Real.sq_sqrt (dot_self_nonneg x)

theorem cartesianNormal_unit {x : SliceCartesian} (hx : x ∈ positiveRadius) :
    cartesianDot (cartesianNormal x) (cartesianNormal x) = 1 := by
  change 0 < cartesianRadius x at hx
  rw [cartesianNormal,dot_smul_left,dot_smul_right,← cartesianRadius_sq]
  field_simp

theorem cartesianAngular_tangent {x : SliceCartesian} (hx : x ∈ positiveRadius) (v : SliceCartesian) :
    cartesianDot (cartesianNormal x) (cartesianAngular x v) = 0 := by
  rw [cartesianAngular,dot_smul_right,dot_sub_right,dot_smul_right,cartesianNormal_unit hx]
  simp only [cartesianRadial,mul_one,sub_self,mul_zero]

theorem cartesian_decompose {x : SliceCartesian} (hx : x ∈ positiveRadius) (v : SliceCartesian) :
    cartesianRadial x v • cartesianNormal x+cartesianRadius x • cartesianAngular x v = v := by
  change 0 < cartesianRadius x at hx
  rw [cartesianAngular,smul_smul,mul_inv_cancel₀ hx.ne',one_smul,add_sub_cancel]

private theorem cartesian_cartesianDot_smooth :
    ContDiff ℝ ∞ (fun p : SliceCartesian × SliceCartesian => cartesianDot p.1 p.2) := by
  unfold cartesianDot
  fun_prop

theorem cartesianRadius_continuous : Continuous cartesianRadius := by
  unfold cartesianRadius
  exact Real.continuous_sqrt.comp (cartesian_cartesianDot_smooth.continuous.comp
    (continuous_id.prodMk continuous_id))

theorem positiveRadius_open : IsOpen positiveRadius :=
  isOpen_Ioi.preimage cartesianRadius_continuous

theorem cartesianRadius_smooth : ContDiffOn ℝ ∞ cartesianRadius positiveRadius := by
  unfold cartesianRadius
  apply ((cartesian_cartesianDot_smooth.comp (contDiff_id.prodMk contDiff_id)).contDiffOn).sqrt
  intro x hx
  change cartesianDot x x ≠ 0
  rw [← cartesianRadius_sq]
  exact (pow_pos (show 0 < cartesianRadius x from hx) _).ne'

theorem cartesianNormal_smooth : ContDiffOn ℝ ∞ cartesianNormal positiveRadius := by
  unfold cartesianNormal
  exact (cartesianRadius_smooth.inv (fun _ hx => (show 0 < cartesianRadius _ from hx).ne')).smul
    contDiff_id.contDiffOn

theorem cartesianRho2_pos (M : ℝ) {x : SliceCartesian} (hx : x ∈ positiveRadius) :
    0 < cartesianRho2 M x :=
  add_pos_of_pos_of_nonneg (pow_pos (show 0 < cartesianRadius x from hx) _) (by positivity)

theorem cartesianLapseInvSq_pos {M : ℝ} (hM : 0 < M) {x : SliceCartesian} (hx : x ∈ positiveRadius) :
    0 < cartesianLapseInvSq M x :=
  add_pos one_pos (div_pos (mul_pos (mul_pos two_pos hM) (show 0 < cartesianRadius x from hx))
    (cartesianRho2_pos M hx))

theorem cartesianMetric_positive {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) {v : SliceCartesian} (hv : v ≠ 0) : 0 < cartesianMetric M x v v := by
  by_cases h : cartesianAngular x v = 0
  · have hr : cartesianRadial x v ≠ 0 := by
      intro hz
      apply hv
      simpa only [hz,h,zero_smul,smul_zero,add_zero] using (cartesian_decompose hx v).symm
    have hs : cartesianShiftedRadial M x v = cartesianRadial x v := by
      simp [cartesianShiftedRadial,cartesianAxialForm,h]
    simp only [cartesianMetric,h,hs,show cartesianDot 0 0 = 0 by simp [cartesianDot],mul_zero,add_zero]
    rw [mul_assoc,← pow_two]
    exact mul_pos (cartesianLapseInvSq_pos hM hx) (sq_pos_of_ne_zero hr)
  · have hh : 0 < cartesianDot (cartesianAngular x v) (cartesianAngular x v) :=
      lt_of_le_of_ne (dot_self_nonneg _) (fun e => h (dot_self_eq_zero e.symm))
    unfold cartesianMetric
    rw [mul_assoc,← pow_two]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (cartesianLapseInvSq_pos hM hx).le (sq_nonneg _))
      (mul_pos (cartesianRho2_pos M hx) hh)

/-- Smoothness of the coefficients, also on the sphere over the horizon. -/
theorem cartesianMetric_smooth (M : ℝ) (u v : SliceCartesian) :
    ContDiffOn ℝ ∞ (fun x => cartesianMetric M x u v) positiveRadius := by
  have hr := cartesianRadius_smooth
  have hn := cartesianNormal_smooth
  have hi := hr.inv (fun _ hx => (show 0 < cartesianRadius _ from hx).ne')
  have dot {f g : SliceCartesian → SliceCartesian}
      (hf : ContDiffOn ℝ ∞ f positiveRadius) (hg : ContDiffOn ℝ ∞ g positiveRadius) :
      ContDiffOn ℝ ∞ (fun x => cartesianDot (f x) (g x)) positiveRadius :=
    cartesian_cartesianDot_smooth.comp_contDiffOn (hf.prodMk hg)
  have eval {f : SliceCartesian → SliceCartesian} (hf : ContDiffOn ℝ ∞ f positiveRadius)
      (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => f x i) positiveRadius :=
    (contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : SliceCartesian → SliceCartesian)) i).comp_contDiffOn hf
  have radial (w : SliceCartesian) : ContDiffOn ℝ ∞ (fun x => cartesianRadial x w) positiveRadius :=
    dot hn contDiffOn_const
  have angular (w : SliceCartesian) : ContDiffOn ℝ ∞ (fun x => cartesianAngular x w) positiveRadius :=
    hi.smul (contDiffOn_const.sub ((radial w).smul hn))
  have shift (w : SliceCartesian) : ContDiffOn ℝ ∞ (fun x => cartesianShiftedRadial M x w) positiveRadius :=
    (radial w).sub (contDiffOn_const.mul (((eval hn 0).mul (eval (angular w) 1)).sub
      ((eval hn 1).mul (eval (angular w) 0))))
  have hρ : ContDiffOn ℝ ∞ (cartesianRho2 M) positiveRadius :=
    (hr.pow 2).add (contDiffOn_const.mul ((eval hn 2).pow 2))
  have hA : ContDiffOn ℝ ∞ (cartesianLapseInvSq M) positiveRadius :=
    contDiffOn_const.add ((contDiffOn_const.mul hr).div hρ (fun _ hx => (cartesianRho2_pos M hx).ne'))
  exact ((hA.mul (shift u)).mul (shift v)).add (hρ.mul (dot (angular u) (angular v)))

private theorem vec3_eval (a b c : ℝ) (i : Fin 3) :
    (![a,b,c] : SliceCartesian) i = if i = 0 then a else if i = 1 then b else c := by
  fin_cases i <;> rfl

private def polarNormal (θ a : ℝ) : SliceCartesian :=
  ![sin θ*cos a,sin θ*sin a,cos θ]

private def polarMeridian (θ a : ℝ) : SliceCartesian :=
  ![cos θ*cos a,cos θ*sin a,-sin θ]

private def polarParallel (a : ℝ) : SliceCartesian :=
  ![-sin a,cos a,0]

private theorem polar_basis (θ a : ℝ) :
    cartesianDot (polarNormal θ a) (polarNormal θ a) = 1 ∧
    cartesianDot (polarMeridian θ a) (polarMeridian θ a) = 1 ∧
    cartesianDot (polarParallel a) (polarParallel a) = 1 ∧
    cartesianDot (polarNormal θ a) (polarMeridian θ a) = 0 ∧
    cartesianDot (polarNormal θ a) (polarParallel a) = 0 ∧
    cartesianDot (polarMeridian θ a) (polarParallel a) = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [cartesianDot,Fin.sum_univ_three,polarNormal,polarMeridian,polarParallel,vec3_eval]
  · linear_combination sin θ^2*(sin_sq_add_cos_sq a)+(sin_sq_add_cos_sq θ)
  · linear_combination cos θ^2*(sin_sq_add_cos_sq a)+(sin_sq_add_cos_sq θ)
  · linear_combination sin_sq_add_cos_sq a
  · linear_combination (sin θ*cos θ)*(sin_sq_add_cos_sq a)
  · ring
  · ring

def cartesianPolarPoint (p : Point) : SliceCartesian :=
  p.1 • polarNormal p.2.1 p.2.2

theorem cartesianPolarPoint_continuous : Continuous cartesianPolarPoint := by
  have hθ : Continuous (fun p : Point => p.2.1) := continuous_fst.comp continuous_snd
  have ha : Continuous (fun p : Point => p.2.2) := continuous_snd.comp continuous_snd
  have hn : Continuous (fun p : Point => polarNormal p.2.1 p.2.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [polarNormal,vec3_eval]
    · exact (Real.continuous_sin.comp hθ).mul (Real.continuous_cos.comp ha)
    · exact (Real.continuous_sin.comp hθ).mul (Real.continuous_sin.comp ha)
    · exact Real.continuous_cos.comp hθ
  exact continuous_fst.smul hn

theorem cartesianRadius_polar {p : Point} (hp : 0 < p.1) :
    cartesianRadius (cartesianPolarPoint p) = p.1 := by
  unfold cartesianRadius cartesianPolarPoint
  rw [dot_smul_left,dot_smul_right,(polar_basis p.2.1 p.2.2).1,mul_one,← pow_two,Real.sqrt_sq hp.le]

theorem cartesianPolarPoint_pos {p : Point} (hp : 0 < p.1) :
    cartesianPolarPoint p ∈ positiveRadius := by
  change 0 < cartesianRadius (cartesianPolarPoint p)
  rwa [cartesianRadius_polar hp]

theorem cartesianNormal_polar {p : Point} (hp : 0 < p.1) :
    cartesianNormal (cartesianPolarPoint p) = polarNormal p.2.1 p.2.2 := by
  rw [cartesianNormal,cartesianRadius_polar hp,cartesianPolarPoint,smul_smul,
    inv_mul_cancel₀ hp.ne',one_smul]

theorem cartesianRho2_polar (M : ℝ) {p : Point} (hp : 0 < p.1) :
    cartesianRho2 M (cartesianPolarPoint p) = rho2 M p.1 p.2.1 := by
  rw [cartesianRho2,cartesianRadius_polar hp,cartesianNormal_polar hp]
  rfl

theorem cartesianLapseInvSq_polar (M : ℝ) {p : Point} (hp : 0 < p.1) :
    cartesianLapseInvSq M (cartesianPolarPoint p) = lapseInvSq M p.1 p.2.1 := by
  rw [cartesianLapseInvSq,cartesianRadius_polar hp,cartesianRho2_polar M hp,lapseInvSq,cross]

/-- The velocity with normalized polar and azimuthal components in the
regular Cartesian chart. -/
def cartesianPolarVelocity (p : Point) (u v w : ℝ) : SliceCartesian :=
  u • polarNormal p.2.1 p.2.2+p.1 • (v • polarMeridian p.2.1 p.2.2+w • polarParallel p.2.2)

theorem cartesianMetric_polar (M : ℝ) {p : Point} (hp : 0 < p.1) (u v w : ℝ) :
    cartesianMetric M (cartesianPolarPoint p) (cartesianPolarVelocity p u v w) (cartesianPolarVelocity p u v w) =
      sliceMetric M p.1 p.2.1 u v w := by
  let N := polarNormal p.2.1 p.2.2
  let D := polarMeridian p.2.1 p.2.2
  let A := polarParallel p.2.2
  let W := v • D+w • A
  let x := cartesianPolarPoint p
  let V := cartesianPolarVelocity p u v w
  obtain ⟨hNN,hDD,hAA,hND,hNA,hDA⟩ := polar_basis p.2.1 p.2.2
  have hR : cartesianRadial x V = u := by
    dsimp only [x,V,cartesianRadial,cartesianPolarVelocity]
    rw [cartesianNormal_polar hp,dot_add_right,dot_smul_right,dot_smul_right,dot_add_right,
      dot_smul_right,dot_smul_right,hNN,hND,hNA]
    ring
  have hA : cartesianAngular x V = W := by
    rw [cartesianAngular,hR]
    dsimp only [x,V,cartesianPolarVelocity]
    rw [cartesianRadius_polar hp,cartesianNormal_polar hp,add_sub_cancel_left,smul_smul,
      inv_mul_cancel₀ hp.ne',one_smul]
  have hAform : cartesianAxialForm x V = sin p.2.1*w := by
    rw [cartesianAxialForm,hA]
    dsimp only [x,W,D,A]
    rw [cartesianNormal_polar hp]
    simp only [polarNormal,polarMeridian,polarParallel,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination (sin p.2.1*w)*(sin_sq_add_cos_sq p.2.2)
  have hWW : cartesianDot W W = v^2+w^2 := by
    have hAD : cartesianDot A D = 0 := (dot_comm _ _).trans hDA
    dsimp only [W]
    simp only [dot_add_left,dot_add_right,dot_smul_left,dot_smul_right]
    have hhDD : cartesianDot D D = 1 := hDD
    have hhAA : cartesianDot A A = 1 := hAA
    have hhDA : cartesianDot D A = 0 := hDA
    rw [hhDD,hhDA,hAD,hhAA]
    ring
  change cartesianMetric M x V V = _
  rw [cartesianMetric,cartesianShiftedRadial,hR,hAform,hA,hWW]
  dsimp only [x]
  rw [cartesianLapseInvSq_polar M hp,cartesianRho2_polar M hp,sliceMetric]
  ring

/-- The ambient representation of a point on the initial slice as a
function of its regular Cartesian coordinates. -/
def cartesianSliceEmbed (x : SliceCartesian) : Ambient :=
  (0,cartesianRadius x,cartesianNormal x 0,cartesianNormal x 1,cartesianNormal x 2)

theorem cartesianSliceEmbed_polar {p : Point} (hp : 0 < p.1) :
    cartesianSliceEmbed (cartesianPolarPoint p) = embed (0,p) := by
  rw [cartesianSliceEmbed,cartesianRadius_polar hp,cartesianNormal_polar hp]
  rfl

theorem cartesianSliceEmbed_smooth : ContDiffOn ℝ ∞ cartesianSliceEmbed positiveRadius := by
  unfold cartesianSliceEmbed
  have hn (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => cartesianNormal x i) positiveRadius :=
    (contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : SliceCartesian → SliceCartesian)) i).comp_contDiffOn
      cartesianNormal_smooth
  exact contDiffOn_const.prodMk (cartesianRadius_smooth.prodMk ((hn 0).prodMk ((hn 1).prodMk (hn 2))))

def cartesianDirection (i : SpatialDir) (x : SliceCartesian) : SliceCartesian :=
  match i.val with
  | .T => 0
  | .R => cartesianNormal x
  | .X => ![x 2,0,-x 0]
  | .Y => ![0,x 2,-x 1]
  | .Z => ![-x 1,x 0,0]

theorem cartesianDirection_smooth (i : SpatialDir) :
    ContDiffOn ℝ ∞ (cartesianDirection i) positiveRadius := by
  obtain ⟨j,hj⟩ := i
  cases j with
  | T => exact (hj rfl).elim
  | R => exact cartesianNormal_smooth
  | X | Y | Z =>
    apply ContDiff.contDiffOn
    apply contDiff_pi.mpr
    intro k
    fin_cases k <;>
      norm_num [cartesianDirection,vec3_eval] <;> fun_prop

private theorem cartesianDirection_x (p : Point) :
    cartesianDirection ⟨.X,by decide⟩ (cartesianPolarPoint p) =
      cos p.2.2 • (p.1 • polarMeridian p.2.1 p.2.2)-
        (sin p.2.2*cos p.2.1) • (p.1 • polarParallel p.2.2) := by
  funext i
  fin_cases i <;>
    norm_num [cartesianDirection,cartesianPolarPoint,polarNormal,polarMeridian,polarParallel,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,vec3_eval]
  · linear_combination (-p.1*cos p.2.1)*(sin_sq_add_cos_sq p.2.2)
  · ring
  · ring

private theorem cartesianDirection_y (p : Point) :
    cartesianDirection ⟨.Y,by decide⟩ (cartesianPolarPoint p) =
      sin p.2.2 • (p.1 • polarMeridian p.2.1 p.2.2)+
        (cos p.2.2*cos p.2.1) • (p.1 • polarParallel p.2.2) := by
  funext i
  fin_cases i <;>
    norm_num [cartesianDirection,cartesianPolarPoint,polarNormal,polarMeridian,polarParallel,
      Pi.smul_apply,smul_eq_mul,Pi.add_apply,vec3_eval]
  · ring
  · linear_combination (-p.1*cos p.2.1)*(sin_sq_add_cos_sq p.2.2)
  · ring

private theorem cartesianDirection_z (p : Point) :
    cartesianDirection ⟨.Z,by decide⟩ (cartesianPolarPoint p) =
      sin p.2.1 • (p.1 • polarParallel p.2.2) := by
  funext i
  fin_cases i <;>
    norm_num [cartesianDirection,cartesianPolarPoint,polarNormal,polarParallel,
      Pi.smul_apply,smul_eq_mul,vec3_eval] <;>
    ring

private theorem cartesianPolarPoint_radial (p : Point) :
    HasDerivAt (fun r => cartesianPolarPoint (r,p.2)) (polarNormal p.2.1 p.2.2) p.1 := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [cartesianPolarPoint,Pi.smul_apply,smul_eq_mul,one_mul] using
    (hasDerivAt_id' p.1).mul_const (polarNormal p.2.1 p.2.2 i)

private theorem cartesianPolarPoint_meridian (p : Point) :
    HasDerivAt (fun θ => cartesianPolarPoint (p.1,θ,p.2.2)) (p.1 • polarMeridian p.2.1 p.2.2) p.2.1 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((hasDerivAt_sin p.2.1).mul_const (cos p.2.2)).const_mul p.1
  · exact ((hasDerivAt_sin p.2.1).mul_const (sin p.2.2)).const_mul p.1
  · exact (hasDerivAt_cos p.2.1).const_mul p.1

private theorem cartesianPolarPoint_parallel (p : Point) :
    HasDerivAt (fun a => cartesianPolarPoint (p.1,p.2.1,a)) (sin p.2.1 • (p.1 • polarParallel p.2.2)) p.2.2 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun a => p.1*(sin p.2.1*cos a)) (sin p.2.1*(p.1*(-sin p.2.2))) p.2.2
    convert ((hasDerivAt_cos p.2.2).const_mul (sin p.2.1)).const_mul p.1 using 1
    ring
  · change HasDerivAt (fun a => p.1*(sin p.2.1*sin a)) (sin p.2.1*(p.1*cos p.2.2)) p.2.2
    convert ((hasDerivAt_sin p.2.2).const_mul (sin p.2.1)).const_mul p.1 using 1
    ring
  · change HasDerivAt (fun _ => p.1*cos p.2.1) (sin p.2.1*(p.1*0)) p.2.2
    simpa only [mul_zero] using hasDerivAt_const p.2.2 (p.1*cos p.2.1)

def cartesianDifferentiate (i : SpatialDir) (F : SliceCartesian → ℝ) (x : SliceCartesian) : ℝ :=
  fderiv ℝ F x (cartesianDirection i x)

def cartesianIterate (F : SliceCartesian → ℝ) : SpatialWord → SliceCartesian → ℝ
  | [] => F
  | i::s => cartesianDifferentiate i (cartesianIterate F s)

theorem cartesianDifferentiate_smooth (i : SpatialDir) {F : SliceCartesian → ℝ}
    (hF : ContDiffOn ℝ ∞ F positiveRadius) :
    ContDiffOn ℝ ∞ (cartesianDifferentiate i F) positiveRadius :=
  (hF.fderiv_of_isOpen positiveRadius_open (by simp)).clm_apply (cartesianDirection_smooth i)

theorem cartesianIterate_smooth {F : SliceCartesian → ℝ} (hF : ContDiffOn ℝ ∞ F positiveRadius)
    (s : SpatialWord) : ContDiffOn ℝ ∞ (cartesianIterate F s) positiveRadius := by
  induction s with
  | nil => exact hF
  | cons i s ih => exact cartesianDifferentiate_smooth i ih

/-- The regular Cartesian derivative represents the same derivative as the
polar-chart frame expression. -/
theorem spatialDerivative_cartesian (i : SpatialDir) {F : SliceCartesian → ℝ}
    (hF : ContDiffOn ℝ ∞ F positiveRadius) {p : Point} (hp : 0 < p.1) (hθ : p.2.1 ∈ Ioo 0 π) :
    spatialDerivative i (F ∘ cartesianPolarPoint) p =
      cartesianDifferentiate i F (cartesianPolarPoint p) := by
  let x := cartesianPolarPoint p
  have hx : x ∈ positiveRadius := cartesianPolarPoint_pos hp
  have hd := ((hF.differentiableOn (by simp) _ hx).differentiableAt (positiveRadius_open.mem_nhds hx)).hasFDerivAt
  have hR := (hd.comp_hasDerivAt p.1 (cartesianPolarPoint_radial p)).deriv
  have hD := (hd.comp_hasDerivAt p.2.1 (cartesianPolarPoint_meridian p)).deriv
  have hA := (hd.comp_hasDerivAt p.2.2 (cartesianPolarPoint_parallel p)).deriv
  obtain ⟨j,hj⟩ := i
  unfold spatialDerivative cartesianDifferentiate
  simp only [Function.comp_def] at hR hD hA ⊢
  rw [hR,hD,hA]
  have hs := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  cases j with
  | T => exact (hj rfl).elim
  | R =>
    change _ = (fderiv ℝ F x) (cartesianNormal x)
    rw [cartesianNormal_polar hp]
    rfl
  | X =>
    rw [cartesianDirection_x,action]
    simp only [map_sub,map_smul,smul_eq_mul,x]
    field_simp [hs]
  | Y =>
    rw [cartesianDirection_y,action]
    simp only [map_add,map_smul,smul_eq_mul,x]
    field_simp [hs]
  | Z => rw [cartesianDirection_z]; rfl

/-- All spatial words in the initial energy agree with Cartesian-chart
differentiations. -/
theorem spatialIterate_cartesian {M : ℝ} (hM : 0 < M) {F : SliceCartesian → ℝ}
    (hF : ContDiffOn ℝ ∞ F positiveRadius) (s : SpatialWord) :
    EqOn (spatialIterate (F ∘ cartesianPolarPoint) s)
      (cartesianIterate F s ∘ cartesianPolarPoint) (sliceInterior M) := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons i s ih =>
    intro p hp
    exact (spatialDerivative_congr ih i hp).trans
      (spatialDerivative_cartesian i (cartesianIterate_smooth hF s) (hM.trans hp.1) hp.2.1)

theorem spatialIterate_cartesian_trace {M : ℝ} (hM : 0 < M) (f : Smooth Ambient) (s : SpatialWord) :
    EqOn (spatialIterate (sliceTrace f) s)
      (cartesianIterate (f.val ∘ cartesianSliceEmbed) s ∘ cartesianPolarPoint) (sliceInterior M) := by
  have he : EqOn (sliceTrace f) ((f.val ∘ cartesianSliceEmbed) ∘ cartesianPolarPoint) (sliceInterior M) := by
    intro p hp
    change f.val (embed (0,p)) = f.val (cartesianSliceEmbed (cartesianPolarPoint p))
    rw [cartesianSliceEmbed_polar (hM.trans hp.1)]
  exact (spatialIterate_congr he s).trans
    (spatialIterate_cartesian hM (f.property.comp_contDiffOn cartesianSliceEmbed_smooth) s)

/-- Components of a tangent vector in an orthonormal Cartesian coframe for
the induced spatial metric. -/
def cartesianToOrthonormal (M : ℝ) (x v : SliceCartesian) : SliceCartesian :=
  (√(cartesianLapseInvSq M x)*cartesianShiftedRadial M x v) • cartesianNormal x+
    √(cartesianRho2 M x) • cartesianAngular x v

/-- The inverse map from Cartesian orthonormal components. -/
def cartesianFromOrthonormal (M : ℝ) (x w : SliceCartesian) : SliceCartesian :=
  let N := cartesianNormal x
  let a := cartesianDot N w
  let b := N 0*w 1-N 1*w 0
  let ρ := √(cartesianRho2 M x)
  (a/√(cartesianLapseInvSq M x)+M*(b/ρ)) • N+
    (cartesianRadius x/ρ) • (w-a • N)

theorem cartesianToOrthonormal_metric {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (u v : SliceCartesian) :
    cartesianDot (cartesianToOrthonormal M x u) (cartesianToOrthonormal M x v) =
      cartesianMetric M x u v := by
  have hu := (dot_comm (cartesianAngular x u) (cartesianNormal x)).trans (cartesianAngular_tangent hx u)
  unfold cartesianToOrthonormal cartesianMetric
  simp only [dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,cartesianNormal_unit hx,
    cartesianAngular_tangent hx v,hu,mul_one,mul_zero,add_zero,zero_add]
  have hP := Real.sq_sqrt (cartesianRho2_pos M hx).le
  have hA := Real.sq_sqrt (cartesianLapseInvSq_pos hM hx).le
  linear_combination cartesianShiftedRadial M x u*cartesianShiftedRadial M x v*hA+
    cartesianDot (cartesianAngular x u) (cartesianAngular x v)*hP

theorem cartesianToFromOrthonormal {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (w : SliceCartesian) :
    cartesianToOrthonormal M x (cartesianFromOrthonormal M x w) = w := by
  let N := cartesianNormal x
  let a := cartesianDot N w
  let b := N 0*w 1-N 1*w 0
  let ρ := √(cartesianRho2 M x)
  let A := √(cartesianLapseInvSq M x)
  let Y := w-a • N
  let c := a/A+M*(b/ρ)
  let v := cartesianFromOrthonormal M x w
  have hρ : 0 < ρ := Real.sqrt_pos.2 (cartesianRho2_pos M hx)
  have hA : 0 < A := Real.sqrt_pos.2 (cartesianLapseInvSq_pos hM hx)
  have hr : 0 < cartesianRadius x := hx
  have hY : cartesianDot N Y = 0 := by
    dsimp only [Y]
    rw [dot_sub_right,dot_smul_right,show cartesianDot N N = 1 from cartesianNormal_unit hx]
    change a-a*1 = 0
    rw [mul_one,sub_self]
  have hv : v = c • N+(cartesianRadius x/ρ) • Y := rfl
  have hrV : cartesianRadial x v = c := by
    rw [hv]
    change cartesianDot N (c • N+(cartesianRadius x/ρ) • Y) = c
    rw [dot_add_right,dot_smul_right,dot_smul_right,show cartesianDot N N = 1 from cartesianNormal_unit hx,hY]
    ring
  have hAV : cartesianAngular x v = ρ⁻¹ • Y := by
    rw [cartesianAngular,hrV,hv]
    change (cartesianRadius x)⁻¹ • (c • N+(cartesianRadius x/ρ) • Y-c • N) = _
    rw [add_sub_cancel_left,smul_smul]
    congr 1
    field_simp [hr.ne']
  have hβ : cartesianAxialForm x v = b/ρ := by
    rw [cartesianAxialForm,hAV]
    change N 0*((ρ⁻¹ • Y) 1)-N 1*((ρ⁻¹ • Y) 0) = _
    dsimp only [Y,b]
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have hc : cartesianShiftedRadial M x v = a/A := by
    rw [cartesianShiftedRadial,hrV,hβ]
    exact add_sub_cancel_right _ _
  change (A*cartesianShiftedRadial M x v) • N+ρ • cartesianAngular x v = _
  rw [hc,hAV,show A*(a/A) = a by field_simp [hA.ne'],smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
  exact add_sub_cancel _ _

theorem cartesianFromOrthonormal_metric {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (u v : SliceCartesian) :
    cartesianMetric M x (cartesianFromOrthonormal M x u) (cartesianFromOrthonormal M x v) =
      cartesianDot u v := by
  rw [← cartesianToOrthonormal_metric hM hx,cartesianToFromOrthonormal hM hx,cartesianToFromOrthonormal hM hx]

def cartesianBasis (i : Fin 3) : SliceCartesian := fun j => if i = j then 1 else 0

theorem cartesianBasis_expansion (w : SliceCartesian) : (∑ i, w i • cartesianBasis i) = w := by
  funext j
  simp [cartesianBasis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

private theorem cartesianToOrthonormal_add (M : ℝ) (x u v : SliceCartesian) :
    cartesianToOrthonormal M x (u+v) = cartesianToOrthonormal M x u+cartesianToOrthonormal M x v := by
  funext j
  simp only [cartesianToOrthonormal,cartesianShiftedRadial,cartesianAxialForm,cartesianAngular,
    cartesianRadial,dot_add_right,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem cartesianToOrthonormal_smul (M a : ℝ) (x v : SliceCartesian) :
    cartesianToOrthonormal M x (a • v) = a • cartesianToOrthonormal M x v := by
  funext j
  simp only [cartesianToOrthonormal,cartesianShiftedRadial,cartesianAxialForm,cartesianAngular,
    cartesianRadial,dot_smul_right,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def cartesianOrthonormalMap (M : ℝ) (x : SliceCartesian) : SliceCartesian →ₗ[ℝ] SliceCartesian where
  toFun := cartesianToOrthonormal M x
  map_add' := cartesianToOrthonormal_add M x
  map_smul' a v := cartesianToOrthonormal_smul M a x v

theorem cartesianOrthonormalMap_injective {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) : Function.Injective (cartesianOrthonormalMap M x) := by
  intro u v h
  by_contra hn
  have hz : cartesianOrthonormalMap M x (u-v) = 0 := by rw [map_sub,h,sub_self]
  have hpos := cartesianMetric_positive hM hx (sub_ne_zero.mpr hn)
  rw [← cartesianToOrthonormal_metric hM hx] at hpos
  change 0 < cartesianDot (cartesianOrthonormalMap M x (u-v)) (cartesianOrthonormalMap M x (u-v)) at hpos
  simp [hz,cartesianDot] at hpos

def cartesianOrthonormalFrame (M : ℝ) (x : SliceCartesian) (j : Fin 3) : SliceCartesian :=
  cartesianFromOrthonormal M x (cartesianBasis j)

theorem cartesianOrthonormalFrame_orthonormal {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (i j : Fin 3) :
    cartesianMetric M x (cartesianOrthonormalFrame M x i) (cartesianOrthonormalFrame M x j) =
      if i = j then 1 else 0 := by
  unfold cartesianOrthonormalFrame
  rw [cartesianFromOrthonormal_metric hM hx]
  simp [cartesianDot,cartesianBasis,Finset.sum_ite_eq]

/-- The metric projections onto the orthonormal frame give the components
of the coordinate vector in that frame. -/
theorem cartesianOrthonormalFrame_components {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (v : SliceCartesian) (i : Fin 3) :
    cartesianMetric M x (cartesianOrthonormalFrame M x i) v = cartesianToOrthonormal M x v i := by
  rw [← cartesianToOrthonormal_metric hM hx,cartesianOrthonormalFrame,cartesianToFromOrthonormal hM hx]
  simp [cartesianDot,cartesianBasis,ite_mul,Finset.sum_ite_eq]

theorem cartesianOrthonormalFrame_expansion {M : ℝ} (hM : 0 < M) {x : SliceCartesian}
    (hx : x ∈ positiveRadius) (v : SliceCartesian) :
    (∑ i, cartesianMetric M x (cartesianOrthonormalFrame M x i) v • cartesianOrthonormalFrame M x i) = v := by
  apply cartesianOrthonormalMap_injective hM hx
  rw [map_sum]
  simp_rw [map_smul,cartesianOrthonormalFrame_components hM hx]
  have hb (i : Fin 3) : cartesianOrthonormalMap M x (cartesianOrthonormalFrame M x i) =
      cartesianBasis i :=
    cartesianToFromOrthonormal hM hx _
  simp_rw [hb]
  exact cartesianBasis_expansion _

theorem cartesianOrthonormalFrame_smooth {M : ℝ} (hM : 0 < M) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => cartesianOrthonormalFrame M x j) positiveRadius := by
  let w := cartesianBasis j
  have hn := cartesianNormal_smooth
  have eval {f : SliceCartesian → SliceCartesian} (hf : ContDiffOn ℝ ∞ f positiveRadius)
      (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => f x i) positiveRadius :=
    (contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : SliceCartesian → SliceCartesian)) i).comp_contDiffOn hf
  have a : ContDiffOn ℝ ∞ (fun x => cartesianDot (cartesianNormal x) w) positiveRadius :=
    cartesian_cartesianDot_smooth.comp_contDiffOn (hn.prodMk contDiffOn_const)
  have b : ContDiffOn ℝ ∞ (fun x => cartesianNormal x 0*w 1-cartesianNormal x 1*w 0) positiveRadius :=
    ((eval hn 0).mul contDiffOn_const).sub ((eval hn 1).mul contDiffOn_const)
  have hP : ContDiffOn ℝ ∞ (cartesianRho2 M) positiveRadius :=
    (cartesianRadius_smooth.pow 2).add (contDiffOn_const.mul ((eval hn 2).pow 2))
  have hA : ContDiffOn ℝ ∞ (cartesianLapseInvSq M) positiveRadius :=
    contDiffOn_const.add ((contDiffOn_const.mul cartesianRadius_smooth).div hP
      (fun _ hx => (cartesianRho2_pos M hx).ne'))
  have hPs := hP.sqrt (fun _ hx => (cartesianRho2_pos M hx).ne')
  have hAs := hA.sqrt (fun _ hx => (cartesianLapseInvSq_pos hM hx).ne')
  have hP₀ : ∀ x ∈ positiveRadius, √(cartesianRho2 M x) ≠ 0 :=
    fun _ hx => (Real.sqrt_pos.2 (cartesianRho2_pos M hx)).ne'
  have hA₀ : ∀ x ∈ positiveRadius, √(cartesianLapseInvSq M x) ≠ 0 :=
    fun _ hx => (Real.sqrt_pos.2 (cartesianLapseInvSq_pos hM hx)).ne'
  exact (((a.div hAs hA₀).add (contDiffOn_const.mul (b.div hPs hP₀))).smul hn).add
    ((cartesianRadius_smooth.div hPs hP₀).smul (contDiffOn_const.sub (a.smul hn)))

/-- Raising the index of a covector in the orthonormal frame and lowering
it with the coordinate metric recovers its coordinate pairing. -/
theorem cartesianMetric_raise {M : ℝ} (hM : 0 < M) {x : SliceCartesian} (hx : x ∈ positiveRadius)
    (a v : SliceCartesian) :
    cartesianMetric M x (∑ i, cartesianDot a (cartesianOrthonormalFrame M x i) •
      cartesianOrthonormalFrame M x i) v = cartesianDot a v := by
  let B := cartesianOrthonormalMap M x
  let e := cartesianOrthonormalFrame M x
  have h (i : Fin 3) : B (e i) = cartesianBasis i := cartesianToFromOrthonormal hM hx _
  have hd (i : Fin 3) : cartesianDot (cartesianBasis i) (B v) = cartesianMetric M x (e i) v := by
    rw [cartesianOrthonormalFrame_components hM hx]
    simp [B,cartesianOrthonormalMap,cartesianDot,cartesianBasis,ite_mul,Finset.sum_ite_eq]
  have hsum (q : Fin 3 → SliceCartesian) (z : SliceCartesian) :
      cartesianDot (∑ i, q i) z = ∑ i, cartesianDot (q i) z := by
    simp only [cartesianDot,Finset.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  rw [← cartesianToOrthonormal_metric hM hx]
  change cartesianDot (B (∑ i, cartesianDot a (e i) • e i)) (B v) = _
  rw [map_sum,hsum]
  simp_rw [map_smul,dot_smul_left,h,hd]
  calc
    (∑ i, cartesianDot a (e i)*cartesianMetric M x (e i) v) =
        cartesianDot (∑ i, cartesianMetric M x (e i) v • e i) a := by
      rw [hsum]
      apply Finset.sum_congr rfl
      intro i _
      rw [dot_smul_left,dot_comm (e i) a,mul_comm]
    _ = _ := by rw [cartesianOrthonormalFrame_expansion hM hx,dot_comm]

end
end ExtremalKerr.Chart.Energy.Frame
