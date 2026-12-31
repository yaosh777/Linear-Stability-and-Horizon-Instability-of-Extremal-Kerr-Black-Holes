import ExtremalKerr.KerrSystemMatrices
import ExtremalKerr.StationarySystemCutoff

/-! Uniform relative radial flux of the first-order Kerr system on a fixed
angular box, with no restriction on the radial coordinate. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Matrix Real Set StationarySymmetricSystem
open scoped ContDiff

private theorem waveFrameComponents_radial (d : Fin 4) (x : WaveCoordinates) :
    waveFrameComponents d x 0 = if d = 0 then 1 else 0 := by
  refine Fin.cases ?_ (fun j => ?_) d
  · rfl
  · fin_cases j <;> rfl

/-- The Cartesian radial flux is exactly the radial form of the Kerr
principal part. -/
theorem kerrCoordinate_radialPair {M : ℝ} (hM : 0 < M) (x : WaveCoordinates) (u w : Fin 6 → ℝ) :
    matrixPair ((kerrCoordinateSystem M hM).flux 0 x) u w =
      (kerrWavePrincipal M (waveEvent 0 x)).spatialForm 0
        (stateCoordinates.symm u) (stateCoordinates.symm w) := by
  rw [kerrCoordinate_fluxPair]
  simp [waveFrameComponents_radial]

private theorem safeRadius_lower {M : ℝ} (hM : 0 < M) (r : ℝ) : M/2 ≤ safeRadius M r := by
  by_cases hr : r ≤ M/2
  · have h := ramp_off ((div_le_iff₀ hM).2 (by linarith : 2*r ≤ 1*M))
    rw [safeRadius,h,mul_zero,add_zero]
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

private theorem kerr_timeWeight_lower {M : ℝ} (hM : 0 < M) (x : Ambient) :
    (M/4)^2 ≤ kerrTimeWeight M x := by
  have hR : M/4 ≤ kerrEffectiveRadius M x := by
    have h := safeRadius_lower (half_pos hM) x.2.1
    change M/4 ≤ safeRadius (M/2) x.2.1
    linarith only [h]
  have hR' : 0 ≤ kerrEffectiveRadius M x := (by positivity : 0 ≤ M/4).trans hR
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ M/4) hR 2
  unfold kerrTimeWeight kerrRhoSq
  linarith only [hsq,sq_nonneg M,sq_nonneg x.2.2.2.2,
    mul_nonneg (sq_nonneg M) (sq_nonneg x.2.2.2.2),mul_nonneg (by positivity : 0 ≤ 2*M) hR']

private theorem kerr_radialWeight_le_timeWeight {M : ℝ} (hM : 0 < M) (x : Ambient) :
    (kerrWavePrincipal M x).radialWeight ≤ (kerrWavePrincipal M x).timeWeight := by
  have hH : kerrRhoSq M x ≤ kerrTimeWeight M x :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (safeRadius_pos (half_pos hM) _).le)
  apply (div_le_iff₀ (kerrTimeWeight_pos hM x)).mpr
  change (kerrRhoSq M x)^2 ≤ kerrTimeWeight M x*kerrTimeWeight M x
  simpa only [pow_two] using pow_le_pow_left₀ (kerrRhoSq_pos hM x).le hH 2

private theorem kerr_angularShift_abs_bound {M : ℝ} (hM : 0 < M) (x : WaveCoordinates)
    (hBox : ∀ j : Fin 3, |x j.succ| ≤ 2) (j : Fin 3) :
    |(kerrWavePrincipal M (waveEvent 0 x)).angularShift j| ≤ 5*M := by
  have h₁ : |x 1| ≤ 2 := hBox 0
  have h₂ : |x 2| ≤ 2 := hBox 1
  have h₃ : |x 3| ≤ 2 := hBox 2
  fin_cases j
  · change |-M*x 3*x 2| ≤ 5*M
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hM.le]
    have h := mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))
    nlinarith only [mul_le_mul_of_nonneg_left h hM.le,hM.le]
  · change |M*x 3*x 1| ≤ 5*M
    rw [abs_mul,abs_mul,abs_of_nonneg hM.le]
    have h := mul_le_mul h₃ h₁ (abs_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))
    nlinarith only [mul_le_mul_of_nonneg_left h hM.le,hM.le]
  · change |M*(1-(x 3)^2)| ≤ 5*M
    rw [abs_mul,abs_of_nonneg hM.le,mul_comm _ M]
    apply mul_le_mul_of_nonneg_left _ hM.le
    have hs : (x 3)^2 ≤ 4 := calc
      _ ≤ (2 : ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x 3)) h₃ 2
      _ = 4 := by norm_num
    exact abs_le.mpr ⟨by linarith,by linarith [sq_nonneg (x 3)]⟩

private theorem radialForm_abs_le (p : WavePrincipal) {m : ℝ}
    (hM : m^2 ≤ p.timeWeight) (hD₀ : 0 ≤ p.radialWeight) (hD : p.radialWeight ≤ p.timeWeight)
    (hd : p.drift ∈ Icc 0 1) (hA : ∀ j, |p.angularShift j| ≤ 20*m) (u : WaveState) :
    |p.spatialForm 0 u u| ≤ 128*p.timeForm u u := by
  let z := u.2.1
  let q := u.2.2
  let Y (j : Fin 3) := q j.succ+p.angularShift j*q 0
  let e := p.timeForm u u
  have hH : 0 ≤ p.timeWeight := (sq_nonneg _).trans hM
  have he : e = u.1^2+p.timeWeight*z^2+p.radialWeight*(q 0)^2+∑ j, (Y j)^2 := by
    unfold e WavePrincipal.timeForm WavePrincipal.gradientForm
    simp only [z,q,Y,pow_two]
    ring
  have hSum : 0 ≤ ∑ j, (Y j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR : 0 ≤ p.radialWeight*(q 0)^2 := mul_nonneg hD₀ (sq_nonneg _)
  have hZ : 0 ≤ p.timeWeight*z^2 := mul_nonneg hH (sq_nonneg _)
  have he₀ : 0 ≤ e := by linarith [sq_nonneg u.1]
  have hE_R : |2*z*p.radialWeight*q 0| ≤ e := by
    have hAM : 2* |z| * |q 0| ≤ z^2+(q 0)^2 := by
      nlinarith only [sq_nonneg (|z|-|q 0|),sq_abs z,sq_abs (q 0)]
    calc
      _ = p.radialWeight*(2* |z| * |q 0|) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),abs_of_nonneg hD₀]
        ring
      _ ≤ p.radialWeight*(z^2+(q 0)^2) := mul_le_mul_of_nonneg_left hAM hD₀
      _ ≤ e := by linarith only [he,hSum,sq_nonneg u.1,
        mul_le_mul_of_nonneg_right hD (sq_nonneg z)]
  have hE_A (j : Fin 3) : |2*z*p.angularShift j*Y j| ≤ 20*e := by
    have hAM : 2*(m* |z|)* |Y j| ≤ m^2*z^2+(Y j)^2 := by
      nlinarith only [sq_nonneg (m* |z|-|Y j|),sq_abs z,sq_abs (Y j)]
    have hOne : (Y j)^2 ≤ ∑ k, (Y k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (Y k)) (Finset.mem_univ j)
    calc
      _ = (2* |z| * |Y j|)* |p.angularShift j| := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        ring
      _ ≤ (2* |z| * |Y j|)*(20*m) := mul_le_mul_of_nonneg_left (hA j) (by positivity)
      _ = 20*(2*(m* |z|)* |Y j|) := by ring
      _ ≤ 20*(m^2*z^2+(Y j)^2) := mul_le_mul_of_nonneg_left hAM (by norm_num)
      _ ≤ _ := by linarith only [he,hOne,hR,sq_nonneg u.1,
        mul_le_mul_of_nonneg_right hM (sq_nonneg z)]
  have hs : p.spatialForm 0 u u =
      -(p.drift*e + 2*z*p.radialWeight*q 0 + ∑ j, 2*z*p.angularShift j*Y j) := by
    have hSumEq : (∑ j, 2*z*p.angularShift j*Y j) = 2*z*(∑ j, p.angularShift j*Y j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold WavePrincipal.spatialForm
    rw [ite_eq_left rfl]
    change -p.drift*e - z*(p.radialWeight*q 0+(∑ j, p.angularShift j*Y j)) -
      z*(p.radialWeight*q 0+(∑ j, p.angularShift j*Y j)) = _
    rw [hSumEq]
    ring
  rw [hs,abs_neg]
  calc
    _ ≤ |p.drift*e + 2*z*p.radialWeight*q 0| + |∑ j, 2*z*p.angularShift j*Y j| := abs_add_le _ _
    _ ≤ (|p.drift*e|+|2*z*p.radialWeight*q 0|) + ∑ j, |2*z*p.angularShift j*Y j| :=
      add_le_add (abs_add_le _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (e+e) + ∑ _ : Fin 3, 20*e := by
      rw [abs_mul,abs_of_nonneg hd.1,abs_of_nonneg he₀]
      exact add_le_add (add_le_add (mul_le_of_le_one_left he₀ hd.2) hE_R)
        (Finset.sum_le_sum fun j _ => hE_A j)
    _ ≤ _ := by simp only [Fin.sum_univ_three]; linarith

/-- The bound is uniform in the radial coordinate on a fixed angular box
containing the whole physical sphere. -/
theorem kerrCoordinate_radialFlux_bound {M : ℝ} (hM : 0 < M) (x : WaveCoordinates)
    (hBox : ∀ j : Fin 3, |x j.succ| ≤ 2) (w : Fin 6 → ℝ) :
    |matrixPair ((kerrCoordinateSystem M hM).flux 0 x) w w| ≤
      128*matrixPair ((kerrCoordinateSystem M hM).mass x) w w := by
  rw [kerrCoordinate_radialPair,kerrCoordinate_massPair]
  apply radialForm_abs_le _
    (kerr_timeWeight_lower hM _) (kerrWavePrincipal_radial_pos hM _).le
    (kerr_radialWeight_le_timeWeight hM _)
    ⟨(kerrShiftSpeed_pos hM _).le,(kerrShiftSpeed_lt_one hM _).le⟩
  intro j
  exact (kerr_angularShift_abs_bound hM x hBox j).trans_eq (by ring)

/-- Convex cutoff of the time matrix preserves any bound on a relative
quadratic flux, provided the cutoff vanishes where the bound is unavailable. -/
theorem cutoffSystem_radialFlux_bound_on_support {E ι J : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] [Fintype J]
    (c : StationarySymmetricSystem E ι J) (a : J) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (h01 : ∀ x, q x ∈ Icc 0 1) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ x, q x ≠ 0 → ∀ w, |matrixPair (c.flux a x) w w| ≤ v*matrixPair (c.mass x) w w)
    (x : E) (w : ι → ℝ) :
    |matrixPair ((c.cutoffSystem q hq h01).flux a x) w w| ≤
      v*matrixPair ((c.cutoffSystem q hq h01).mass x) w w := by
  change |matrixPair (q x • c.flux a x) w w| ≤
    v*matrixPair (q x • c.mass x+(1-q x) • (1 : Matrix ι ι ℝ)) w w
  rw [matrixPair_smul_coefficients,abs_mul,abs_of_nonneg (h01 x).1,
    matrixPair_add_coefficients,matrixPair_smul_coefficients,matrixPair_smul_coefficients,
    matrixPair_one_self]
  have hN : 0 ≤ (1-q x)*(∑ i, (w i)^2) :=
    mul_nonneg (sub_nonneg.mpr (h01 x).2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hx : q x = 0
  · simp [hx]
    exact mul_nonneg hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · calc
      _ ≤ q x*(v*matrixPair (c.mass x) w w) := mul_le_mul_of_nonneg_left (h x hx w) (h01 x).1
      _ = v*(q x*matrixPair (c.mass x) w w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN) hv

end
end ExtremalKerr.Chart.Energy.Frame
