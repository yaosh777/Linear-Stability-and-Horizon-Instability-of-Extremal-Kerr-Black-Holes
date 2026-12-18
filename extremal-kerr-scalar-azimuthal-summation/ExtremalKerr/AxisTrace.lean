import ExtremalKerr.EndpointError
import ExtremalKerr.KerrGreen

/-! Real-axis traces at a nonzero real endpoint frequency. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter Endpoint
open scoped Topology BoundedContinuousFunction

def inwardPath (s : ℝ) (k : ℂ) (y t : ℝ) : ℂ :=
  line (s*(Real.pi/2-k.arg)*t) y

theorem path_tendsto (s : ℝ) (k : ℂ) (y : ℝ) :
    Tendsto (inwardPath s k y) (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ)) := by
  have h : Continuous (inwardPath s k y) := by unfold inwardPath line; fun_prop
  have h' := h.continuousAt (x := (0:ℝ)) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  simpa [inwardPath,line] using h'

theorem path_eventually {s R k y : ℝ} (hs : s^2 = 1)
    (hy : Real.log (R/‖(k:ℂ)‖) < s*y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, inwardPath s k y t ∈ strip s k R := by
  have h₀ : 0 ≤ (k:ℂ).arg := arg_nonneg_iff.mpr (by simp)
  have hπ : (k:ℂ).arg ≤ Real.pi := arg_le_pi _
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (gt_mem_nhds zero_lt_one)] with t ht hu
  have ht' : 0 < t := ht
  have hU : t < 1 := hu
  unfold inwardPath
  change Real.log (R/‖(k:ℂ)‖) < s*(line _ y).re ∧
    -(k:ℂ).arg < s*(line _ y).im ∧ s*(line _ y).im < Real.pi-(k:ℂ).arg
  rw [line_re,line_im]
  have he : s*(s*(Real.pi/2-(k:ℂ).arg)*t) = (Real.pi/2-(k:ℂ).arg)*t := by
    calc
      _ = s^2*(Real.pi/2-(k:ℂ).arg)*t := by ring
      _ = _ := by rw [hs,one_mul]
  rw [he]
  refine ⟨hy,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hU.le) h₀,mul_pos (half_pos Real.pi_pos) ht']
  · nlinarith [mul_nonneg (sub_nonneg.mpr hU.le) (sub_nonneg.mpr hπ),
      mul_pos (half_pos Real.pi_pos) ht']

theorem endpoint_real (s y : ℝ) :
    endpointPosition s (y:ℂ) = (Real.exp (s*y):ℂ) := by
  rw [endpointPosition, ← ofReal_mul, ofReal_exp]

theorem axis_coordinate {s k y : ℝ} :
    toRay k (endpointPosition s (y:ℂ)) = -I * ((k*Real.exp (s*y):ℝ):ℂ) := by
  rw [endpoint_real,toRay,mul_assoc,ofReal_mul]

theorem axis_good {s k y : ℝ} (hk : k ≠ 0) :
    toRay k (endpointPosition s (y:ℂ)) ∈ slitPlane := by
  rw [mem_slitPlane_iff,axis_coordinate]
  right
  simp only [mul_im,neg_re,neg_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_add,neg_one_mul,neg_ne_zero]
  exact mul_ne_zero hk (Real.exp_ne_zero _)

theorem real_sign_norm {s : ℝ} (hs : s^2 = 1) : ‖(s:ℂ)‖ = 1 := by
  rw [norm_real,Real.norm_eq_abs]
  exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mpr
    (sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (by norm_num)))

theorem axis_state_errors {s k y : ℝ} {b c lam : ℂ} {q : ℂ → ℂ}
    (hs : s^2 = 1) (hk : k ≠ 0) (F : LogEnd s q k b c lam)
    (hy : Real.log (cutoff k b c lam/‖(k:ℂ)‖) < s*y) :
    let Z := ‖toRay k (endpointPosition s (y:ℂ))‖
    let K := cost b (c*(-I*k)) lam
    let A := endFactor s k b (y:ℂ)
    let u := onAxis F.state y
    ‖u.1‖ ≤ 2*‖A‖ ∧ ‖u.1-A‖ ≤ ‖A‖*(4*K/Z) ∧
      ‖u.2-phaseMomentum s k b (y:ℂ)‖ ≤ ‖A‖*(5*K+2*‖b‖+1) := by
  let P := inwardPath s k y
  have hP := path_tendsto s k y
  have hE := path_eventually hs hy
  have hkn : (k:ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hA := factor_continuousAt (b := b) (axis_good (s := s) (y := y) hk)
  have hV := phaseMomentum_continuousAt (b := b) (axis_good (s := s) (y := y) hk)
  have hF := (F.equation (y:ℂ)).continuousAt
  have hZ : ContinuousAt (fun Y => ‖toRay k (endpointPosition s Y)‖) (y:ℂ) := by
    unfold toRay endpointPosition
    fun_prop
  have hZ' : ‖toRay k (endpointPosition s (y:ℂ))‖ ≠ 0 := by
    rw [axis_coordinate, norm_mul, norm_neg, norm_I, one_mul, norm_ne_zero_iff]
    exact ofReal_ne_zero.mpr (mul_ne_zero hk (Real.exp_ne_zero _))
  have hK : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let Y := P t
      let z := ‖toRay k (endpointPosition s Y)‖
      let K := cost b (c*(-I*k)) lam
      let A := endFactor s k b Y
      let u := F.state Y
      ‖u.1‖ ≤ 2*‖A‖ ∧ ‖u.1-A‖ ≤ ‖A‖*(4*K/z) ∧
        ‖u.2-phaseMomentum s k b Y‖ ≤ ‖A‖*(5*K+2*‖b‖+1) := by
    filter_upwards [hE] with t ht
    dsimp only
    rw [F.agreement ht]
    exact state_errors (real_sign_norm hs) F.bound (strip_maps hkn (cutoff_pos _ _ _ _) ht)
  have h₁ := hF.fst.tendsto.comp hP
  have h₂ := hF.snd.tendsto.comp hP
  have h₃ := hA.tendsto.comp hP
  have h₄ := hV.tendsto.comp hP
  have hz := hZ.tendsto.comp hP
  unfold onAxis
  exact ⟨le_of_tendsto_of_tendsto h₁.norm (h₃.norm.const_mul 2) (hK.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (h₁.sub h₃).norm
      (h₃.norm.mul (tendsto_const_nhds.div hz hZ')) (hK.mono fun _ h => h.2.1),
    le_of_tendsto_of_tendsto (h₂.sub h₄).norm (h₃.norm.mul_const _) (hK.mono fun _ h => h.2.2)⟩

end
end ExtremalKerr.Radial.Entire
