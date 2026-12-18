import ExtremalKerr.KerrModeSpatial
import ExtremalKerr.RadialWeightedUniqueness

/-! Weighted uniqueness of the separated extremal Kerr radial equation. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter MeasureTheory Endpoint
open scoped Topology

/-- Logarithmic-radius square-integrability weight for the future-time transform. -/
def kerrAxisWeight (M η y : ℝ) : ℝ :=
  (M+Real.exp y) * Real.exp (-(2*M*η)*y + 2*M^2*η*Real.exp (-y))

theorem kerrAxisWeight_pos {M : ℝ} (hM : 0 < M) (η y : ℝ) :
    0 < kerrAxisWeight M η y := by
  unfold kerrAxisWeight
  positivity

theorem kerrAxisWeight_lower {M η : ℝ} (hM : 0 < M) (hη : 0 ≤ η) (y : ℝ) :
    M * Real.exp (-(2*M*η)*y) ≤ kerrAxisWeight M η y := by
  unfold kerrAxisWeight
  gcongr
  · exact le_add_of_nonneg_right (Real.exp_pos y).le
  · exact le_add_of_nonneg_right (by positivity)

private theorem weighted_end_ratios {M η : ℝ} (hM : 0 < M) (hη : 0 ≤ η)
    {F : ℝ → State} {l : Filter ℝ}
    (h : Tendsto (fun y => Real.exp ((2*M*η)*y) * ‖F y‖) l (𝓝 0)) :
    Tendsto (fun y => ‖(F y).1‖ / kerrAxisWeight M η y) l (𝓝 0) ∧
    Tendsto (fun y => ‖(F y).2‖ / kerrAxisWeight M η y) l (𝓝 0) := by
  have hB : Tendsto (fun y => Real.exp ((2*M*η)*y) * ‖F y‖ / M) l (𝓝 0) := by
    simpa using h.div_const M
  have hW (y : ℝ) : ‖F y‖ / kerrAxisWeight M η y ≤
      Real.exp ((2*M*η)*y) * ‖F y‖ / M := by
    apply (div_le_iff₀ (kerrAxisWeight_pos hM η y)).mpr
    calc
      ‖F y‖ = (Real.exp ((2*M*η)*y) * ‖F y‖ / M) *
          (M * Real.exp (-(2*M*η)*y)) := by
        rw [neg_mul,Real.exp_neg]
        field_simp [ne_of_gt hM,Real.exp_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left (kerrAxisWeight_lower hM hη y) (by positivity)
  refine ⟨squeeze_zero' (Eventually.of_forall fun y =>
      div_nonneg (norm_nonneg _) (kerrAxisWeight_pos hM η y).le) ?_ hB,
    squeeze_zero' (Eventually.of_forall fun y =>
      div_nonneg (norm_nonneg _) (kerrAxisWeight_pos hM η y).le) ?_ hB⟩
  · exact Eventually.of_forall fun y =>
      (div_le_div_of_nonneg_right (norm_fst_le (F y)) (kerrAxisWeight_pos hM η y).le).trans (hW y)
  · exact Eventually.of_forall fun y =>
      (div_le_div_of_nonneg_right (norm_snd_le (F y)) (kerrAxisWeight_pos hM η y).le).trans (hW y)

/-- The infinity outgoing state decays faster than any exponential in logarithmic radius. -/
private theorem outgoing_exp_axis {k b c lam : ℂ} {F : ℂ → State}
    {f : Amplitude (cutoff k b c lam)}
    (hk : 0 < k.im) (hb : 0 ≤ b.im) (hf : AmplitudeBound k b c lam f)
    (hF : EqOn F (endpointState 1 (outgoingField k b f) (outgoingMomentum k b f))
      (strip 1 k (cutoff k b c lam))) (a : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (a*t) * ‖F (t:ℂ)‖) atTop (𝓝 0) := by
  have hkn : k ≠ 0 := by intro h; simp [h] at hk
  have hkN : 0 < ‖k‖ := norm_pos_iff.mpr hkn
  obtain ⟨hL,hR⟩ := upper_arg hk
  let h := (Radial.phase k.arg).im
  have hh : 0 < h := Radial.phase_pos hL hR
  let X := fun t : ℝ => ‖k‖*Real.exp t
  have hX : Tendsto X atTop atTop := Real.tendsto_exp_atTop.const_mul_atTop hkN
  let C := (3+2*‖b‖+cost b (c*(-I*k)) lam) * ‖phaseConstant k b‖ * Real.exp (Real.pi*|b.re|)
  have hd : Tendsto (fun t : ℝ => (C / ‖k‖^a)*(X t^(a+1)*Real.exp (-h*X t))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a+1) h hh).comp hX).const_mul (C / ‖k‖^a)
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hd
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_gt_atTop (Real.log (cutoff k b c lam/‖k‖))]
    with t ht ht'
  have hY' := tail_member (s := 1) (θ := 0) (by norm_num)
    (by simpa using hL) (by simpa using hR) ht'
  have hEq : line 0 (1*t) = (t:ℂ) := by simp [line]
  have hY := hEq ▸ hY'
  have hw := strip_maps hkn (cutoff_pos _ _ _ _) hY'
  have he := endpoint_state_size (s := 1) (by norm_num) ht hb hf hw
  rw [hEq] at he
  obtain ⟨hn,hr⟩ := tail_coords (s := 1) (k := k) (θ := 0) (t := t) (by norm_num)
  rw [hEq] at hn hr
  simp only [ofReal_one] at hn
  simp only [ofReal_one,mul_zero,add_zero] at hr
  have hsize : ‖F (t:ℂ)‖ ≤ C*(X t*Real.exp (-h*X t)) := by
    rw [hF hY]
    apply he.trans_eq
    change C*(‖toRay k (endpointPosition 1 (t:ℂ))‖ *
      Real.exp (-(toRay k (endpointPosition 1 (t:ℂ))).re)) =
        C*(X t*Real.exp (-h*X t))
    rw [hn,hr]
    dsimp only [X,h]
    ring_nf
  apply (mul_le_mul_of_nonneg_left hsize (Real.exp_pos _).le).trans_eq
  have hXt : 0 < X t := mul_pos hkN (Real.exp_pos _)
  have hkP : ‖k‖^a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hkN _)
  have hPow : X t^a = ‖k‖^a * Real.exp (a*t) := by
    dsimp only [X]
    rw [Real.mul_rpow hkN.le (Real.exp_pos _).le, mul_comm a t, Real.exp_mul]
  rw [Real.rpow_add hXt,hPow,Real.rpow_one]
  field_simp

/-- Both outgoing comparison states are small relative to the physical weight at
their respective ends. -/
theorem kerrModeAxis_weightedEnds {M : ℝ} (hM : 0 < M) (m : ℝ)
    {p : ℂ × ℂ} (hp : p ∈ kerrModeParameters M m) (hζ : 0 < p.1.im) :
    (Tendsto (fun y => ‖(kerrHorizonAxis hM m p y).1‖ / kerrAxisWeight M p.1.im y) atBot (𝓝 0) ∧
     Tendsto (fun y => ‖(kerrHorizonAxis hM m p y).2‖ / kerrAxisWeight M p.1.im y) atBot (𝓝 0)) ∧
    (Tendsto (fun y => ‖(kerrInfinityAxis hM m p y).1‖ / kerrAxisWeight M p.1.im y) atTop (𝓝 0) ∧
     Tendsto (fun y => ‖(kerrInfinityAxis hM m p y).2‖ / kerrAxisWeight M p.1.im y) atTop (𝓝 0)) := by
  let H := kerrModeHorizon hM p hp
  let G := kerrModeInfinity hM p hp
  have hk : 0 < (kappa M m p.1).im := by rw [kappa_im]; positivity
  have hb : 0 ≤ (2*(M:ℂ)*p.1).im := by rw [b_im]; positivity
  have hβ := upper_arg hk
  have hH := outgoing_limit (s := -1) (θ := 0) (by norm_num) hp.2.2 hb
    (by simpa using hβ.1) (by simpa using hβ.2) H.bound
    (by simpa only [ofReal_neg,ofReal_one] using H.agreement)
  have hH' : Tendsto (fun y => kerrHorizonAxis hM m p y) atBot (𝓝 0) := by
    simpa [Function.comp_def,line,kerrHorizonAxis,logStateAt,hp,H] using
      hH.comp (tendsto_neg_atBot_atTop (G := ℝ))
  have hHn : Tendsto (fun y => ‖kerrHorizonAxis hM m p y‖) atBot (𝓝 0) := by
    simpa using hH'.norm
  have hWeightedH : Tendsto (fun y => Real.exp ((2*M*p.1.im)*y) * ‖kerrHorizonAxis hM m p y‖)
      atBot (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hHn
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    have harg : (2*M*p.1.im)*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr harg)
  have hWeightedG : Tendsto (fun y => Real.exp ((2*M*p.1.im)*y) * ‖kerrInfinityAxis hM m p y‖)
      atTop (𝓝 0) := by
    simpa [kerrInfinityAxis,logStateAt,hp,G] using
      outgoing_exp_axis hζ hb G.bound G.agreement (2*M*p.1.im)
  exact ⟨weighted_end_ratios hM hζ.le hWeightedH, weighted_end_ratios hM hζ.le hWeightedG⟩

/-- The radial equation of a regular angular parameter has trivial kernel under
the physical square-integrability condition. -/
theorem kerrModeAxis_unique_weighted {M : ℝ} (hM : 0 < M) (m : ℝ)
    {p : ℂ × ℂ} (hp : p ∈ kerrModeRegular hM m) (hζ : 0 < p.1.im)
    {u v : ℝ → ℂ} (hu : Solves (kerrModeAxisQ M m p) u v)
    (hi : Integrable fun y => ‖(kerrAxisWeight M p.1.im y : ℂ) * u y‖^2) :
    u = 0 ∧ v = 0 := by
  obtain ⟨hH,hG⟩ := kerrModeAxis_solves hM m hp.1
  obtain ⟨hHL,hGR⟩ := kerrModeAxis_weightedEnds hM m hp.1 hζ
  let a := kerrHorizonAxis hM m p
  let b := kerrInfinityAxis hM m p
  have hz (y : ℝ) : u y = 0 ∧ v y = 0 := by
    have hh := wronskian_zero_of_weighted_end hH hu (kerrAxisWeight_pos hM _) hi
      ⟨atBot,Or.inl rfl,hHL⟩ y
    have hg := wronskian_zero_of_weighted_end hG hu (kerrAxisWeight_pos hM _) hi
      ⟨atTop,Or.inr rfl,hGR⟩ y
    have hW : wr (a y).1 (a y).2 (b y).1 (b y).2 ≠ 0 := by
      exact (kerrModeAxis_wronskian hM m hp.1 y).trans_ne hp.2
    change wr (a y).1 (a y).2 (u y) (v y) = 0 at hh
    change wr (b y).1 (b y).2 (u y) (v y) = 0 at hg
    unfold wr at hW hh hg
    constructor
    · apply (mul_eq_zero.mp (show ((a y).1*(b y).2-(a y).2*(b y).1)*u y = 0 by
        linear_combination (b y).1*hh - (a y).1*hg)).resolve_left hW
    · apply (mul_eq_zero.mp (show ((a y).1*(b y).2-(a y).2*(b y).1)*v y = 0 by
        linear_combination (b y).2*hh - (a y).2*hg)).resolve_left hW
  exact ⟨funext fun y => (hz y).1,funext fun y => (hz y).2⟩

end
end ExtremalKerr.Radial.Entire
