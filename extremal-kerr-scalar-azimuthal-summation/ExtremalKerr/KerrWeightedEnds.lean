import ExtremalKerr.KerrWeightedAxis
import ExtremalKerr.EndpointLower

/-! Sharp outgoing estimates with the weight of the future-time Laplace transform. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Metric Filter Endpoint
open scoped Topology BoundedContinuousFunction

private theorem endFactor_axis_size {s y : ℝ} {k b : ℂ} (hk : k ≠ 0) :
    ‖endFactor (s:ℂ) k b (y:ℂ)‖ =
      Real.exp (-(s*y)/2 - k.im*Real.exp (s*y) - b.im*(s*y)) := by
  have hx : endpointPosition (s:ℂ) (y:ℂ) = (Real.exp (s*y):ℂ) := by
    rw [endpointPosition,ofReal_exp,ofReal_mul]
  unfold endFactor
  rw [hx,phase_scaling hk (Real.exp_pos _),← mul_assoc (phaseConstant _ _) _ _,
    phaseConstant_cancel,one_mul,norm_mul,halfWeight,Endpoint.phase,norm_exp,norm_exp,
    ← ofReal_log (Real.exp_pos _).le,Real.log_exp,← Real.exp_add]
  congr 1
  simp only [add_re,div_ofNat_re,neg_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im]
  ring

private theorem endField_axis_size {s y : ℝ} {k b c lam : ℂ}
    {F : ℂ → State} {f : Amplitude (cutoff k b c lam)}
    (hk : 0 < k.im) (hf : AmplitudeBound k b c lam f)
    (hF : EqOn F (endpointState (s:ℂ) (outgoingField k b f) (outgoingMomentum k b f))
      (strip s k (cutoff k b c lam))) (hy : Real.log (cutoff k b c lam/‖k‖) < s*y) :
    ‖(F (y:ℂ)).1‖ ≤ 2 * Real.exp (-(s*y)/2 - k.im*Real.exp (s*y) - b.im*(s*y)) := by
  have hkn : k ≠ 0 := by intro h; simp [h] at hk
  obtain ⟨ha,hb⟩ := upper_arg hk
  have hy' : (y:ℂ) ∈ strip s k (cutoff k b c lam) := by
    change _ < s*(y:ℂ).re ∧ -k.arg < s*(y:ℂ).im ∧ s*(y:ℂ).im < Real.pi-k.arg
    simpa only [ofReal_re,ofReal_im,mul_zero] using
      And.intro hy (And.intro (neg_neg_of_pos ha) (sub_pos.mpr hb))
  have hw := strip_maps hkn (cutoff_pos _ _ _ _) hy'
  let x := toRay k (endpointPosition (s:ℂ) (y:ℂ))
  have hxn : x ≠ 0 := by
    unfold x toRay endpointPosition
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hkn) (Complex.exp_ne_zero _)
  let X : region (cutoff k b c lam) := ⟨x,openRegion_subset _ hw⟩
  have hn : ‖extended f x‖ ≤ 2 := by
    change ‖extended f X.val‖ ≤ 2
    rw [extended_apply]
    exact (f.norm_coe_le_norm X).trans hf.bounded
  rw [hF hy',state_formula f hxn]
  change ‖endFactor (s:ℂ) k b (y:ℂ) * extended f x‖ ≤ _
  rw [norm_mul,endFactor_axis_size hkn,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

private theorem cutoff_continuous (k b c : ℂ) : Continuous (cutoff k b c) := by
  unfold cutoff Endpoint.radius integralCost ratioBound residualBound
  fun_prop

private theorem cutoffAt_bounded {K : Set ℂ} (hK : IsCompact K) {k : ℂ} (hk : k ≠ 0)
    {lam : ℂ → ℂ} (hlam : Continuous lam) (b c : ℂ) :
    ∃ d : ℝ, ∀ ν ∈ K, Real.log (cutoff k b c (lam ν)/‖k‖) ≤ d := by
  have h := ((cutoff_continuous k b c).comp hlam).div_const ‖k‖
  have h' := h.log (fun ν => div_ne_zero (cutoff_pos k b c (lam ν)).ne' (norm_ne_zero_iff.mpr hk))
  obtain ⟨d,hd⟩ := (hK.image h').bddAbove
  exact ⟨d,fun ν hν => hd (mem_image_of_mem _ hν)⟩

private theorem logEnd_axis_state_size {s y : ℝ} (hs : s^2 = 1) (hy : 0 ≤ s*y)
    {k b c lam : ℂ} (hk : 0 < k.im) (hb : 0 ≤ b.im)
    {F : ℂ → State} {f : Amplitude (cutoff k b c lam)}
    (hf : AmplitudeBound k b c lam f)
    (hF : EqOn F (endpointState (s:ℂ) (outgoingField k b f) (outgoingMomentum k b f))
      (strip s k (cutoff k b c lam)))
    (ht : Real.log (cutoff k b c lam/‖k‖) < s*y) :
    ‖F (y:ℂ)‖ ≤
      ((3+2*‖b‖+cost b (c*(-I*k)) lam)*‖phaseConstant k b‖*Real.exp (Real.pi*|b.re|)*‖k‖) *
        (Real.exp (s*y)*Real.exp (-k.im*Real.exp (s*y))) := by
  let t := s*y
  have harg := upper_arg hk
  have hangle₀ : 0 < k.arg+s*0 := by simpa only [mul_zero,add_zero] using harg.1
  have hangle₁ : k.arg+s*0 < Real.pi := by simpa only [mul_zero,add_zero] using harg.2
  have hmem := tail_member (t := t) hs hangle₀ hangle₁ ht
  have hx := strip_maps (show k ≠ 0 by intro h; simp [h] at hk) (cutoff_pos k b c lam) hmem
  have hsize := endpoint_state_size hs hy hb hf hx
  obtain ⟨hnorm,hre⟩ := tail_coords (k := k) (θ := 0) (t := t) hs
  have hpolar : ‖k‖*(Radial.phase k.arg).im = k.im := by
    have h := congrArg Complex.im (polar k)
    simpa only [Complex.mul_im,ofReal_im,ofReal_re,zero_mul,add_zero] using h
  rw [mul_zero,add_zero,mul_right_comm, hpolar, mul_comm k.im] at hre
  have hline : line 0 (s*t) = (y:ℂ) := by
    have hst : s*t = y := by dsimp [t]; rw [← mul_assoc,← pow_two,hs,one_mul]
    simp [line,hst]
  rw [← hline,hF hmem]
  dsimp only at hsize
  rw [hnorm,hre] at hsize
  exact hsize.trans_eq (by dsimp [t]; ring)

private theorem logEnd_axis_state_compact_bound {K : Set ℂ} (hK : IsCompact K)
    {k b c : ℂ} (hk : 0 < k.im) (hb : 0 ≤ b.im)
    {lam : ℂ → ℂ} (hlam : Continuous lam) {s : ℝ} (hs : s^2 = 1) :
    ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ ∀ ν ∈ K, ∀ y, D ≤ s*y →
      ∀ {F : ℂ → State} {f : Amplitude (cutoff k b c (lam ν))},
      AmplitudeBound k b c (lam ν) f →
      EqOn F (endpointState (s:ℂ) (outgoingField k b f) (outgoingMomentum k b f))
        (strip s k (cutoff k b c (lam ν))) →
      ‖F (y:ℂ)‖ ≤ C*(Real.exp (s*y)*Real.exp (-k.im*Real.exp (s*y))) := by
  have hkn : k ≠ 0 := by intro h; simp [h] at hk
  obtain ⟨d,hd⟩ := cutoffAt_bounded hK hkn hlam b c
  let A := fun ν => (3+2*‖b‖+cost b (c*(-I*k)) (lam ν))*
    ‖phaseConstant k b‖*Real.exp (Real.pi*|b.re|)*‖k‖
  have hA : Continuous A := by
    unfold A cost residualBound
    fun_prop
  obtain ⟨C,hC⟩ := (hK.image hA).bddAbove
  let D := max 0 (d+1)
  refine ⟨D,max 0 C,le_max_left _ _,le_max_left _ _,?_⟩
  intro ν hν y hy F f hf hF
  have hy₀ : 0 ≤ s*y := (le_max_left _ _).trans hy
  have hdy : d < s*y := (lt_add_one d).trans_le ((le_max_right _ _).trans hy)
  have hlt := (hd ν hν).trans_lt hdy
  exact (logEnd_axis_state_size hs hy₀ hk hb hf hF hlt).trans
    (mul_le_mul_of_nonneg_right ((hC (mem_image_of_mem A hν)).trans (le_max_right _ _)) (by positivity))

/-- Both components of each selected endpoint state decay uniformly over
compact separation parameter sets at fixed positive imaginary frequency. -/
theorem kerrModeAxis_compact_state_decay {M : ℝ} (hM : 0 < M) (m : ℝ)
    {ζ : ℂ} (hζ : 0 < ζ.im) {K : Set ℂ} (hK : IsCompact K) :
    ∃ D C₁ C₂ : ℝ, 0 ≤ D ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ ν ∈ K, ∀ y ≤ -D, ‖kerrHorizonAxis hM m (ζ,ν) y‖ ≤
        C₁*(Real.exp (-y)*Real.exp (-(kappa M m ζ).im*Real.exp (-y)))) ∧
      (∀ ν ∈ K, ∀ y ≥ D, ‖kerrInfinityAxis hM m (ζ,ν) y‖ ≤
        C₂*(Real.exp y*Real.exp (-ζ.im*Real.exp y))) := by
  let b := 2*(M:ℂ)*ζ
  let lam := radialSeparation M m ζ
  have hlam : Continuous lam := by unfold lam radialSeparation; fun_prop
  have hκ : 0 < (kappa M m ζ).im := by rw [kappa_im]; positivity
  have hb : 0 ≤ b.im := by dsimp [b]; rw [b_im]; positivity
  obtain ⟨d₁,C₁,hd₁,hC₁,h₁⟩ := logEnd_axis_state_compact_bound (c := ζ)
    hK hκ hb hlam (s := -1) (by norm_num)
  obtain ⟨d₂,C₂,_,hC₂,h₂⟩ := logEnd_axis_state_compact_bound (c := kappa M m ζ)
    hK hζ hb hlam (s := 1) (by norm_num)
  let D := max d₁ d₂
  refine ⟨D,C₁,C₂,hd₁.trans (le_max_left _ _),hC₁,hC₂,?_,?_⟩
  · intro ν hν y hy
    have hp : (ζ,ν) ∈ kerrModeParameters M m := kerrModeParameters_of_pos_im hM hζ
    let H := kerrModeHorizon hM (ζ,ν) hp
    have ht : d₁ ≤ (-1:ℝ)*y := (le_max_left _ _).trans (by linarith)
    have ha := h₁ ν hν y ht H.bound (by
      simpa only [ofReal_neg,ofReal_one] using H.agreement)
    simpa only [kerrHorizonAxis,logStateAt,dite_eq_left hp,H,neg_one_mul] using ha
  · intro ν hν y hy
    have hp : (ζ,ν) ∈ kerrModeParameters M m := kerrModeParameters_of_pos_im hM hζ
    let G := kerrModeInfinity hM (ζ,ν) hp
    have ht : d₂ ≤ (1:ℝ)*y := (le_max_right _ _).trans (by simpa only [one_mul] using hy)
    have ha := h₂ ν hν y ht G.bound G.agreement
    simpa only [kerrInfinityAxis,logStateAt,dite_eq_left hp,G,one_mul] using ha

/-- Uniform estimates on the first components retain the Coulomb power at both
ends. At the horizon its exponential and power cancel against the transform weight. -/
theorem kerrModeAxis_weighted_tailBounds {M : ℝ} (hM : 0 < M) (m : ℝ) {ζ : ℂ}
    (hζ : 0 < ζ.im) {K : Set ℂ} (hK : IsCompact K) :
    ∃ D Cleft Cright : ℝ, 0 ≤ D ∧ 0 ≤ Cleft ∧ 0 ≤ Cright ∧
      (∀ ν ∈ K, ∀ y ≤ -D,
        kerrAxisWeight M ζ.im y * ‖(kerrHorizonAxis hM m (ζ,ν) y).1‖ ≤
          Cleft * Real.exp (y/2)) ∧
      (∀ ν ∈ K, ∀ y ≥ D,
        kerrAxisWeight M ζ.im y * ‖(kerrInfinityAxis hM m (ζ,ν) y).1‖ ≤
          Cright * Real.exp (-y/2)) := by
  let κ := kappa M m ζ
  let b := 2*(M:ℂ)*ζ
  let lam := radialSeparation M m ζ
  have hκ : 0 < κ.im := by dsimp [κ]; rw [kappa_im]; positivity
  have hζn : ζ ≠ 0 := by intro h; simp [h] at hζ
  have hκn : κ ≠ 0 := by intro h; simp [h] at hκ
  have hB : b.im = 2*M*ζ.im := b_im M ζ
  have hlam : Continuous lam := by unfold lam radialSeparation; fun_prop
  let cutoffAt (k c : ℂ) (ν : ℂ) := Real.log (cutoff k b c (lam ν) / ‖k‖)
  have hc' (k c : ℂ) (hk : k ≠ 0) : ∃ d, ∀ ν ∈ K, cutoffAt k c ν ≤ d :=
    cutoffAt_bounded hK hk hlam b c
  obtain ⟨dleft,hdleft⟩ := hc' κ ζ hκn
  obtain ⟨dright,hdright⟩ := hc' ζ κ hζn
  have hLog : Tendsto (fun t : ℝ => (M+t)*Real.exp (-ζ.im*t)) atTop (𝓝 0) := by
    have h₁ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 ζ.im hζ
    have h₂ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ζ.im hζ
    simpa only [Real.rpow_zero,Real.rpow_one,one_mul,mul_zero,zero_add,add_mul,mul_assoc] using
      (h₁.const_mul M).add h₂
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp
    ((hLog.comp Real.tendsto_exp_atTop).eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num)))
  let D := max 0 (max d₀ (max (dleft+1) (dright+1)))
  have hD : 0 ≤ D := le_max_left _ _
  have hDd : d₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDleft : dleft < D := (lt_add_one _).trans_le
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDright : dright < D := (lt_add_one _).trans_le
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hExp (A B T : ℝ) : T*Real.exp A*(2*Real.exp B) = 2*T*Real.exp (A+B) := by
    rw [Real.exp_add]
    ring
  refine ⟨D,2*(M+1),2*Real.exp (2*M^2*ζ.im),hD,by positivity,by positivity,?_,?_⟩
  · intro ν hν y hy
    have hp : (ζ,ν) ∈ kerrModeParameters M m := ⟨hζ.le,hζn,hκn⟩
    let H := kerrModeHorizon hM (ζ,ν) hp
    have ht : cutoffAt κ ζ ν < (-1:ℝ)*y := (hdleft ν hν).trans_lt (by linarith)
    have he := endField_axis_size (s := -1) hκ H.bound
      (by simpa only [ofReal_neg,ofReal_one] using H.agreement) ht
    have hg : ‖(kerrHorizonAxis hM m (ζ,ν) y).1‖ ≤
        2 * Real.exp (y/2 - (2*M^2*ζ.im)*Real.exp (-y) + (2*M*ζ.im)*y) := by
      have hEq : -((-1:ℝ)*y)/2 - κ.im*Real.exp ((-1:ℝ)*y) - b.im*((-1:ℝ)*y) =
          y/2 - (2*M^2*ζ.im)*Real.exp (-y) + (2*M*ζ.im)*y := by
        rw [hB,show κ.im = 2*M^2*ζ.im from kappa_im _ _ _]
        simp only [neg_mul,one_mul]
        ring
      rw [hEq] at he
      simpa only [kerrHorizonAxis,logStateAt,dite_eq_left hp,H] using he
    apply (mul_le_mul_of_nonneg_left hg (kerrAxisWeight_pos hM _ _).le).trans
    have hcanc : kerrAxisWeight M ζ.im y *
        (2*Real.exp (y/2 - (2*M^2*ζ.im)*Real.exp (-y) + (2*M*ζ.im)*y)) =
        2*(M+Real.exp y)*Real.exp (y/2) := by
      unfold kerrAxisWeight
      rw [hExp]
      congr 2
      ring
    rw [hcanc]
    have hEy : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    gcongr
  · intro ν hν y hy
    have hp : (ζ,ν) ∈ kerrModeParameters M m := ⟨hζ.le,hζn,hκn⟩
    let G := kerrModeInfinity hM (ζ,ν) hp
    have ht : cutoffAt ζ κ ν < (1:ℝ)*y := (hdright ν hν).trans_lt (by linarith)
    have he := endField_axis_size (s := 1) hζ G.bound G.agreement ht
    rw [hB,one_mul] at he
    have hg : ‖(kerrInfinityAxis hM m (ζ,ν) y).1‖ ≤
        2 * Real.exp (-y/2 - ζ.im*Real.exp y - (2*M*ζ.im)*y) := by
      simpa only [kerrInfinityAxis,logStateAt,dite_eq_left hp,G] using he
    apply (mul_le_mul_of_nonneg_left hg (kerrAxisWeight_pos hM _ _).le).trans
    have hy₀ : 0 ≤ y := hD.trans hy
    have hdec := hd₀ y (hDd.trans hy)
    have harg : -(4*M*ζ.im)*y + 2*M^2*ζ.im*Real.exp (-y) ≤ 2*M^2*ζ.im := by
      have h₁ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ 4*M*ζ.im by positivity)) hy₀
      have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy₀))
        (show 0 ≤ 2*M^2*ζ.im by positivity)
      linarith
    have heq : kerrAxisWeight M ζ.im y *
        (2 * Real.exp (-y/2 - ζ.im*Real.exp y - (2*M*ζ.im)*y)) =
        2*((M+Real.exp y)*Real.exp (-ζ.im*Real.exp y)) *
          Real.exp (-(4*M*ζ.im)*y + 2*M^2*ζ.im*Real.exp (-y)) * Real.exp (-y/2) := by
      unfold kerrAxisWeight
      rw [hExp]
      have hRhs (T A B C : ℝ) : 2*(T*Real.exp A)*Real.exp B*Real.exp C =
          2*T*Real.exp (A+B+C) := by rw [Real.exp_add,Real.exp_add]; ring
      rw [hRhs]
      congr 2
      ring
    rw [heq]
    have hdec' : (M+Real.exp y)*Real.exp (-ζ.im*Real.exp y) ≤ 1 := hdec
    calc
      _ ≤ 2*1*Real.exp (2*M^2*ζ.im)*Real.exp (-y/2) := by
        gcongr
      _ = _ := by rw [mul_one]

/-- Bounds for the two outgoing comparison factors divided by the transform
weight. The bounds are uniform on compact sets of separation parameters. -/
theorem kerrModeAxis_reciprocal_tailBounds {M : ℝ} (hM : 0 < M) (m : ℝ) {ζ : ℂ}
    (hζ : 0 < ζ.im) {K : Set ℂ} (hK : IsCompact K) :
    ∃ D Cleft Cright : ℝ, 0 ≤ D ∧ 0 ≤ Cleft ∧ 0 ≤ Cright ∧
      (∀ ν ∈ K, ∀ y ≤ -D,
        ‖(kerrHorizonAxis hM m (ζ,ν) y).1‖ / kerrAxisWeight M ζ.im y ≤
          Cleft * Real.exp (y/2)) ∧
      (∀ ν ∈ K, ∀ y ≥ D,
        ‖(kerrInfinityAxis hM m (ζ,ν) y).1‖ / kerrAxisWeight M ζ.im y ≤
          Cright * Real.exp (-y/2)) := by
  let κ := kappa M m ζ
  let b := 2*(M:ℂ)*ζ
  let lam := radialSeparation M m ζ
  have hκ : 0 < κ.im := by dsimp [κ]; rw [kappa_im]; positivity
  have hζn : ζ ≠ 0 := by intro h; simp [h] at hζ
  have hκn : κ ≠ 0 := by intro h; simp [h] at hκ
  have hB : b.im = 2*M*ζ.im := b_im M ζ
  have hlam : Continuous lam := by unfold lam radialSeparation; fun_prop
  obtain ⟨d,hd⟩ := cutoffAt_bounded hK hζn hlam b κ
  obtain ⟨D,Cleft,Cright,hD,hCL,hCR,hLeft,hRight⟩ := kerrModeAxis_weighted_tailBounds hM m hζ hK
  let L := max D (d+1)
  have hDL : D ≤ L := le_max_left _ _
  have hL : 0 ≤ L := hD.trans hDL
  have hLower (y : ℝ) : M*Real.exp (-(2*M*ζ.im)*y) ≤ kerrAxisWeight M ζ.im y := by
    unfold kerrAxisWeight
    gcongr
    · exact le_add_of_nonneg_right (Real.exp_pos y).le
    · exact le_add_of_nonneg_right (by positivity)
  refine ⟨L,Cleft/M^2,2/M,hL,by positivity,by positivity,?_,?_⟩
  · intro ν hν y hy
    let w := kerrAxisWeight M ζ.im y
    let N := ‖(kerrHorizonAxis hM m (ζ,ν) y).1‖
    have hp : 0 < w := kerrAxisWeight_pos hM _ _
    have hExp : 1 ≤ Real.exp (-(2*M*ζ.im)*y) :=
      Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
        (by linarith))
    have hM₁ : M ≤ w :=
      (le_mul_of_one_le_right hM.le hExp).trans (hLower y)
    have hW : w*N ≤ Cleft*Real.exp (y/2) := hLeft ν hν y (by linarith)
    calc
      N/w = (w*N)/w^2 := by field_simp
      _ ≤ (Cleft*Real.exp (y/2))/w^2 :=
        div_le_div_of_nonneg_right hW (sq_nonneg _)
      _ ≤ (Cleft*Real.exp (y/2))/M^2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM) (by gcongr)
      _ = _ := by ring
  · intro ν hν y hy
    have hp : (ζ,ν) ∈ kerrModeParameters M m := ⟨hζ.le,hζn,hκn⟩
    let G := kerrModeInfinity hM (ζ,ν) hp
    have ht : Real.log (cutoff ζ b κ (lam ν)/‖ζ‖) < (1:ℝ)*y :=
      (hd ν hν).trans_lt (by linarith [le_max_right D (d+1)])
    have he := endField_axis_size (s := 1) hζ G.bound G.agreement ht
    rw [hB,one_mul] at he
    have hg : ‖(kerrInfinityAxis hM m (ζ,ν) y).1‖ ≤
        2*Real.exp (-y/2 - ζ.im*Real.exp y - (2*M*ζ.im)*y) := by
      simpa only [kerrInfinityAxis,logStateAt,dite_eq_left hp,G] using he
    apply (div_le_iff₀ (kerrAxisWeight_pos hM _ _)).mpr
    have hExp : Real.exp (-y/2 - ζ.im*Real.exp y - (2*M*ζ.im)*y) ≤
        Real.exp (-y/2 + -(2*M*ζ.im)*y) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_nonneg hζ.le (Real.exp_pos y).le]
    calc
      _ ≤ 2*Real.exp (-y/2 - ζ.im*Real.exp y - (2*M*ζ.im)*y) := hg
      _ ≤ 2*Real.exp (-y/2 + -(2*M*ζ.im)*y) :=
        mul_le_mul_of_nonneg_left hExp (by norm_num)
      _ = ((2/M)*Real.exp (-y/2))*(M*Real.exp (-(2*M*ζ.im)*y)) := by
        rw [Real.exp_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLower y) (by positivity)

private theorem kerrEndpointLogCutoff_continuousOn {M m : ℝ}
    {k c : ℂ × ℂ → ℂ} (hk : Continuous k) (hc : Continuous c)
    (hkn : ∀ p ∈ kerrModeParameters M m, k p ≠ 0) :
    ContinuousOn (fun p => Real.log
      (cutoff (k p) (2*(M:ℂ)*p.1) (c p) (radialSeparation M m p.1 p.2)/‖k p‖))
      (kerrModeParameters M m) := by
  have hCutoff : Continuous (fun p : ℂ × ℂ =>
      cutoff (k p) (2*(M:ℂ)*p.1) (c p) (radialSeparation M m p.1 p.2)) := by
    unfold cutoff Endpoint.radius integralCost ratioBound residualBound radialSeparation
    fun_prop
  have hDiv := hCutoff.continuousOn.div hk.norm.continuousOn
    (fun p hp => norm_ne_zero_iff.mpr (hkn p hp))
  exact hDiv.log (fun p hp => div_ne_zero (cutoff_pos _ _ _ _).ne'
    (norm_ne_zero_iff.mpr (hkn p hp)))

private theorem kerrEndpoint_compact_tailBound_closed {M : ℝ} (hM : 0 < M) (m : ℝ)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hPar : K ⊆ kerrModeParameters M m)
    (s : ℝ) {B : ℂ × ℂ → ℝ} {F : (ℂ × ℂ) → ℝ → ℂ}
    (hB : ContinuousOn B (kerrModeParameters M m))
    (hF : ∀ x, ContinuousOn (fun p => F p x) (kerrModeParameters M m))
    (hPoint : ∀ p, 0 < p.1.im → ∀ x, 0 ≤ s*x → B p < s*x →
      ‖F p x‖ ≤ 2*Real.exp (-(s*x)/2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ K, ∀ x, D ≤ s*x → ‖F p x‖ ≤ 2*Real.exp (-(s*x)/2) := by
  obtain ⟨d,hd⟩ := (hK.image_of_continuousOn (hB.mono hPar)).bddAbove
  let D := max 0 (d+1)
  have hD : 0 ≤ D := le_max_left _ _
  have hDd : d+1 ≤ D := le_max_right _ _
  refine ⟨D,hD,?_⟩
  intro p hp x hx
  have hp' := hPar hp
  have ht : B p < s*x := (hd (mem_image_of_mem _ hp)).trans_lt (by linarith)
  let e := fun t : ℝ => (p.1+I*(t:ℂ),p.2)
  have he := kerrModeParameters_vertical_tendsto hM hp'
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), B (e t) < s*x :=
    ((hB p hp').tendsto.comp he).eventually (eventually_lt_nhds ht)
  have hlim : Tendsto (fun t => ‖F (e t) x‖) (𝓝[>] 0) (𝓝 ‖F p x‖) :=
    (((hF x) p hp').tendsto.comp he).norm
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,hb] with t ht₀ hbt
  have him : 0 < (e t).1.im := by
    change 0 < (p.1+I*(t:ℂ)).im
    rw [add_im,mul_im,I_re,ofReal_im,I_im,ofReal_re,zero_mul,one_mul,zero_add]
    exact add_pos_of_nonneg_of_pos hp'.1 ht₀
  exact hPoint (e t) him x (hD.trans hx) hbt

/-- A common horizon estimate on compact admissible parameter sets,
including noncritical real frequencies. -/
theorem kerrHorizonAxis_compact_tailBound_closed {M : ℝ} (hM : 0 < M) (m : ℝ)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hPar : K ⊆ kerrModeParameters M m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ K, ∀ x ≤ -D,
      ‖(kerrHorizonAxis hM m p x).1‖ ≤ 2*Real.exp (x/2) := by
  let k := fun p : ℂ × ℂ => kappa M m p.1
  let b := fun p : ℂ × ℂ => 2*(M:ℂ)*p.1
  let a := fun p : ℂ × ℂ => radialSeparation M m p.1 p.2
  have hk : Continuous k := by unfold k kappa; fun_prop
  have hLog := kerrEndpointLogCutoff_continuousOn (M := M) (m := m) hk (c := Prod.fst) continuous_fst
    (fun p hp => hp.2.2)
  have hCont (x : ℝ) : ContinuousOn (fun p => (kerrHorizonAxis hM m p x).1) (kerrModeParameters M m) :=
    (kerrModeAxis_joint hM m).1.fst.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp,mem_univ _⟩)
  have hPoint (p : ℂ × ℂ) (hi : 0 < p.1.im) (x : ℝ) (hx : 0 ≤ (-1:ℝ)*x)
      (ht : Real.log (cutoff (k p) (b p) p.1 (a p)/‖k p‖) < (-1:ℝ)*x) :
      ‖(kerrHorizonAxis hM m p x).1‖ ≤ 2*Real.exp (-((-1:ℝ)*x)/2) := by
    have hp : p ∈ kerrModeParameters M m := kerrModeParameters_of_pos_im hM hi
    have hki : 0 < (k p).im := by
      dsimp only [k]
      rw [kappa_im]
      positivity
    let H := kerrModeHorizon hM p hp
    have hb : 0 ≤ (b p).im := by
      dsimp only [b]
      rw [b_im]
      positivity
    have hSize := endField_axis_size (s := -1) hki H.bound
      (by simpa only [ofReal_neg,ofReal_one] using H.agreement) ht
    have hE : -((-1:ℝ)*x)/2 - (k p).im*Real.exp ((-1:ℝ)*x) - (b p).im*((-1:ℝ)*x)
        ≤ -((-1:ℝ)*x)/2 := by
      linarith [mul_nonneg hki.le (Real.exp_pos ((-1:ℝ)*x)).le,mul_nonneg hb hx]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by norm_num : 0 ≤ (2:ℝ)))
    simpa only [kerrHorizonAxis,logStateAt,dite_eq_left hp,H] using hSize
  obtain ⟨D,hD,h⟩ := kerrEndpoint_compact_tailBound_closed hM m hK hPar (-1) hLog hCont hPoint
  exact ⟨D,hD,fun p hp x hx => by simpa only [neg_one_mul,neg_neg] using h p hp x (by linarith)⟩

/-- The outgoing solution has a common far-end envelope up to ordinary
real frequencies on every compact admissible parameter set. -/
theorem kerrInfinityAxis_compact_tailBound_closed {M : ℝ} (hM : 0 < M) (m : ℝ)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hPar : K ⊆ kerrModeParameters M m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ K, ∀ x ≥ D,
      ‖(kerrInfinityAxis hM m p x).1‖ ≤ 2*Real.exp (-x/2) := by
  let k := fun p : ℂ × ℂ => kappa M m p.1
  let b := fun p : ℂ × ℂ => 2*(M:ℂ)*p.1
  let a := fun p : ℂ × ℂ => radialSeparation M m p.1 p.2
  have hk : Continuous k := by unfold k kappa; fun_prop
  have hLog := kerrEndpointLogCutoff_continuousOn (M := M) (m := m) (k := Prod.fst) continuous_fst hk
    (fun p hp => hp.2.1)
  have hCont (x : ℝ) : ContinuousOn (fun p => (kerrInfinityAxis hM m p x).1) (kerrModeParameters M m) :=
    (kerrModeAxis_joint hM m).2.fst.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp,mem_univ _⟩)
  have hPoint (p : ℂ × ℂ) (hi : 0 < p.1.im) (x : ℝ) (hx : 0 ≤ (1:ℝ)*x)
      (ht : Real.log (cutoff p.1 (b p) (k p) (a p)/‖p.1‖) < (1:ℝ)*x) :
      ‖(kerrInfinityAxis hM m p x).1‖ ≤ 2*Real.exp (-((1:ℝ)*x)/2) := by
    have hp : p ∈ kerrModeParameters M m := kerrModeParameters_of_pos_im hM hi
    let G := kerrModeInfinity hM p hp
    have hb : 0 ≤ (b p).im := by
      dsimp only [b]
      rw [b_im]
      positivity
    have hSize := endField_axis_size (s := 1) hi G.bound G.agreement ht
    have hE : -((1:ℝ)*x)/2 - p.1.im*Real.exp ((1:ℝ)*x) - (b p).im*((1:ℝ)*x) ≤ -((1:ℝ)*x)/2 := by
      linarith [mul_nonneg hi.le (Real.exp_pos ((1:ℝ)*x)).le,mul_nonneg hb hx]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by norm_num : 0 ≤ (2:ℝ)))
    simpa only [kerrInfinityAxis,logStateAt,dite_eq_left hp,G] using hSize
  obtain ⟨D,hD,h⟩ := kerrEndpoint_compact_tailBound_closed hM m hK hPar 1 hLog hCont hPoint
  exact ⟨D,hD,fun p hp x hx => by simpa only [one_mul] using h p hp x (by simpa only [one_mul])⟩

/-- The ingoing endpoint admits a common exponential bound on compact sets
of positive imaginary frequencies and separation parameters. -/
theorem kerrHorizonAxis_compact_tailBound {M : ℝ} (hM : 0 < M) (m : ℝ)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hIm : ∀ p ∈ K, 0 < p.1.im) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ K, ∀ x ≤ -D,
      ‖(kerrHorizonAxis hM m p x).1‖ ≤ 2 * Real.exp (x/2) :=
  kerrHorizonAxis_compact_tailBound_closed hM m hK (fun p hp => kerrModeParameters_of_pos_im hM (hIm p hp))


private theorem extend_axis_envelope {P : Set (ℂ × ℂ)} (hP : IsCompact P)
    {F : (ℂ × ℂ) → ℝ → ℂ}
    (hF : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => F q.1 q.2) (P ×ˢ univ))
    {D : ℝ} (hTail : ∀ p ∈ P, ∀ x ≥ D, ‖F p x‖ ≤ 2*Real.exp (-x/2)) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ P, ∀ x ≥ a, ‖F p x‖ ≤ C*Real.exp (-x/2) := by
  have hc : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => ‖F q.1 q.2‖ * Real.exp (q.2/2))
      (P ×ˢ Icc a D) :=
    (hF.mono (prod_mono_right (subset_univ _))).norm.mul
      (Real.continuous_exp.comp (continuous_snd.div_const _)).continuousOn
  obtain ⟨B,hB⟩ := (hP.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 2 B,le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro p hp x hx
  rcases le_or_gt D x with hd|hd
  · exact (hTail p hp x hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have he := hB (p,x) ⟨hp,hx,hd.le⟩
    change ‖‖F p x‖*Real.exp (x/2)‖ ≤ B at he
    rw [Real.norm_of_nonneg (by positivity)] at he
    rw [show -x/2 = -(x/2) by ring,Real.exp_neg,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (he.trans (le_max_right _ _))

/-- On a compact regular parameter set the Green kernel admits an exterior
envelope for all observation points outside a fixed lower bound and all
source points below the outer support radius. -/
theorem kerrModeGreen_compact_exterior_bound {M : ℝ} (hM : 0 < M) (m a Y : ℝ)
    {P : Set (ℂ × ℂ)} (hP : IsCompact P) (hReg : P ⊆ kerrModeRegular hM m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ P, ∀ y ≥ a, ∀ x ≤ Y,
      ‖kerrModeGreen hM m y x p‖ ≤ C*Real.exp ((x-y)/2) := by
  let H := fun (p : ℂ × ℂ) x => (kerrHorizonAxis hM m p x).1
  let G := fun (p : ℂ × ℂ) x => (kerrInfinityAxis hM m p x).1
  let W := kerrModeWronskian hM m
  have hPar : P ⊆ kerrModeParameters M m := fun _ hp => (hReg hp).1
  obtain ⟨DL,_,hL⟩ := kerrHorizonAxis_compact_tailBound_closed hM m hP hPar
  obtain ⟨DR,_,hR⟩ := kerrInfinityAxis_compact_tailBound_closed hM m hP hPar
  have hG : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => G q.1 q.2) (P ×ˢ univ) :=
    (kerrModeAxis_joint hM m).2.fst.mono (prod_mono_left hPar)
  have hH : ContinuousOn (fun q : (ℂ × ℂ) × ℝ => H q.1 (-q.2)) (P ×ˢ univ) :=
    (kerrModeAxis_joint hM m).1.fst.comp
      (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun _ hq => ⟨hPar hq.1,mem_univ _⟩)
  have hL' (p : ℂ × ℂ) (hp : p ∈ P) (x : ℝ) (hx : x ≥ DL) :
      ‖H p (-x)‖ ≤ 2*Real.exp (-x/2) := hL p hp (-x) (by linarith)
  obtain ⟨CL,hCL,hLB⟩ := extend_axis_envelope hP (F := fun p x => H p (-x)) hH hL' (-Y)
  obtain ⟨CR,hCR,hRB⟩ := extend_axis_envelope hP hG hR a
  have hWB : ContinuousOn (fun p => (W p)⁻¹) P :=
    ((kerrModeWronskian_joint hM m).mono hPar).inv₀ (fun p hp => (hReg hp).2)
  obtain ⟨CW,hCW⟩ := hP.exists_bound_of_continuousOn hWB
  let D := max 0 CW
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨CL*CR*D,by positivity,?_⟩
  intro p hp y hy x hx
  let l := min y x
  let r := max y x
  have hl : ‖H p l‖ ≤ CL*Real.exp (l/2) := by
    have he := hLB p hp (-l) (neg_le_neg ((min_le_right y x).trans hx))
    simpa only [neg_neg] using he
  have hr : ‖G p r‖ ≤ CR*Real.exp (-r/2) := hRB p hp r (hy.trans (le_max_left _ _))
  have hw : ‖(W p)⁻¹‖ ≤ D := (hCW p hp).trans (le_max_right _ _)
  change ‖H p l*G p r/W p‖ ≤ _
  rw [div_eq_mul_inv,norm_mul,norm_mul]
  calc
    _ ≤ (CL*Real.exp (l/2))*(CR*Real.exp (-r/2))*D :=
      mul_le_mul (mul_le_mul hl hr (norm_nonneg _) (by positivity)) hw (norm_nonneg _) (by positivity)
    _ = CL*CR*D*Real.exp ((l-r)/2) := by
      rw [show (l-r)/2 = l/2+(-r/2) by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      dsimp [l,r]
      linarith [min_le_right y x,le_max_left y x]

end
end ExtremalKerr.Radial.Entire
