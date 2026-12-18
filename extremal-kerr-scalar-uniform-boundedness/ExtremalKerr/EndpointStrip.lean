import ExtremalKerr.LogEndpoint

/-! The sector of the endpoint construction becomes an open convex set in logarithmic radius. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set

def strip (s : ℝ) (k : ℂ) (R : ℝ) : Set ℂ :=
  {Y : ℂ | Real.log (R/‖k‖) < s*Y.re} ∩
    ({Y : ℂ | -k.arg < s*Y.im} ∩ {Y : ℂ | s*Y.im < Real.pi-k.arg})

theorem strip_open (s : ℝ) (k : ℂ) (R : ℝ) : IsOpen (strip s k R) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_re)).inter
    ((isOpen_lt continuous_const (continuous_const.mul continuous_im)).inter
      (isOpen_lt (continuous_const.mul continuous_im) continuous_const))

theorem strip_convex (s : ℝ) (k : ℂ) (R : ℝ) : Convex ℝ (strip s k R) :=
  (convex_halfSpace_gt (s • reCLM.toLinearMap).isLinear _).inter
    ((convex_halfSpace_gt (s • imCLM.toLinearMap).isLinear _).inter
      (convex_halfSpace_lt (s • imCLM.toLinearMap).isLinear _))

theorem exp_parts (w : ℂ) : exp w = (Real.exp w.re:ℂ)*Radial.phase w.im := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.exp_add,Complex.ofReal_exp,Radial.phase]

theorem exp_rotates (k w : ℂ) :
    k * exp w = ((‖k‖*Real.exp w.re:ℝ):ℂ)*Radial.phase (k.arg+w.im) := by
  rw [exp_parts,ofReal_mul,Radial.phase_add]
  calc
    _ = ((‖k‖:ℂ)*Radial.phase k.arg)*((Real.exp w.re:ℂ)*Radial.phase w.im) := by rw [polar]
    _ = _ := by ring

theorem strip_maps {s R : ℝ} {k Y : ℂ} (hk : k ≠ 0) (hR : 0 < R)
    (hY : Y ∈ strip s k R) :
    Endpoint.toRay k (endpointPosition s Y) ∈ Endpoint.openRegion R := by
  rcases hY with ⟨hρ,hL,hH⟩
  have hr : Real.log (R/‖k‖) < s*Y.re := hρ
  have hL' : -k.arg < s*Y.im := hL
  have hH' : s*Y.im < Real.pi-k.arg := hH
  have hp := norm_pos_iff.mpr hk
  have h₁ : R < ‖k‖ * Real.exp (s*Y.re) := by
    have hh := Real.exp_lt_exp.mpr hr
    rw [Real.exp_log (div_pos hR hp),div_lt_iff₀ hp] at hh
    simpa only [mul_comm] using hh
  have hphase := Radial.phase_pos (α := k.arg+s*Y.im) (by linarith) (by linarith)
  constructor
  · rw [Endpoint.toRay_re,endpointPosition,exp_rotates,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    simpa only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero] using
      (mul_pos (mul_pos hp (Real.exp_pos (s*Y.re))) hphase)
  · rw [Endpoint.toRay_norm,endpointPosition,Complex.norm_exp]
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using h₁

theorem strip_point {s : ℝ} (hs : s^2 = 1) (k : ℂ) (R : ℝ) :
    ∃ Y, Y ∈ strip s k R := by
  let x := Real.log (R/‖k‖)+1
  let y := Real.pi/2 - k.arg
  let Y : ℂ := (s*x:ℝ) + (s*y:ℝ)*I
  have h₁ : Y.re = s*x := by simp [Y]
  have h₂ : Y.im = s*y := by simp [Y]
  have hx : s*(s*x) = x := by rw [← mul_assoc,← sq,hs,one_mul]
  have hy : s*(s*y) = y := by rw [← mul_assoc,← sq,hs,one_mul]
  refine ⟨Y,?_⟩
  change (Real.log (R/‖k‖) < s*Y.re) ∧ (-k.arg < s*Y.im) ∧ (s*Y.im < Real.pi-k.arg)
  rw [h₁,h₂,hx,hy]
  unfold x y
  constructor
  · linarith
  exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem extend_on_strip {s R : ℝ} {k : ℂ} {q : ℂ → ℂ} (hs : s^2 = 1)
    (hQ : Differentiable ℂ q) {G : ℂ → State}
    (hG : ∀ Y ∈ strip s k R, HasDerivAt G (rhs q Y (G Y)) Y) :
    ∃ F : ℂ → State, (∀ Y, HasDerivAt F (rhs q Y (F Y)) Y) ∧ EqOn F G (strip s k R) := by
  obtain ⟨o,ho⟩ := strip_point hs k R
  obtain ⟨F,hF₀,hF⟩ := exists_solution hQ o (G o)
  exact ⟨F,hF,eq_on (strip_open s k R) (strip_convex s k R).isPreconnected ho
    hQ.continuous (fun Y _ => hF Y) hG hF₀⟩

end
end ExtremalKerr.Radial.Entire
