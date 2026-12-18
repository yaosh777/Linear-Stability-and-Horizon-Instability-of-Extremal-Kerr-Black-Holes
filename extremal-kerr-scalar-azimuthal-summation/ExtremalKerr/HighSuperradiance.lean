import ExtremalKerr.KerrBarrierWronskian
import ExtremalKerr.FarModeEnergy
import ExtremalKerr.FarAxisModes
import ExtremalKerr.Pairing

/-! Exponential lower bound for the Wronskian of actual superradiant endpoint solutions. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Filter

theorem axisQ_exp_profile {M m E S ω μ : ℝ}
    (hμ : μ^2 = E+M^2*ω^2*S-2*M*m*ω+1/4) (y : ℝ) :
    axisQ M m E S (ω:ℂ) y =
      ((expProfile ω (2*M*ω) (realKappa M m ω) y^2-μ^2 : ℝ):ℂ) := by
  unfold axisQ logQ Radial.potential angularValue expProfile
  rw [kappa_real,← ofReal_exp,Real.exp_neg,hμ]
  push_cast
  ring

theorem exp_profile_reflect (A B C y : ℝ) :
    expProfile (-C) (-B) (-A) (-y) = -expProfile A B C y := by
  simp only [expProfile,neg_neg]
  ring

theorem barrier_profile {M m ω : ℝ} (hM : 0 < M) (y : ℝ) :
    barrier M m ω y = expProfile ω (2*M*ω) (realKappa M m ω) (y+Real.log M) := by
  unfold barrier X expProfile realKappa offset
  rw [Real.exp_neg,Real.exp_add,Real.exp_log hM]
  field_simp [hM.ne',Real.exp_ne_zero y]

theorem sols_shifted {q w v : ℝ → ℂ} (hf : Solves q w v) (c : ℝ) :
    Solves (fun y => q (y+c)) (fun y => w (y+c)) (fun y => v (y+c)) := by
  constructor <;> intro y
  · convert (hf.first (y+c)).scomp y ((hasDerivAt_id y).add_const c) using 1
    · rfl
    · simp
  · convert (hf.second (y+c)).scomp y ((hasDerivAt_id y).add_const c) using 1
    · rfl
    · simp


theorem high_barrier_from_far_modes {M m ω μ : ℝ} (hBand : Band M m ω)
    (hl : m^2/4 ≤ μ^2) (hμ : max 12 (48*(840*Real.exp 4)) ≤ μ)
    {q u v U V : ℝ → ℂ} (ha : Solves q u v) (hA : Solves q U V)
    (hJ₁ : |current 1 (u (Real.log M)) (v (Real.log M))| = 1)
    (hJ₂ : |current 1 (U (Real.log M)) (V (Real.log M))| = 1)
    (hQ : ∀ t, q t = ((expProfile ω (2*M*ω) (realKappa M m ω) t^2-μ^2:ℝ):ℂ))
    (hHfar : ∀ᶠ t in atTop, ‖u (-t)‖^2 ≤ 4/((-realKappa M m ω)*Real.exp t) ∧
      ‖-v (-t)‖^2 ≤ 4*((-realKappa M m ω)*Real.exp t))
    (hGfar : ∀ᶠ t in atTop, ‖U t‖^2 ≤ 4/(ω*Real.exp t) ∧ ‖V t‖^2 ≤ 4*(ω*Real.exp t))
    (y : ℝ) :
    (12*(840*Real.exp 4))⁻¹*Real.exp (μ/12) ≤ ‖wr (u y) (v y) (U y) (V y)‖ := by
  let κ := realKappa M m ω
  let b := 2*M*ω
  let L := Real.log M
  have hk : κ < 0 := hBand.offset_neg
  have hb : 0 < b := mul_pos (mul_pos (by norm_num) hBand.mass) hBand.freq
  have hμ' := le_trans (le_max_left 12 (48*(840*Real.exp 4))) hμ
  have hμpos : 0 < μ := by linarith
  have hm : m ≤ 2*μ := by
    have hm₀ : 0 < m := hb.trans hBand.strict
    have hsq : m^2 ≤ (2*μ)^2 := by linarith
    simpa [abs_of_pos hm₀,abs_of_pos (show 0 < 2*μ by positivity)] using sq_le_sq.mp hsq
  have hbp : |b| ≤ 2*μ := by rw [abs_of_pos hb]; exact hBand.strict.le.trans hm
  have hgap : -4*ω*κ ≤ 2*μ^2 := hBand.gap.2.trans (by linarith)
  have hQr t : q (-t) = ((expProfile (-κ) (-b) (-ω) t^2-μ^2:ℝ):ℂ) := by
    have ht : expProfile (-κ) (-b) (-ω) t = -expProfile ω b κ (-t) := by
      simpa only [neg_neg] using exp_profile_reflect ω b κ (-t)
    rw [hQ,ht,neg_sq]
  have hbar t : q (t+L) = ((barrier M m ω t^2-μ^2:ℝ):ℂ) := by
    rw [hQ,barrier_profile hBand.mass]
  have hTL t (ht : barrier M m ω t = -(5*μ)) :
      oscillatoryEnergy (fun y => q (y+L)) (fun y => u (y+L)) (fun y => v (y+L)) t ≤
        (840*Real.exp 4)*μ := by
    have hp : expProfile (-κ) (-b) (-ω) (-(t+L)) = 5*μ := by
      rw [exp_profile_reflect,← barrier_profile hBand.mass,ht,neg_neg]
    have hx := exp_profile_turning_energy (neg_pos.mpr hk) (neg_lt_zero.mpr hBand.freq) hμ'
      (by rwa [abs_neg]) (by nlinarith only [hgap]) (sols_reflected ha) hQr hHfar hp
    simpa only [oscillatoryEnergy,neg_neg,norm_neg] using hx
  have hTR t (ht : barrier M m ω t = 5*μ) :
      oscillatoryEnergy (fun y => q (y+L)) (fun y => U (y+L)) (fun y => V (y+L)) t ≤
        (840*Real.exp 4)*μ := by
    have hp : expProfile ω b κ (t+L) = 5*μ := (barrier_profile hBand.mass t).symm.trans ht
    exact exp_profile_turning_energy hBand.freq hk hμ' hbp hgap hA hQ hGfar hp
  have hw := superradiant_wronskian_of_tail_energy hBand hμ' hl (by positivity)
    ((le_max_right 12 (48*(840*Real.exp 4))).trans hμ) hbar
    (sols_shifted ha L) (sols_shifted hA L) (by simpa only [zero_add] using hJ₁)
    (by simpa only [zero_add] using hJ₂) hTL hTR (y-L)
  simpa only [sub_add_cancel] using hw

theorem high_superradiant_wronskian {M m E S ω μ : ℝ} (hM : 0 < M)
    (hSuper : ω*realKappa M m ω < 0)
    (hμ2 : μ^2 = E+M^2*ω^2*S-2*M*m*ω+1/4) (hl : m^2/4 ≤ μ^2)
    (hμ : max 12 (48*(840*Real.exp 4)) ≤ μ)
    (H : HorizonEnd M m E S (ω:ℂ)) (G : InfinityEnd M m E S (ω:ℂ)) (y : ℝ) :
    (12*(840*Real.exp 4))⁻¹*Real.exp (μ/12) ≤
      ‖wr (unitFluxScale (realKappa M m ω)*(onAxis H.state y).1)
        (unitFluxScale (realKappa M m ω)*(onAxis H.state y).2)
        (unitFluxScale ω*(onAxis G.state y).1) (unitFluxScale ω*(onAxis G.state y).2)‖ := by
  let κ := realKappa M m ω
  let b := 2*M*ω
  let L := Real.log M
  let q := axisQ M m E S (ω:ℂ)
  let u := fun t => unitFluxScale κ*(onAxis H.state t).1
  let v := fun t => unitFluxScale κ*(onAxis H.state t).2
  let U := fun t => unitFluxScale ω*(onAxis G.state t).1
  let V := fun t => unitFluxScale ω*(onAxis G.state t).2
  have ⟨hω,hκ⟩ : ω ≠ 0 ∧ κ ≠ 0 := by
    constructor <;> intro he
    · simp [he] at hSuper
    · change ω*κ < 0 at hSuper
      simp [he] at hSuper
  have ha : Solves q u v := scaled_solves (axis_solves H) _
  have hA : Solves q U V := scaled_solves (axis_solves G) _
  have ⟨hJl,hJr⟩ := real_current_values hω hκ H G L
  have hJ₁ : |current 1 (u L) (v L)| = 1 := unit_current hκ (by rw [hJl,abs_neg])
  have hJ₂ : |current 1 (U L) (V L)| = 1 := unit_current hω (by rw [hJr])
  have hQ t : q t = ((expProfile ω b κ t^2-μ^2:ℝ):ℂ) := axisQ_exp_profile hμ2 t
  have hbcast : (2*(M:ℂ)*(ω:ℂ)) = (b:ℂ) := by dsimp [b]; push_cast; ring
  have hGfar : ∀ᶠ t in atTop, ‖U t‖^2 ≤ 4/(|ω| * Real.exp t) ∧ ‖V t‖^2 ≤ 4*(|ω| * Real.exp t) := by
    have hh := unit_far_axis_envelope_of_real (by norm_num) hω rfl hbcast G
    simpa only [one_mul,U,V] using hh
  have hHfar : ∀ᶠ t in atTop, ‖u (-t)‖^2 ≤ 4/(|κ| * Real.exp t) ∧ ‖-v (-t)‖^2 ≤ 4*(|κ| * Real.exp t) := by
    have hh := unit_far_axis_envelope_of_real (by norm_num) hκ (kappa_real M m ω) hbcast H
    simpa only [neg_one_mul,norm_neg,u,v] using hh
  rcases mul_neg_iff.mp hSuper with ⟨hωp,hκn⟩|⟨hωn,hκp⟩
  · have hBand : Band M m ω := ⟨hM,hωp,by
      apply (mul_lt_mul_iff_right₀ hM).mp
      unfold realKappa at hκn
      nlinarith only [hκn]⟩
    exact high_barrier_from_far_modes hBand hl hμ ha hA hJ₁ hJ₂ hQ
      (by simpa only [show (realKappa M m ω) = κ from rfl,abs_of_neg (show κ < 0 from hκn)] using hHfar)
      (by simpa only [abs_of_pos hωp] using hGfar) y
  · have hT : realKappa M (-m) (-ω) = -κ := by dsimp [κ,realKappa]; ring
    have hBand : Band M (-m) (-ω) := ⟨hM,neg_pos.mpr hωn,by
      apply (mul_lt_mul_iff_right₀ hM).mp
      unfold realKappa at hκp
      nlinarith only [hκp]⟩
    have hQ' (t : ℝ) : q t = ((expProfile (-ω) (2*M*(-ω)) (realKappa M (-m) (-ω)) t^2-μ^2:ℝ):ℂ) := by
      have hF : expProfile (-ω) (2*M*(-ω)) (realKappa M (-m) (-ω)) t = -expProfile ω b κ t := by
        rw [hT]
        dsimp [b,expProfile]
        ring
      rw [hQ,hF,neg_sq]
    exact high_barrier_from_far_modes hBand (by rwa [neg_sq]) hμ ha hA hJ₁ hJ₂ hQ'
      (by simpa only [hT,neg_neg,abs_of_pos (show 0 < κ from hκp)] using hHfar)
      (by simpa only [abs_of_neg hωn] using hGfar) y


/-- The physical angular eigenvalue supplies the lower bound on the barrier height. -/
theorem high_superradiant_eigenmode {M m ω : ℝ} {Λ : ℂ} {f df : ℝ → ℂ}
    (hBand : Band M m ω) (hS : Eigenfunction M m (ω:ℂ) Λ f df)
    (hlarge : max 12 (48*(840*Real.exp 4)) ≤ Real.sqrt (Λ.re+1/4)) :
    ∃ (H : HorizonEnd M m (energy m f df) (sineMoment f) (ω:ℂ))
      (G : InfinityEnd M m (energy m f df) (sineMoment f) (ω:ℂ)),
      ∀ y : ℝ, (12*(840*Real.exp 4))⁻¹*Real.exp (Real.sqrt (Λ.re+1/4)/12) ≤
        ‖wr (unitFluxScale (realKappa M m ω)*(onAxis H.state y).1)
          (unitFluxScale (realKappa M m ω)*(onAxis H.state y).2)
          (unitFluxScale ω*(onAxis G.state y).1) (unitFluxScale ω*(onAxis G.state y).2)‖ := by
  let E := energy m f df
  let S := sineMoment f
  let μ := Real.sqrt (Λ.re+1/4)
  have hk : realKappa M m ω < 0 := hBand.offset_neg
  have hΛ := superradiant_lower hS hBand.mass hBand.freq hBand.strict.le
  have hμ : μ^2 = Λ.re+1/4 := Real.sq_sqrt (by linarith [sq_nonneg m])
  have hre : Λ.re = E+M^2*ω^2*S-2*M*m*ω := by
    have hval : Λ = ((E+M^2*ω^2*S-2*M*m*ω:ℝ):ℂ) := by
      rw [hS.eigenvalue,angularValue]
      push_cast
      rfl
    rw [hval,Complex.ofReal_re]
  obtain ⟨H,G⟩ := real_ends (E := E) (S := S) hBand.freq.ne' hk.ne
  exact ⟨H,G,high_superradiant_wronskian hBand.mass (mul_neg_of_pos_of_neg hBand.freq hk) (by rw [hμ,hre])
    (by linarith) hlarge H G⟩

end
end ExtremalKerr.Radial.Entire
