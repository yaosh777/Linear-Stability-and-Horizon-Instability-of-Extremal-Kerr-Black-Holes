import ExtremalKerr.KerrCriticalKernel
import ExtremalKerr.KerrModeSource

/-! Polynomial threshold bounds for the scalar radial inverse used in the
angular projection, with integrable sources on the full exterior. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set MeasureTheory

private def logEnd_cast_separation {s : ℝ} {q : ℂ → ℂ} {k b c lam lam' : ℂ}
    (G : LogEnd s q k b c lam) (h : lam = lam') : LogEnd s q k b c lam' := h ▸ G

private theorem logEnd_cast_separation_state {s : ℝ} {q : ℂ → ℂ}
    {k b c lam lam' : ℂ} (G : LogEnd s q k b c lam) (h : lam = lam') :
    (logEnd_cast_separation G h).state = G.state := by
  subst lam'
  rfl

/-- The Green bound applies to the canonical parameter-dependent inverse
when the separation constant has the angular eigenfunction identity. -/
theorem kerrModeGreen_realShell_polynomial {M K B : ℝ}
    (hM : 0 < M) (hK : 1 ≤ K) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ {m E S : ℝ} {ζ ν : ℂ},
      0 ≤ E → 0 ≤ S → S ≤ 1 → 0 < ζ.im → |m| ≤ K → ‖ζ‖ ≤ K →
      radialSeparation M m ζ ν = angularValue M m E S ζ →
      ‖angularValue M m E S ζ‖ ≤ K →
      ∀ {y : ℝ}, |y| ≤ B → ∀ x : ℝ,
        ‖kerrModeGreen hM m y x (ζ,ν)‖ ≤
          D / ((‖ζ‖ * ‖kappa M m ζ‖)^N * Real.sqrt (‖ζ‖ * ‖kappa M m ζ‖)) := by
  obtain ⟨D,hD,N,hGreen⟩ := kerrGreen_realShell_polynomial hM hK hB
  refine ⟨D,hD,N,?_⟩
  intro m E S ζ ν hE hS₀ hS hζ hm hζK hΛ hΛK y hy x
  let p : ℂ × ℂ := (ζ,ν)
  have hp : p ∈ kerrModeParameters M m := kerrModeParameters_of_pos_im hM hζ
  have hQ : kerrSeparatedQ M m ζ (radialSeparation M m ζ ν) = logQ M m E S ζ := by
    rw [hΛ,kerrSeparatedQ_eigenvalue]
  let H : HorizonEnd M m E S ζ :=
    logEnd_cast_separation ((kerrModeHorizon hM p hp).withPotential hQ) hΛ
  let G : InfinityEnd M m E S ζ :=
    logEnd_cast_separation ((kerrModeInfinity hM p hp).withPotential hQ) hΛ
  have hH : H.state = (kerrModeHorizon hM p hp).state :=
    logEnd_cast_separation_state ((kerrModeHorizon hM p hp).withPotential hQ) hΛ
  have hG : G.state = (kerrModeInfinity hM p hp).state :=
    logEnd_cast_separation_state ((kerrModeInfinity hM p hp).withPotential hQ) hΛ
  have h := hGreen hE hS₀ hS hζ hm hζK hΛK H G hy x
  rw [hH,hG] at h
  change ‖kerrModeGreen hM m y x p‖ ≤ _
  simpa only [kerrModeGreen,greenKernel,kerrModeWronskian,parameterWronskian,logStateAt,
    dite_eq_left hp,ofReal_zero] using h

/-- The separated complex response inherits the polynomial bound with the
source measured in the radial L¹ norm. -/
theorem kerrModeResponse_realShell_polynomial {M K B : ℝ}
    (hM : 0 < M) (hK : 1 ≤ K) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ {m E S : ℝ} {ζ ν : ℂ},
      0 ≤ E → 0 ≤ S → S ≤ 1 → 0 < ζ.im → |m| ≤ K → ‖ζ‖ ≤ K →
      radialSeparation M m ζ ν = angularValue M m E S ζ →
      ‖angularValue M m E S ζ‖ ≤ K →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
        [IsScalarTower ℝ ℂ V] [CompleteSpace V] {J : ℝ → V}, Integrable J →
      ∀ {y : ℝ}, |y| ≤ B →
        ‖kerrModeResponse hM m (ζ,ν) J y‖ ≤
          (D / ((‖ζ‖ * ‖kappa M m ζ‖)^N * Real.sqrt (‖ζ‖ * ‖kappa M m ζ‖))) *
            ∫ x, ‖J x‖ := by
  obtain ⟨D,hD,N,hKernel⟩ := kerrModeGreen_realShell_polynomial hM hK hB
  refine ⟨D,hD,N,?_⟩
  intro m E S ζ ν hE hS₀ hS hζ hm hζK hΛ hΛK V _ _ _ _ _ J hJ y hy
  let A := D / ((‖ζ‖ * ‖kappa M m ζ‖)^N * Real.sqrt (‖ζ‖ * ‖kappa M m ζ‖))
  unfold kerrModeResponse
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hJ.norm.const_mul A) (Filter.Eventually.of_forall fun x => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hKernel hE hS₀ hS hζ hm hζK hΛ hΛK hy x) (norm_nonneg _))

end
end ExtremalKerr.Radial.Entire
