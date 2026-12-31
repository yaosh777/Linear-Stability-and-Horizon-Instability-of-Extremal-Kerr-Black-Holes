import ExtremalKerr.Wave

/-! Support of the switched source on a regular angular chart. -/

namespace ExtremalKerr.Chart
noncomputable section
open Filter Topology Set Real

variable {M t r a θ : ℝ} {f : Function4} {χ : ℝ → ℂ}

theorem source_cut_constant {c : ℂ} (h : χ =ᶠ[𝓝 t] fun _ => c) :
    source M χ f t r θ a = 0 := by
  have h1 : deriv χ t = 0 := ((hasDerivAt_const t c).congr_of_eventuallyEq h).deriv
  have h2 : deriv (deriv χ) t = 0 := by
    rw [h.deriv.deriv_eq]
    simp
  simp [source,h1,h2]

theorem source_field_zero
    (ht : (fun s => f s r θ a) =ᶠ[𝓝 t] fun _ => 0)
    (hr : (fun s => f t s θ a) =ᶠ[𝓝 r] fun _ => 0) :
    source M χ f t r θ a = 0 := by
  have h0 : f t r θ a = 0 := ht.eq_of_nhds
  have h1 : T f t r θ a = 0 := ((hasDerivAt_const t 0).congr_of_eventuallyEq ht).deriv
  have h2 : R f t r θ a = 0 := ((hasDerivAt_const r 0).congr_of_eventuallyEq hr).deriv
  simp [source,h0,h1,h2]

/-- The finite propagation bound is only needed on an open time interval
containing the switch. No assumption of vanishing near the horizon is made. -/
theorem switched_support {b c L : ℝ}
    (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ (deriv χ))
    (hf : timeDiff f) (hT : timeDiff (T f)) (hR : timeDiff (R f))
    (heq : wave M f t r θ a = 0)
    (hpast : ∀ s, s < b → χ s = 0) (hfuture : ∀ s, c < s → χ s = 1)
    (hprop : ∀ s ∈ Ioo (b-1) (c+1), ∀ u, L < u → f s u θ a = 0)
    (hn : wave M (cut χ f) t r θ a ≠ 0) :
    t ∈ Icc b c ∧ r ≤ L := by
  rw [wave_cut M hχ hχ' hf hT hR, heq, mul_zero, zero_add] at hn
  have hb : b ≤ t := by
    by_contra! ht
    apply hn
    apply source_cut_constant (c := 0)
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact hpast s hs
  have hc : t ≤ c := by
    by_contra! ht
    apply hn
    apply source_cut_constant (c := 1)
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hfuture s hs
  refine ⟨⟨hb,hc⟩,?_⟩
  by_contra! hr
  have hw : t ∈ Ioo (b-1) (c+1) := ⟨by linarith,by linarith⟩
  apply hn
  apply source_field_zero
  · filter_upwards [isOpen_Ioo.mem_nhds hw] with s hs
    exact hprop s hs _ hr
  · filter_upwards [Ioi_mem_nhds hr] with u hu
    exact hprop t hw u hu

def normal (M : ℝ) (f : Function4) : Function4 := fun t r θ a =>
  ((timeCoeff M r θ : ℂ) * T f t r θ a - 2*M*r*R f t r θ a) /
    (√(rho2 M r θ * timeCoeff M r θ) : ℂ)

theorem timeCoeff_pos (hM : 0 < M) (hr : M ≤ r) (θ : ℝ) :
    0 < timeCoeff M r θ := by
  have hp := hM.trans_le hr
  exact add_pos (rho2_pos hp M θ) (by positivity)

theorem normal_to_time (hM : 0 < M) (hr : M ≤ r) {g : ℂ}
    (hg : normal M f 0 r θ a = g) :
    T f 0 r θ a = ((√(rho2 M r θ * timeCoeff M r θ) : ℂ) * g +
      2*M*r*R f 0 r θ a) / (timeCoeff M r θ : ℂ) := by
  have hc := timeCoeff_pos hM hr θ
  have hn := Complex.ofReal_ne_zero.mpr hc.ne'
  have hp := mul_pos (rho2_pos (hM.trans_le hr) M θ) hc
  have hq := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  rw [normal, div_eq_iff hq] at hg
  rw [eq_div_iff hn,mul_comm, mul_comm _ g, ← hg]
  ring

end
end ExtremalKerr.Chart

