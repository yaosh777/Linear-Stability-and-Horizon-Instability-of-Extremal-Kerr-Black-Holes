import ExtremalKerr.ComplexEvolution

/-!
# Classical uniqueness and propagation from the geometric Cauchy data

We prescribe the field and its unit normal derivative on the ingoing
slice. The data may have arbitrary traces at the future horizon.
-/

namespace ExtremalKerr
noncomputable section
open Real Set Topology Filter

abbrev Datum := ℝ → ℝ → RingField

def Localized (M R₀ : ℝ) (f g : Datum) : Prop :=
  ∀ r, M < r → R₀ < r → ∀ θ ∈ Ioo 0 π, f r θ = 0 ∧ g r θ = 0

namespace Chart

structure CauchySolution (M : ℝ) (f g : Datum) (F : Field) : Prop where
  equation : Homogeneous M F
  regular : ∃ U V, Classical M F U V
  data : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, lift F 0 r θ a = f r θ (a : Azimuth) ∧
    normal M (lift F) 0 r θ a = g r θ (a : Azimuth)

variable {M R₀ t r θ : ℝ} {F G : Field} {f g : Datum}

theorem CauchySolution.time_data (h : CauchySolution M f g F) (hM : 0 < M)
    (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    T (lift F) 0 r θ a = ((√(rho2 M r θ * timeCoeff M r θ) : ℂ) * g r θ (a : Azimuth) +
      2*M*r*deriv (fun y => f y θ (a : Azimuth)) r) / (timeCoeff M r θ : ℂ) := by
  have he : (fun y => lift F 0 y θ a) =ᶠ[𝓝 r] (fun y => f y θ (a : Azimuth)) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using (h.data y hy θ hθ a).1
  rw [normal_to_time hM hr.le (h.data r hr θ hθ a).2,R,he.deriv_eq]

theorem CauchySolution.unique (h : CauchySolution M f g F) (k : CauchySolution M f g G)
    (hM : 0 < M) (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Icc 0 π) :
    F t r θ = G t r θ := by
  obtain ⟨U,V,hu⟩ := h.regular
  obtain ⟨X,Y,hx⟩ := k.regular
  have h₀ (y) (hy : M < y) (z) (hz : z ∈ Ioo 0 π) (a : ℝ) :
      U.u (0,y,z,a) = X.u (0,y,z,a) ∧ V.u (0,y,z,a) = Y.u (0,y,z,a) := by
    apply combine_injective
    rw [← hu.values 0 le_rfl y hy.le z (Ioo_subset_Icc_self hz),
      ← hx.values 0 le_rfl y hy.le z (Ioo_subset_Icc_self hz),
      (h.data y hy z hz a).1, (k.data y hy z hz a).1]
  have h₁ (y) (hy : M < y) (z) (hz : z ∈ Ioo 0 π) (a : ℝ) :
      U.w (0,y,z,a) = X.w (0,y,z,a) ∧ V.w (0,y,z,a) = Y.w (0,y,z,a) := by
    apply combine_injective
    rw [← hu.velocity h.equation le_rfl hy hz, ← hx.velocity k.equation le_rfl hy hz,
      h.time_data hM hy hz, k.time_data hM hy hz]
  obtain ⟨su,sv⟩ := hu.solutions h.equation
  obtain ⟨sx,sy⟩ := hx.solutions k.equation
  ext1 x
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    change lift F t r θ a = lift G t r θ a
    rw [hu.values t ht r hr θ hθ, hx.values t ht r hr θ hθ,
      su.unique sx hu.periodic.1 hx.periodic.1 hM
        (fun y hy z hz b => ⟨(h₀ y hy z hz b).1,(h₁ y hy z hz b).1⟩) ht hr hθ a,
      sv.unique sy hu.periodic.2 hx.periodic.2 hM
        (fun y hy z hz b => ⟨(h₀ y hy z hz b).2,(h₁ y hy z hz b).2⟩) ht hr hθ a]

theorem Classical.initial_support {U V : Energy.Scalar} (hu : Classical M F U V)
    (h : CauchySolution M f g F) (hM : 0 < M) (hs : Localized M R₀ f g) :
    Energy.Scalar.ZeroData M R₀ U ∧ Energy.Scalar.ZeroData M R₀ V := by
  have h₀ (y) (hy : M < y) (ha : R₀ < y) (z) (hz : z ∈ Ioo 0 π) (a : ℝ) :
      U.u (0,y,z,a) = 0 ∧ V.u (0,y,z,a) = 0 := by
    apply combine_zero
    rw [← hu.values 0 le_rfl y hy.le z (Ioo_subset_Icc_self hz),
      (h.data y hy z hz a).1, (hs y hy ha z hz).1]
    rfl
  have h₁ (y) (hy : M < y) (ha : R₀ < y) (z) (hz : z ∈ Ioo 0 π) (a : ℝ) :
      U.w (0,y,z,a) = 0 ∧ V.w (0,y,z,a) = 0 := by
    have he : (fun w => f w z (a : Azimuth)) =ᶠ[𝓝 y] (fun _ => (0:ℂ)) := by
      filter_upwards [Ioi_mem_nhds hy, Ioi_mem_nhds ha] with w hw hw'
      rw [(hs w hw hw' z hz).1]
      rfl
    apply combine_zero
    rw [← hu.velocity h.equation le_rfl hy hz, h.time_data hM hy hz, he.deriv_eq,
      (hs y hy ha z hz).2]
    simp
  have hU : Energy.Scalar.ZeroData M R₀ U := fun y hy ha z hz a =>
    ⟨(h₀ y hy ha z hz a).1,(h₁ y hy ha z hz a).1⟩
  have hV : Energy.Scalar.ZeroData M R₀ V := fun y hy ha z hz a =>
    ⟨(h₀ y hy ha z hz a).2,(h₁ y hy ha z hz a).2⟩
  exact ⟨hU,hV⟩

theorem CauchySolution.front (h : CauchySolution M f g F) (hM : 0 < M)
    (hs : Localized M R₀ f g) (ht : 0 ≤ t) (hr : M < r) (hx : R₀+128*t < r)
    (hθ : θ ∈ Icc 0 π) : F t r θ = 0 := by
  obtain ⟨U,V,hu⟩ := h.regular
  obtain ⟨hU,hV⟩ := hu.initial_support h hM hs
  obtain ⟨su,sv⟩ := hu.solutions h.equation
  ext1 x
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    change lift F t r θ a = 0
    rw [hu.values t ht r hr.le θ hθ, su.propagation hM hU ht hr hx hθ,
      sv.propagation hM hV ht hr hx hθ]
    simp [combine]

end Chart
end
end ExtremalKerr

