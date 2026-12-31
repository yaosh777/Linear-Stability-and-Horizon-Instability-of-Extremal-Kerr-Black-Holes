import ExtremalKerr.KerrHyperbolicSystem

/-! Prescribing geometric Cauchy data through the smooth first-order
system. The existence step is the first-order initial value problem. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Chart
open scoped ContDiff

/-- The displacement, transport momentum and spatial gradient prescribed
by smooth extensions of the geometric displacement and normal data. -/
def kerrInitialState (M : ℝ) (hM : 0 < M) (f g : Smooth Ambient) : SmoothWaveState :=
  (f,smoothMul ⟨kerrMomentumScale M,kerrMomentumScale_smooth hM⟩ g,
    fun i => f.act (kerrSpatialDir i))

/-- A first-order state attains the prescribed Cauchy data on the zero
time slice of the ambient space. -/
def KerrInitialData (M : ℝ) (hM : 0 < M) (s : SmoothWaveState) (f g : Smooth Ambient) : Prop :=
  ∀ (r : ℝ) (z : ℝ × ℝ × ℝ),
    waveStateAt s (0,r,z) = waveStateAt (kerrInitialState M hM f g) (0,r,z)

private def freezeTime : Ambient →L[ℝ] Ambient :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))

private theorem freezeTime_spatial (i : Fin 4) (r : ℝ) (z : ℝ × ℝ × ℝ) :
    freezeTime (vector (kerrSpatialDir i) (0,r,z)) = vector (kerrSpatialDir i) (0,r,z) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · fin_cases j <;> rfl

/-- A spatial frame derivative on the initial slice only uses the
restriction of the ambient function to that slice. -/
theorem act_spatial_congr_initial {u v : Smooth Ambient}
    (he : ∀ (r : ℝ) (z : ℝ × ℝ × ℝ), u.val (0,r,z) = v.val (0,r,z))
    (i : Fin 4) (r : ℝ) (z : ℝ × ℝ × ℝ) :
    (u.act (kerrSpatialDir i)).val (0,r,z) = (v.act (kerrSpatialDir i)).val (0,r,z) := by
  let y : Ambient := (0,r,z)
  have hf : u.val ∘ freezeTime = v.val ∘ freezeTime :=
    funext fun x => he x.2.1 x.2.2
  have hc (f : Smooth Ambient) :
      fderiv ℝ (f.val ∘ freezeTime) y = (fderiv ℝ f.val y).comp freezeTime :=
    ((f.gradient (freezeTime y)).comp y freezeTime.hasFDerivAt).fderiv
  have hd := congrArg (fun f : Ambient → ℝ => fderiv ℝ f y (vector (kerrSpatialDir i) y)) hf
  rwa [hc u,hc v,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,freezeTime_spatial] at hd

/-- The prescribed first-order data satisfy the initial gradient constraints. -/
theorem KerrInitialData.gradient_at_zero {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    {f g : Smooth Ambient} (hd : KerrInitialData M hM s f g) :
    ∀ i (r : ℝ) (z : ℝ × ℝ × ℝ),
      (s.2.2 i).val (0,r,z) = (s.1.act (kerrSpatialDir i)).val (0,r,z) := by
  intro i r z
  have he : (s.2.2 i).val (0,r,z) = (f.act (kerrSpatialDir i)).val (0,r,z) :=
    congrArg (fun w : WaveState => w.2.2 i) (hd r z)
  exact he.trans (act_spatial_congr_initial
    (fun a b => congrArg Prod.fst (hd a b)) i r z).symm

/-- The first-order initial data give the compatible gradient needed for
recovery of the scalar equation. -/
theorem KerrFirstOrder.wave_of_initialData {M : ℝ} {hM : 0 < M} {s : SmoothWaveState}
    {f g : Smooth Ambient} (hs : KerrFirstOrder M hM s) (hd : KerrInitialData M hM s f g) :
    ∀ y, kerrAmbientWave M s.1 y = 0 :=
  hs.ambient_wave hd.gradient_at_zero

theorem kerrMomentum_eq_scaled_normal {M : ℝ} (hM : 0 < M) (u v : Smooth Ambient)
    (t r θ a : ℝ) (hr : M ≤ r) :
    combine ((kerrMomentum M hM u).val (embed (t,r,θ,a)))
      ((kerrMomentum M hM v).val (embed (t,r,θ,a))) =
      (kerrMomentumScale M (embed (t,r,θ,a)) : ℂ)*normal M (lift (Smooth.field u v)) t r θ a := by
  let x : Event := (t,r,θ,a)
  let y := embed x
  have hr₀ : M/2 ≤ x.2.1 := le_trans (by linarith) hr
  have hT := (Smooth.dt u v t r θ a).deriv
  have hR := (Smooth.drad u v t r θ a).deriv
  change _ = combine ((u.pull.atVec Smooth.eT).val x) ((v.pull.atVec Smooth.eT).val x) at hT
  change _ = combine ((u.pull.atVec Smooth.eR).val x) ((v.pull.atVec Smooth.eR).val x) at hR
  rw [(u.tangents x).1,(v.tangents x).1] at hT
  rw [(u.tangents x).2.1,(v.tangents x).2.1] at hR
  change T (lift (Smooth.field u v)) t r θ a =
    combine ((u.act .T).val y) ((v.act .T).val y) at hT
  change R (lift (Smooth.field u v)) t r θ a =
    combine ((u.act .R).val y) ((v.act .R).val y) at hR
  have hA : (timeCoeff M r θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (timeCoeff_pos hM hr θ).ne'
  have hQ : (√(rho2 M r θ*timeCoeff M r θ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr
      (mul_pos (rho2_pos (hM.trans_le hr) M θ) (timeCoeff_pos hM hr θ))).ne'
  have hd : kerrShiftSpeed M y = 2*M*r/timeCoeff M r θ := by
    unfold kerrShiftSpeed
    rw [kerrEffectiveRadius_embed hM hr₀,kerrTimeWeight_embed hM hr₀]
  change combine ((u.act .T).val y-kerrShiftSpeed M y*(u.act .R).val y)
      ((v.act .T).val y-kerrShiftSpeed M y*(v.act .R).val y) =
    (kerrMomentumScale M (embed x) : ℂ)*normal M (lift (Smooth.field u v)) t r θ a
  have hscale : kerrMomentumScale M (embed x) =
      √(rho2 M r θ*timeCoeff M r θ)/timeCoeff M r θ := kerrMomentumScale_embed hM hr₀
  rw [hd,hscale,normal,hT,hR]
  unfold combine
  push_cast
  field_simp [hA,hQ]
  ring

end
end ExtremalKerr.Chart.Energy.Frame

namespace ExtremalKerr
noncomputable section
open Chart Chart.Energy Chart.Energy.Frame

private theorem solves_of_componentEquations {M : ℝ} {hM : 0 < M} {s₁ s₂ : SmoothWaveState}
    {f₁ f₂ g₁ g₂ : Smooth Ambient}
    (hEq : ∀ t r θ a, 0 < t → M < r → θ ∈ Set.Ioo 0 Real.pi →
      wave M (lift (Smooth.field s₁.1 s₂.1)) t r θ a = 0)
    (hp₁ : ∀ x : Event, x.1 = 0 →
      s₁.2.1.val (embed x) = (kerrMomentum M hM s₁.1).val (embed x))
    (hp₂ : ∀ x : Event, x.1 = 0 →
      s₂.2.1.val (embed x) = (kerrMomentum M hM s₂.1).val (embed x))
    (hd₁ : KerrInitialData M hM s₁ f₁ g₁) (hd₂ : KerrInitialData M hM s₂ f₂ g₂) :
    Solves M (fun r θ => Smooth.field f₁ f₂ 0 r θ)
      (fun r θ => Smooth.field g₁ g₂ 0 r θ) s₁.1 s₂.1 := by
  refine ⟨hEq,?_⟩
  intro r hr θ hθ a
  let y := embed (0,r,θ,a)
  have hu : s₁.1.val y = f₁.val y := congrArg Prod.fst (hd₁ r y.2.2)
  have hv : s₂.1.val y = f₂.val y := congrArg Prod.fst (hd₂ r y.2.2)
  constructor
  · change lift (Smooth.field s₁.1 s₂.1) 0 r θ a = lift (Smooth.field f₁ f₂) 0 r θ a
    rw [Smooth.values,Smooth.values]
    change combine (s₁.1.val y) (s₂.1.val y) = combine (f₁.val y) (f₂.val y)
    rw [hu,hv]
  · have he₁ : s₁.2.1.val y = kerrMomentumScale M y*g₁.val y :=
      congrArg (fun v : WaveState => v.2.1) (hd₁ r y.2.2)
    have he₂ : s₂.2.1.val y = kerrMomentumScale M y*g₂.val y :=
      congrArg (fun v : WaveState => v.2.1) (hd₂ r y.2.2)
    have hn := kerrMomentum_eq_scaled_normal hM s₁.1 s₂.1 0 r θ a hr.le
    change combine ((kerrMomentum M hM s₁.1).val y) ((kerrMomentum M hM s₂.1).val y) =
      (kerrMomentumScale M y : ℂ)*normal M (lift (Smooth.field s₁.1 s₂.1)) 0 r θ a at hn
    rw [← hp₁ (0,r,θ,a) rfl,← hp₂ (0,r,θ,a) rfl,he₁,he₂] at hn
    change normal M (lift (Smooth.field s₁.1 s₂.1)) 0 r θ a = lift (Smooth.field g₁ g₂) 0 r θ a
    rw [Smooth.values]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (kerrMomentumScale_pos hM y).ne')
    rw [← hn]
    change combine (kerrMomentumScale M y*g₁.val y) (kerrMomentumScale M y*g₂.val y) =
      (kerrMomentumScale M y : ℂ)*combine (g₁.val y) (g₂.val y)
    unfold combine
    push_cast
    ring

/-- Smooth real first-order solutions give a Kerr solution with the
prescribed geometric Cauchy data. -/
theorem Solves.of_kerrFirstOrder {M : ℝ} {hM : 0 < M} {s₁ s₂ : SmoothWaveState}
    {f₁ f₂ g₁ g₂ : Smooth Ambient}
    (hs₁ : KerrFirstOrder M hM s₁) (hs₂ : KerrFirstOrder M hM s₂)
    (hd₁ : KerrInitialData M hM s₁ f₁ g₁) (hd₂ : KerrInitialData M hM s₂ f₂ g₂) :
    Solves M (fun r θ => Smooth.field f₁ f₂ 0 r θ)
      (fun r θ => Smooth.field g₁ g₂ 0 r θ) s₁.1 s₂.1 :=
  solves_of_componentEquations
    (kerrAmbientWave_homogeneous hM s₁.1 s₂.1
      (hs₁.wave_of_initialData hd₁) (hs₂.wave_of_initialData hd₂)).wave_zero
    (fun _ _ => congrArg (fun f : Smooth Ambient => f.val _) hs₁.gradient_constraints.1)
    (fun _ _ => congrArg (fun f : Smooth Ambient => f.val _) hs₂.gradient_constraints.1) hd₁ hd₂

/-- The physical Cauchy problem only requires the row equations in the
future angular neighborhood containing the sphere. -/
theorem Solves.of_kerrFutureRows {M : ℝ} {hM : 0 < M} {s₁ s₂ : SmoothWaveState}
    {f₁ f₂ g₁ g₂ : Smooth Ambient}
    (hs₁ : KerrFutureRows M hM s₁) (hs₂ : KerrFutureRows M hM s₂)
    (hd₁ : KerrInitialData M hM s₁ f₁ g₁) (hd₂ : KerrInitialData M hM s₂ f₂ g₂) :
    Solves M (fun r θ => Smooth.field f₁ f₂ 0 r θ)
      (fun r θ => Smooth.field g₁ g₂ 0 r θ) s₁.1 s₂.1 := by
  refine solves_of_componentEquations ?_ ?_ ?_ hd₁ hd₂
  · intro t r θ a ht hr hθ
    let x : Event := (t,r,θ,a)
    have hx : x ∈ exterior M := ⟨ht,hr,hθ,Set.mem_univ a⟩
    have hy := embed_mem_kerrAngularNeighborhood x
    change wave M (lift (Smooth.field s₁.1 s₂.1)) x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
    rw [← kerrAmbientWave_eq_chart hM s₁.1 s₂.1 (x := x) hx,
      hs₁.ambient_wave hd₁.gradient_at_zero hy ht,
      hs₂.ambient_wave hd₂.gradient_at_zero hy ht]
    simp [combine]
  · exact fun x hx => hs₁.momentum_at (embed_mem_kerrAngularNeighborhood x) hx.ge
  · exact fun x hx => hs₂.momentum_at (embed_mem_kerrAngularNeighborhood x) hx.ge

end
end ExtremalKerr
