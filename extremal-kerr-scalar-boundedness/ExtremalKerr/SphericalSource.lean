import ExtremalKerr.RegularSource

/-! # The spherical Laplacian preserves regular source expressions -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

def Gradient (M : ℝ) (f : Fn) (g : Dir → Fn) :=
  ∀ x ∈ exterior M, ∃ w v q p, Partial f x w v q p ∧
    ∀ i, g i x = action i x.2.2.1 x.2.2.2 w v q p

def north (g : Dir → Fn) (x : Event) :=
  cos x.2.2.2 * g .X x + sin x.2.2.2 * g .Y x

variable {M : ℝ} {U V : Fields} {f : Fn} {g : Dir → Fn}

theorem Regular.gradient (hf : Regular U V f) (h : SmoothPair M U V) :
    ∃ g, (∀ i, Regular U V (g i)) ∧ Gradient M f g := by
  choose g hg hd using hf.diff h
  refine ⟨g,hg,fun x hx => ?_⟩
  obtain ⟨w,v,q,p,hf',_⟩ := hd .T x hx
  refine ⟨w,v,q,p,hf',fun i => ?_⟩
  obtain ⟨W,A,B,C,he,hi⟩ := hd i x hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hf'.unique he
  exact hi

theorem Gradient.polar (h : Gradient M f g) : Diff M .polar f (north g) := by
  intro x hx
  obtain ⟨w,v,q,p,hf,he⟩ := h x hx
  have hq : north g x = q := by
    rw [north,he,he]
    simp only [action]
    linarith only [congrArg (fun z : ℝ => q*z) (sin_sq_add_cos_sq x.2.2.2)]
  rw [hq]
  exact hf.d

theorem Gradient.axial (h : Gradient M f g) : Diff M .axial f (g .Z) := by
  intro x hx
  obtain ⟨w,v,q,p,hf,he⟩ := h x hx
  rw [he]
  exact hf.a

theorem Gradient.rotate (h : Gradient M f g) (x : Event) (hx : x ∈ exterior M) :
    cos x.2.2.2 * g .Y x - sin x.2.2.2 * g .X x =
      (cos x.2.2.1/sin x.2.2.1) * g .Z x := by
  obtain ⟨w,v,q,p,_,he⟩ := h x hx
  rw [he,he,he]
  simp only [action]
  linarith only [congrArg (fun z : ℝ => (cos x.2.2.1/sin x.2.2.1)*p*z)
    (sin_sq_add_cos_sq x.2.2.2)]

def AngularJet (M : ℝ) (f l : Fn) : Prop :=
  ∃ q p d a : Fn, Diff M .polar f q ∧ Diff M .axial f p ∧
    Diff M .polar q d ∧ Diff M .axial p a ∧ ∀ x ∈ exterior M,
      l x = d x + (cos x.2.2.1/sin x.2.2.1)*q x + a x/(sin x.2.2.1)^2

theorem Gradient.xy (h : Gradient M f g) (x : Event) (hx : x ∈ exterior M) :
    g .X x = cos x.2.2.2*north g x - sin x.2.2.2*(cos x.2.2.1/sin x.2.2.1)*g .Z x ∧
    g .Y x = sin x.2.2.2*north g x + cos x.2.2.2*(cos x.2.2.1/sin x.2.2.1)*g .Z x := by
  obtain ⟨w,v,q,p,hf,he⟩ := h x hx
  have hq : north g x = q := (h.polar _ hx).unique hf.d
  rw [hq,he,he,he]
  exact ⟨rfl,rfl⟩

def north₂ (g₁ g₂ : Dir → Fn) (x : Event) :=
  cos x.2.2.2 * north g₁ x + sin x.2.2.2 * north g₂ x

variable {g₁ g₂ g₃ : Dir → Fn}

theorem north_diff (h₁ : Gradient M (g .X) g₁) (h₂ : Gradient M (g .Y) g₂) :
    Diff M .polar (north g) (north₂ g₁ g₂) := by
  intro x hx
  have hd := ((h₁.polar x hx).const_mul (cos x.2.2.2)).add
    ((h₂.polar x hx).const_mul (sin x.2.2.2))
  exact hd

theorem Gradient.rotated_diff (h : Gradient M f g)
    (h₁ : Gradient M (g .X) g₁) (h₂ : Gradient M (g .Y) g₂) (h₃ : Gradient M (g .Z) g₃)
    (x : Event) (hx : x ∈ exterior M) :
    cos x.2.2.2*g₂ .Z x - sin x.2.2.2*g₁ .Z x =
      north g x + (cos x.2.2.1/sin x.2.2.1)*g₃ .Z x := by
  let a := x.2.2.2
  have hd := ((hasDerivAt_cos a).mul (h₂.axial x hx)).sub
    ((hasDerivAt_sin a).mul (h₁.axial x hx))
  have he := (h₃.axial x hx).const_mul (cos x.2.2.1/sin x.2.2.1)
  have hz := hd.unique (he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b =>
    h.rotate (x.1,x.2.1,x.2.2.1,b) ⟨hx.1,hx.2.1,hx.2.2.1,mem_univ _⟩))
  simp only [a,AxisDir.line] at hz
  unfold north
  linarith only [hz]

/-- The sum of the three rotational squares is the round spherical
Laplacian on the open polar chart. -/
theorem Gradient.spherical_formula (hd : Gradient M f g)
    (h₁ : Gradient M (g .X) g₁) (h₂ : Gradient M (g .Y) g₂) (h₃ : Gradient M (g .Z) g₃)
    (x : Event) (hx : x ∈ exterior M) :
    g₁ .X x + g₂ .Y x + g₃ .Z x =
      north₂ g₁ g₂ x + (cos x.2.2.1/sin x.2.2.1)*north g x +
        g₃ .Z x/(sin x.2.2.1)^2 := by
  have hn := (sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2).ne'
  have hr := hd.rotated_diff h₁ h₂ h₃ x hx
  have ht : (cos x.2.2.1/sin x.2.2.1)^2 + 1 = 1/(sin x.2.2.1)^2 := by
    field_simp
    linarith only [sin_sq_add_cos_sq x.2.2.1]
  simp only [(h₁.xy x hx).1,(h₂.xy x hx).2,north₂]
  rw [show g₃ .Z x/(sin x.2.2.1)^2 = g₃ .Z x * (1/(sin x.2.2.1)^2) by ring,← ht]
  linarith only [congrArg (fun z : ℝ => (cos x.2.2.1/sin x.2.2.1)*z) hr]

theorem Gradient.spherical_jet (hd : Gradient M f g)
    (h₁ : Gradient M (g .X) g₁) (h₂ : Gradient M (g .Y) g₂) (h₃ : Gradient M (g .Z) g₃) :
    AngularJet M f (fun x => g₁ .X x + g₂ .Y x + g₃ .Z x) :=
  ⟨north g,g .Z,north₂ g₁ g₂,g₃ .Z,hd.polar,hd.axial,north_diff h₁ h₂,h₃.axial,
    hd.spherical_formula h₁ h₂ h₃⟩

private theorem north_continuous {g : Dir → Fn} (hg : ∀ i, Continuous (g i)) : Continuous (north g) := by
  unfold north
  exact ((continuous_cos.comp continuous_snd.snd.snd).mul (hg .X)).add
    ((continuous_sin.comp continuous_snd.snd.snd).mul (hg .Y))

/-- Continuous angular jets and a regular periodic first azimuthal
derivative for integration against the physical spherical modes. -/
theorem Regular.angular_jet_continuous (hf : Regular U V f) (h : SmoothPair M U V) :
    ∃ l q p d a : Fn, Regular U V l ∧ Continuous q ∧ Regular U V p ∧ Continuous d ∧ Continuous a ∧
      Diff M .polar f q ∧ Diff M .axial f p ∧ Diff M .polar q d ∧ Diff M .axial p a ∧
      ∀ x ∈ exterior M,
        l x = d x + (cos x.2.2.1/sin x.2.2.1)*q x + a x/(sin x.2.2.1)^2 := by
  obtain ⟨g,hg,hd⟩ := hf.gradient h
  obtain ⟨a,ha,h₁⟩ := (hg .X).gradient h
  obtain ⟨b,hb,h₂⟩ := (hg .Y).gradient h
  obtain ⟨c,hc,h₃⟩ := (hg .Z).gradient h
  refine ⟨_,north g,g .Z,north₂ a b,c .Z,((ha .X).add (hb .Y)).add (hc .Z),
    north_continuous (fun i => (hg i).cont),hg .Z,?_,(hc .Z).cont,
    hd.polar,hd.axial,north_diff h₁ h₂,h₃.axial,fun x hx => ?_⟩
  · unfold north₂
    exact ((continuous_cos.comp continuous_snd.snd.snd).mul (north_continuous fun i => (ha i).cont)).add
      ((continuous_sin.comp continuous_snd.snd.snd).mul (north_continuous fun i => (hb i).cont))
  · exact hd.spherical_formula h₁ h₂ h₃ x hx

theorem Regular.angular_jet (hf : Regular U V f) (h : SmoothPair M U V) :
    ∃ l, Regular U V l ∧ AngularJet M f l := by
  obtain ⟨l,q,p,d,a,hl,_,_,_,_,hq,hp,hd,ha,he⟩ := hf.angular_jet_continuous h
  exact ⟨l,hl,q,p,d,a,hq,hp,hd,ha,he⟩

end
end ExtremalKerr.Chart.Energy.Frame
