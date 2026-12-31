import ExtremalKerr.RotationAlgebra

/-! # Commutation with the spherical Laplacian -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

variable {M : ℝ} {U : Fields} {x : Event}

theorem Tower.transport (h : Tower M U) (k i j : Dir) (l : Word) (hx : x ∈ exterior M) :
    val U (k::i::j::l) x - val U (k::j::i::l) x =
      bracket i j (fun d => val U (k::d::l) x) := by
  have a : Along M k (fun y => bracket i j (fun d => val U (d::l) y))
      (fun y => bracket i j (fun d => val U (k::d::l) y)) := by
    have hn (d : Dir) : Along M k (fun y => -val U (d::l) y)
        (fun y => -val U (k::d::l) y) := by
      simpa only [neg_one_mul] using (h.along k (d::l)).scale (-1)
    cases i <;> cases j <;> simp only [bracket] <;>
      first | exact along_const M k 0 | exact hn _ | exact h.along k _
  have b := (h.along k (i::j::l)).sub (h.along k (j::i::l))
  exact b.unique (a.congr (fun _ hy => h.brackets i j l hy) (fun _ _ => rfl)) hx

theorem Tower.lap_deriv (h : Tower M U) (i : Dir) (l : Word) :
    Along M i (lap U l) (lap U (i::l)) := by
  apply (((h.along i (.X::.X::l)).add (h.along i (.Y::.Y::l))).add
    (h.along i (.Z::.Z::l))).change
  intro x hx
  have he (j : Dir) : val U (i::j::j::l) x - val U (j::j::i::l) x =
      bracket i j (fun d => val U (d::j::l) x) +
      bracket i j (fun d => val U (j::d::l) x) := by
    rw [← h.brackets i j (j::l) hx,← h.transport j i j l hx]
    ring
  have h₁ := he .X
  have h₂ := he .Y
  have h₃ := he .Z
  cases i <;> simp only [bracket,lap] at h₁ h₂ h₃ ⊢ <;> linarith only [h₁,h₂,h₃]

theorem Tower.central (h : Tower M U) (i : Dir) (l : Word) (hx : x ∈ exterior M) :
    val U (i::.T::l) x = val U (.T::i::l) x ∧
    val U (i::.R::l) x = val U (.R::i::l) x := by
  have ht := h.brackets i .T l hx
  have hr := h.brackets i .R l hx
  cases i <;> simp only [bracket,sub_eq_zero] at ht hr <;> constructor <;>
    first | rfl | assumption

theorem Tower.central₂ (h : Tower M U) (i : Dir) (l : Word) (hx : x ∈ exterior M) :
    val U (i::.T::.T::l) x = val U (.T::.T::i::l) x ∧
    val U (i::.R::.T::l) x = val U (.R::.T::i::l) x ∧
    val U (i::.R::.R::l) x = val U (.R::.R::i::l) x ∧
    val U (i::.R::.Z::l) x = val U (.R::.Z::i::l) x +
      bracket i .Z (fun d => val U (.R::d::l) x) := by
  rw [(h.central i (.T::l) hx).1,(h.central i (.T::l) hx).2,
    (h.central i (.R::l) hx).2,(h.central i (.Z::l) hx).2]
  have ht := h.transport .T i .T l hx
  have hr := h.transport .R i .T l hx
  have hd := h.transport .R i .R l hx
  have hz := h.transport .R i .Z l hx
  refine ⟨?_,?_,?_,by linarith only [hz]⟩
  all_goals cases i <;> simp only [bracket,sub_eq_zero] at ht hr hd <;>
    first | rfl | assumption

/-- Kerr operator on a word of differentiated fields. -/
def op (M : ℝ) (U : Fields) (l : Word) (x : Event) :=
  -timeCoeff M x.2.1 x.2.2.1 * val U (.T::.T::l) x +
    4*M*x.2.1*val U (.R::.T::l) x + 2*M*val U (.T::l) x +
    delta M x.2.1*val U (.R::.R::l) x + 2*(x.2.1-M)*val U (.R::l) x +
    2*M*val U (.R::.Z::l) x + lap U l x

theorem Tower.operator (h : Tower M U) (l : Word) (hx : x ∈ exterior M) :
    op M U l x = (U l).L M x := by
  obtain ⟨m,hm⟩ := h.second_derivatives l hx
  rw [op,hm,hm,hm,hm,h.derivative .T l hx,h.derivative .R l hx,h.laplacian l hx]
  simp only [second,applied,action,Scalar.L]
  ring

end
end ExtremalKerr.Chart.Energy.Frame
