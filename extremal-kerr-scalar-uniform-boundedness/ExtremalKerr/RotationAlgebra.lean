import ExtremalKerr.RotationJet

/-! # Brackets and the angular Laplacian -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

/-- The orientation is fixed by X = cos a ∂θ − sin a cot θ ∂a. -/
def bracket (i j : Dir) (v : Dir → ℝ) : ℝ :=
  match i,j with
  | .X,.Y => -v .Z
  | .Y,.X => v .Z
  | .Y,.Z => -v .X
  | .Z,.Y => v .X
  | .Z,.X => -v .Y
  | .X,.Z => v .Y
  | _,_ => 0

def lap (U : Fields) (l : Word) (x : Event) :=
  val U (.X::.X::l) x + val U (.Y::.Y::l) x + val U (.Z::.Z::l) x

variable {M : ℝ} {U : Fields} {x : Event}

private theorem cosSq (b : ℝ) : cos b^2 = 1 - sin b^2 := by
  linarith only [sin_sq_add_cos_sq b]

set_option maxHeartbeats 1200000 in
theorem Tower.brackets (h : Tower M U) (i j : Dir) (l : Word) (hx : x ∈ exterior M) :
    val U (i::j::l) x - val U (j::i::l) x = bracket i j (fun k => val U (k::l) x) := by
  obtain ⟨m,hm⟩ := h.second_derivatives l hx
  have e : (fun k => val U (k::l) x) = fun k => applied k (U l) x :=
    funext fun k => h.derivative k l hx
  rw [hm,hm,e]
  have hn := (sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2).ne'
  cases i <;> cases j <;>
    simp only [second,bracket,applied,action,polarTerm,axialTerm,add_zero,sub_self]
  all_goals try ring1
  all_goals
    field_simp
    ring_nf
    simp only [cosSq]
    ring

set_option maxHeartbeats 900000 in
theorem Tower.laplacian (h : Tower M U) (l : Word) (hx : x ∈ exterior M) :
    lap U l x = (U l).dd x + (cos x.2.2.1/sin x.2.2.1)*(U l).q x +
      (U l).pp x/(sin x.2.2.1)^2 := by
  obtain ⟨m,hm⟩ := h.second_derivatives l hx
  have hn := (sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2).ne'
  rw [lap,hm,hm,hm]
  simp only [second,action,polarTerm,axialTerm]
  field_simp
  ring_nf
  simp only [cosSq]
  ring

end
end ExtremalKerr.Chart.Energy.Frame
