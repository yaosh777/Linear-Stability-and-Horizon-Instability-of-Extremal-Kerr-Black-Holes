import ExtremalKerr.RotationCommute
import ExtremalKerr.RotationCoefficients

/-! # The commutator with the extremal Kerr scalar operator -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

/-- L Dᵢu − Dᵢ L u, written with coefficients regular at the poles. -/
def forcing (M : ℝ) (U : Fields) (i : Dir) (l : Word) (x : Event) :=
  dr i * (2*(radius x*val U (.T::.T::l) x) + 2*M*val U (.T::.T::l) x
    - 4*M*val U (.R::.T::l) x - 2*(radius x*val U (.R::.R::l) x)
    + 2*M*val U (.R::.R::l) x - 2*val U (.R::l) x)
    + 2*M^2*(coord .z x*(rotate i .z x*val U (.T::.T::l) x))
    - 2*M*bracket i .Z (fun d => val U (.R::d::l) x)

variable {M : ℝ} {U : Fields} {x : Event}

set_option maxHeartbeats 1200000 in
theorem Tower.commutator (h : Tower M U) (i : Dir) (l : Word) :
    Along M i (op M U l) (fun x => op M U (i::l) x - forcing M U i l x) := by
  have ht := ((along_A M i).scale (-1)).mul (h.along i (.T::.T::l))
  have hr := ((along_radius M i).scale (4*M)).mul (h.along i (.R::.T::l))
  have hs := (h.along i (.T::l)).scale (2*M)
  have hd := (along_delta M i).mul (h.along i (.R::.R::l))
  have hv := (((along_radius M i).sub (along_const M i M)).scale 2).mul (h.along i (.R::l))
  have hz := (h.along i (.R::.Z::l)).scale (2*M)
  apply ((((((ht.add hr).add hs).add hd).add hv).add hz).add (h.lap_deriv i l)).congr
  · intro x _
    simp only [op,radius,neg_one_mul]
  · intro x hx
    obtain ⟨a,b⟩ := h.central i l hx
    obtain ⟨c,d,e,f⟩ := h.central₂ i l hx
    simp only [op,forcing,dA,a,b,c,d,e,f,radius]
    ring

theorem Tower.forced (h : Tower M U) (i : Dir) (l : Word)
    {f g : Fn} (hf : EqOn (op M U l) f (exterior M)) (hd : Along M i f g) :
    EqOn (op M U (i::l)) (fun x => g x + forcing M U i l x) (exterior M) := by
  intro x hx
  have he := (h.commutator i l).unique (hd.congr hf (fun _ _ => rfl)) hx
  exact sub_eq_iff_eq_add.mp he

theorem Tower.symmetry (h : Tower M U) (l : Word) :
    Along M .T (op M U l) (op M U (.T::l)) ∧
    Along M .Z (op M U l) (op M U (.Z::l)) := by
  constructor
  · apply (h.commutator .T l).change
    intro x _
    simp [forcing,dr,rotate,bracket]
  · apply (h.commutator .Z l).change
    intro x _
    simp [forcing,dr,rotate,bracket]

end
end ExtremalKerr.Chart.Energy.Frame
