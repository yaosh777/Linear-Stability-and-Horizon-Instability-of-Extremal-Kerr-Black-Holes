import ExtremalKerr.RotationJet

/-! # Coordinate functions on the unit sphere and the radial coefficients -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

inductive Axis | x | y | z

def coord (j : Axis) (x : Event) :=
  match j with
  | .x => sin x.2.2.1*cos x.2.2.2
  | .y => sin x.2.2.1*sin x.2.2.2
  | .z => cos x.2.2.1

def rotate (i : Dir) (j : Axis) (x : Event) :=
  match i,j with
  | .X,.x => coord .z x
  | .X,.z => -coord .x x
  | .Y,.y => coord .z x
  | .Y,.z => -coord .y x
  | .Z,.x => -coord .y x
  | .Z,.y => coord .x x
  | _,_ => 0

theorem coord_le (j : Axis) (x : Event) : |coord j x| ≤ 1 := by
  cases j
  · rw [coord,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_sin_le_one _)
  · rw [coord,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)
  · exact abs_cos_le_one _

set_option maxHeartbeats 700000 in
theorem along_coord (M : ℝ) (i : Dir) (j : Axis) :
    Along M i (coord j) (rotate i j) := by
  intro x hx
  have hn := (sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2).ne'
  have hc : cos x.2.2.2^2 = 1 - sin x.2.2.2^2 := by
    linarith only [sin_sq_add_cos_sq x.2.2.2]
  cases j
  · refine ⟨_,_,_,_,(sinD x).mul (cosA x),?_⟩
    cases i <;> simp only [action,rotate,coord]
    all_goals try ring1
    all_goals field_simp; ring_nf
    all_goals rw [hc]; ring
  · refine ⟨_,_,_,_,(sinD x).mul (sinA x),?_⟩
    cases i <;> simp only [action,rotate,coord]
    all_goals try ring1
    all_goals field_simp; ring_nf
    all_goals rw [hc]; ring
  · refine ⟨_,_,_,_,cosD x,?_⟩
    cases i <;> simp only [action,rotate,coord] <;> ring

def radius (x : Event) := x.2.1
def dr (i : Dir) : ℝ := if i = .R then 1 else 0

theorem along_radius (M : ℝ) (i : Dir) : Along M i radius (fun _ => dr i) := by
  intro x _
  have hd : Partial radius x 0 1 0 0 :=
    ⟨hasDerivAt_const _ x.2.1,hasDerivAt_id' _,hasDerivAt_const _ x.2.1,
      hasDerivAt_const _ x.2.1⟩
  refine ⟨_,_,_,_,hd,?_⟩
  cases i <;> simp [dr,action]

def dA (M : ℝ) (i : Dir) (x : Event) :=
  2*dr i*radius x + 2*M*dr i + 2*M^2*coord .z x*rotate i .z x

theorem along_A (M : ℝ) (i : Dir) :
    Along M i (fun x => timeCoeff M x.2.1 x.2.2.1) (dA M i) := by
  have hr := along_radius M i
  have hz := along_coord M i .z
  apply (((hr.mul hr).add ((hz.mul hz).scale (M^2))).add (hr.scale (2*M))).congr
  · intro x _
    simp only [timeCoeff,rho2,radius,coord,sq]
  · intro x _
    unfold dA
    ring

theorem along_delta (M : ℝ) (i : Dir) :
    Along M i (fun x => delta M x.2.1) (fun x => 2*dr i*(radius x-M)) := by
  have h := (along_radius M i).sub (along_const M i M)
  apply (h.mul h).congr
  · intro x _
    simp only [delta,radius,sq]
  · intro x _
    ring

end
end ExtremalKerr.Chart.Energy.Frame
