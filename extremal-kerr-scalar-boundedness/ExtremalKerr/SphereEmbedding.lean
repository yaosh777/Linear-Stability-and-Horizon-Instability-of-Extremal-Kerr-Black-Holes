import ExtremalKerr.SmoothPartial

/-! # The ingoing angular chart as a map to the unit sphere -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

open scoped ContDiff

/-- Time, radius and the three Cartesian coordinates of the unit sphere. -/
abbrev Ambient := ℝ × ℝ × ℝ × ℝ × ℝ

def embed (x : Event) : Ambient :=
  (x.1,x.2.1,sin x.2.2.1*cos x.2.2.2,sin x.2.2.1*sin x.2.2.2,cos x.2.2.1)

def unitA (x : Event) : Ambient := (0,0,-sin x.2.2.2,cos x.2.2.2,0)
def unitD (x : Event) : Ambient :=
  (0,0,cos x.2.2.1*cos x.2.2.2,cos x.2.2.1*sin x.2.2.2,-sin x.2.2.1)

def vector (i : Dir) (y : Ambient) : Ambient :=
  match i with
  | .T => (1,0,0,0,0)
  | .R => (0,1,0,0,0)
  | .X => (0,0,y.2.2.2.2,0,-y.2.2.1)
  | .Y => (0,0,0,y.2.2.2.2,-y.2.2.2.1)
  | .Z => (0,0,-y.2.2.2.1,y.2.2.1,0)

theorem embed_smooth : ContDiff ℝ ∞ embed := by unfold embed; fun_prop

theorem vector_smooth (i : Dir) : ContDiff ℝ ∞ (vector i) := by
  cases i <;> unfold vector <;> simp only <;> fun_prop

theorem unitA_smooth : ContDiff ℝ ∞ unitA := by unfold unitA; fun_prop

theorem vector_x (x : Event) :
    vector .X (embed x) = cos x.2.2.2 • unitD x -
      (sin x.2.2.2*cos x.2.2.1) • unitA x := by
  have hc : cos x.2.2.2^2 = 1 - sin x.2.2.2^2 := by
    linarith only [sin_sq_add_cos_sq x.2.2.2]
  simp [vector,embed,unitD,unitA,Prod.smul_mk,Prod.mk_sub_mk]
  all_goals repeat' apply And.intro
  all_goals try ring1
  all_goals ring_nf; rw [hc]; ring

theorem vector_y (x : Event) :
    vector .Y (embed x) = sin x.2.2.2 • unitD x +
      (cos x.2.2.2*cos x.2.2.1) • unitA x := by
  have hc : cos x.2.2.2^2 = 1 - sin x.2.2.2^2 := by
    linarith only [sin_sq_add_cos_sq x.2.2.2]
  simp [vector,embed,unitD,unitA,Prod.smul_mk,Prod.mk_add_mk]
  all_goals repeat' apply And.intro
  all_goals try ring1
  all_goals ring_nf; rw [hc]; ring

theorem vector_z (x : Event) :
    vector .Z (embed x) = sin x.2.2.1 • unitA x := by
  simp [vector,embed,unitA,Prod.smul_mk]

theorem embed_time (x : Event) :
    HasDerivAt (fun t => embed (t,x.2)) (vector .T (embed x)) x.1 :=
  (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 (embed x).2)

theorem embed_radial (x : Event) :
    HasDerivAt (fun r => embed (x.1,r,x.2.2)) (vector .R (embed x)) x.2.1 :=
  (hasDerivAt_const x.2.1 x.1).prodMk
    ((hasDerivAt_id' x.2.1).prodMk (hasDerivAt_const x.2.1 (embed x).2.2))

theorem embed_polar (x : Event) :
    HasDerivAt (fun y => embed (x.1,x.2.1,y,x.2.2.2)) (unitD x) x.2.2.1 := by
  have h := hasDerivAt_sin x.2.2.1
  exact (hasDerivAt_const x.2.2.1 x.1).prodMk ((hasDerivAt_const x.2.2.1 x.2.1).prodMk
    ((h.mul_const (cos x.2.2.2)).prodMk
      ((h.mul_const (sin x.2.2.2)).prodMk (hasDerivAt_cos x.2.2.1))))

theorem embed_axial (x : Event) :
    HasDerivAt (fun y => embed (x.1,x.2.1,x.2.2.1,y)) (vector .Z (embed x)) x.2.2.2 := by
  have h := ((hasDerivAt_cos x.2.2.2).const_mul (sin x.2.2.1)).prodMk
    (((hasDerivAt_sin x.2.2.2).const_mul (sin x.2.2.1)).prodMk (hasDerivAt_const x.2.2.2 (cos x.2.2.1)))
  rw [mul_neg] at h
  exact (hasDerivAt_const x.2.2.2 x.1).prodMk ((hasDerivAt_const x.2.2.2 x.2.1).prodMk h)

end
end ExtremalKerr.Chart.Energy.Frame
