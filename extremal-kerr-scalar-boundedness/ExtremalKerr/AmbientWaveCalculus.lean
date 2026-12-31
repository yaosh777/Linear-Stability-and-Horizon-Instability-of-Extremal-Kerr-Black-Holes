import ExtremalKerr.AmbientTower

/-! Coordinate derivatives and commuting time and radial directions on
the ambient space used for the regular Cauchy problem. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordinary time derivative obtained by holding the four spatial
ambient coordinates fixed. -/
theorem ambient_time_jet {F : Ambient → E} {y : Ambient} (h : DifferentiableAt ℝ F y) :
    HasDerivAt (fun t => F (t,y.2)) (fderiv ℝ F y (vector .T y)) y.1 := by
  have he : HasDerivAt (fun t => (t,y.2)) (vector .T y) y.1 :=
    (hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 y.2)
  exact h.hasFDerivAt.comp_hasDerivAt y.1 he

/-- The ordinary radial derivative obtained by holding time and the
Cartesian angular coordinates fixed. -/
theorem ambient_radial_jet {F : Ambient → E} {y : Ambient} (h : DifferentiableAt ℝ F y) :
    HasDerivAt (fun r => F (y.1,r,y.2.2)) (fderiv ℝ F y (vector .R y)) y.2.1 := by
  have he : HasDerivAt (fun r => (y.1,r,y.2.2)) (vector .R y) y.2.1 :=
    (hasDerivAt_const y.2.1 y.1).prodMk
      ((hasDerivAt_id' y.2.1).prodMk (hasDerivAt_const y.2.1 y.2.2))
  exact h.hasFDerivAt.comp_hasDerivAt y.2.1 he

private theorem fderiv_vector_time (i : Dir) (y : Ambient) :
    fderiv ℝ (vector i) y (vector .T y) = 0 := by
  apply (ambient_time_jet ((vector_smooth i).differentiable (by simp) y)).unique
  have he : (fun t => vector i (t,y.2)) = fun _ => vector i y :=
    funext fun _ => by cases i <;> rfl
  rw [he]
  exact hasDerivAt_const _ _

private theorem fderiv_vector_radial (i : Dir) (y : Ambient) :
    fderiv ℝ (vector i) y (vector .R y) = 0 := by
  apply (ambient_radial_jet ((vector_smooth i).differentiable (by simp) y)).unique
  have he : (fun r => vector i (y.1,r,y.2.2)) = fun _ => vector i y :=
    funext fun _ => by cases i <;> rfl
  rw [he]
  exact hasDerivAt_const _ _

private theorem Smooth.secondAct_eq (f : Smooth Ambient) (i j : Dir) (y : Ambient) :
    ((f.act i).act j).val y =
      fderiv ℝ f.val y (fderiv ℝ (vector i) y (vector j y)) +
        fderiv ℝ (fderiv ℝ f.val) y (vector j y) (vector i y) := by
  change fderiv ℝ (fun z => fderiv ℝ f.val z (vector i z)) y (vector j y) = _
  rw [fderiv_clm_apply ((f.deriv_smooth).differentiable (by simp) y)
    ((vector_smooth i).differentiable (by simp) y)]
  rfl

/-- All ambient frame derivatives commute with the time derivative. -/
theorem Smooth.act_commute_time (f : Smooth Ambient) (i : Dir) :
    (f.act i).act .T = (f.act .T).act i := by
  apply Subtype.ext
  funext y
  rw [f.secondAct_eq,f.secondAct_eq,fderiv_vector_time]
  have hz : fderiv ℝ (vector .T) y (vector i y) = 0 := by
    change fderiv ℝ (fun _ : Ambient => (1,0,0,0,0)) y (vector i y) = 0
    simp
  rw [hz,map_zero,zero_add,zero_add]
  exact (f.property.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- All ambient frame derivatives commute with the radial derivative. -/
theorem Smooth.act_commute_radial (f : Smooth Ambient) (i : Dir) :
    (f.act i).act .R = (f.act .R).act i := by
  apply Subtype.ext
  funext y
  rw [f.secondAct_eq,f.secondAct_eq,fderiv_vector_radial]
  have hz : fderiv ℝ (vector .R) y (vector i y) = 0 := by
    change fderiv ℝ (fun _ : Ambient => (0,1,0,0,0)) y (vector i y) = 0
    simp
  rw [hz,map_zero,zero_add,zero_add]
  exact (f.property.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem Smooth.act_time_stationary (f : Smooth Ambient)
    (h : ∀ y : Ambient, ∀ t : ℝ, f.val (t,y.2) = f.val y) (y : Ambient) :
    (f.act .T).val y = 0 := by
  change fderiv ℝ f.val y (vector .T y) = 0
  apply (ambient_time_jet (f.property.differentiable (by simp) y)).unique
  rw [funext (h y)]
  exact hasDerivAt_const _ _

end
end ExtremalKerr.Chart.Energy.Frame
