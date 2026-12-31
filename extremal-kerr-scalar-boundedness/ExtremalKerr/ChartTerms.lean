import ExtremalKerr.ChartDirections
import ExtremalKerr.ResidualBounds
import ExtremalKerr.DerivativeSupport

/-! # Regular angular coefficients and their coordinate derivatives -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

/-- Regular expressions for chart derivatives. No powers of cotangent
or inverse sine occur in the coefficients. -/
inductive Term (U : Fields) (n : ℕ) : Fn → Prop
| zero : Term U n (fun _ => 0)
| field (i : Dir) (l : Word) (h : l.length ≤ n) : Term U n (val U (i::l))
| add {f g} : Term U n f → Term U n g → Term U n (fun x => f x+g x)
| scale (k : ℝ) {f} : Term U n f → Term U n (fun x => k*f x)
| factor (b : Trig) {f} : Term U n f → Term U n (fun x => b.eval x*f x)

variable {M : ℝ} {U : Fields} {n : ℕ} {f g : Fn}

theorem Term.neg (h : Term U n f) : Term U n (fun x => -f x) := by
  simpa only [neg_one_mul] using h.scale (-1)

theorem Term.sub (h : Term U n f) (k : Term U n g) : Term U n (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Term.mono (h : Term U n f) {m : ℕ} (hm : n ≤ m) : Term U m f := by
  induction h with
  | zero => exact .zero
  | field i l h => exact .field i l (h.trans hm)
  | add _ _ ha hb => exact ha.add hb
  | scale k _ ih => exact ih.scale k
  | factor b _ ih => exact ih.factor b

theorem Term.cont (h : Term U n f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | field i l _ => exact (U (i::l)).u.continuous
  | add _ _ ha hb => exact ha.add hb
  | scale k _ ih => exact ih.const_mul _
  | factor b _ ih => exact b.cont.mul ih

theorem Term.circular (h : Term U n f) (hu : Tower M U) (hc : Circular M (val U [])) :
    Circular M f := by
  induction h with
  | zero => exact fun _ _ => rfl
  | field i l _ => exact hu.circular hc _
  | add _ _ ha hb => exact fun x hx => congrArg₂ (·+·) (ha x hx) (hb x hx)
  | scale k _ ih => exact fun x hx => congrArg (k*·) (ih x hx)
  | factor b _ ih =>
    intro x hx
    have hb : b.eval (shift x) = b.eval x := by
      cases b <;> simp [Trig.eval,shift]
    exact congrArg₂ (·*·) hb (ih x hx)

theorem Term.dom (h : Term U n f) (hu : Tower M U) (hM : 0 < M) :
    Dominated M (total U n) f := by
  induction h with
  | zero => exact dominated_zero _ _
  | field i l hl => exact hu.val_bound hM i l hl
  | add _ _ ha hb => exact ha.add hb
  | scale k _ ih => exact ih.scale k
  | factor b _ ih => exact ih.factor b.bound

theorem polar_term (U : Fields) (l : Word) (hl : l.length ≤ n) :
    Term U n (polarValue U l) :=
  .add (.factor .cosA (.field .X l hl)) (.factor .sinA (.field .Y l hl))

theorem azimuth_term (U : Fields) (l : Word) (hl : l.length ≤ n) :
    Term U n (azimuthValue U l) := by
  have hy := (Term.field (U := U) .Y l hl).factor .cosA
  have hx := (Term.field (U := U) .X l hl).factor .sinA
  exact ((hy.sub hx).factor .cosD).add (.factor .sinD (.field .Z l hl))

theorem Term.coeff_diff (h : Term U n f) (b : Trig) (d : AxisDir) :
    Term U n (fun x => b.rate d x*f x) := by
  cases b <;> cases d <;> simp only [Trig.rate,zero_mul,neg_mul]
  all_goals first | exact Term.zero | exact h.factor .cosD | exact h.factor .cosA |
    exact (h.factor .sinD).neg | exact (h.factor .sinA).neg

theorem Term.differentiate (h : Term U n f) (hu : Tower M U) (d : AxisDir) :
    ∃ g, Term U (n+1) g ∧ Diff M d f g := by
  induction h with
  | zero => exact ⟨_,.zero,fun x _ => hasDerivAt_const (d.atPoint x) (0:ℝ)⟩
  | field i l hl =>
    have H : (i::l).length ≤ n+1 := Nat.succ_le_succ hl
    cases d with
    | radial =>
      refine ⟨_,.field .R (i::l) H,fun x hx => ?_⟩
      rw [hu.derivative .R (i::l) hx]
      exact (hu.local_jet (i::l) hx).ur
    | polar =>
      refine ⟨_,polar_term U (i::l) H,fun x hx => ?_⟩
      rw [← hu.polar (i::l) hx]
      exact (hu.local_jet (i::l) hx).uθ
    | axial =>
      refine ⟨_,.field .Z (i::l) H,fun x hx => ?_⟩
      rw [hu.derivative .Z (i::l) hx]
      exact (hu.local_jet (i::l) hx).ua
  | add _ _ ha hb =>
    obtain ⟨f',bf,df⟩ := ha
    obtain ⟨g',bg,dg⟩ := hb
    exact ⟨_,bf.add bg,df.add dg⟩
  | scale k _ ih =>
    obtain ⟨f',bf,df⟩ := ih
    exact ⟨_,bf.scale k,df.scale k⟩
  | factor b h ih =>
    obtain ⟨f',bf,df⟩ := ih
    exact ⟨_,.add ((h.mono (Nat.le_succ n)).coeff_diff b d) (bf.factor b),
      (b.diff M d).mul df⟩

end
end ExtremalKerr.Chart.Energy.Frame
