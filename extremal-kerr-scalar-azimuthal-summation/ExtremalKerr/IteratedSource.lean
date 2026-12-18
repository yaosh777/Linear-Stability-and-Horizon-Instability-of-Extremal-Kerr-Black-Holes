import ExtremalKerr.KerrCommutator

/-! # Residuals of differentiated fields at arbitrary order -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

/-- A commutator expression is independent of the field being evaluated.
At level \(n\) every term has one to \(n+1\) derivatives and at most one
power of the radial coordinate. -/
inductive Source (n : ℕ) : (Fields → Fn) → Prop
| zero : Source n (fun _ _ => 0)
| field (i : Dir) (l : Word) (h : l.length ≤ n) : Source n (fun U => val U (i::l))
| radial (i : Dir) (l : Word) (h : l.length ≤ n) :
    Source n (fun U x => radius x*val U (i::l) x)
| add {f g} : Source n f → Source n g → Source n (fun U x => f U x+g U x)
| scale (k : ℝ) {f} : Source n f → Source n (fun U x => k*f U x)
| sphere (j : Axis) {f} : Source n f → Source n (fun U x => coord j x*f U x)

variable {M : ℝ} {n : ℕ} {f g : Fields → Fn}

theorem Source.neg (h : Source n f) : Source n (fun U x => -f U x) := by
  simpa only [neg_one_mul] using h.scale (-1)

theorem Source.sub (h : Source n f) (k : Source n g) :
    Source n (fun U x => f U x-g U x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Source.next (h : Source n f) : Source (n+1) f := by
  induction h with
  | zero => exact .zero
  | field i l h => exact .field i l (Nat.le_succ_of_le h)
  | radial i l h => exact .radial i l (Nat.le_succ_of_le h)
  | add _ _ ha hb => exact ha.add hb
  | scale k _ ih => exact ih.scale k
  | sphere j _ ih => exact ih.sphere j

theorem Source.rotated (h : Source n f) (i : Dir) (j : Axis) :
    Source n (fun U x => rotate i j x*f U x) := by
  cases i <;> cases j <;> simp only [rotate,zero_mul,neg_mul] <;>
    first | exact Source.zero | exact h.sphere _ | exact (h.sphere _).neg

theorem Source.differentiate (h : Source n f) (M : ℝ) (i : Dir) :
    ∃ g, Source (n+1) g ∧ ∀ U, Tower M U → Along M i (f U) (g U) := by
  induction h with
  | zero => exact ⟨_,.zero,fun _ _ => along_const M i 0⟩
  | field j l h => exact ⟨_,.field i (j::l) (Nat.succ_le_succ h),fun _ hu => hu.along i (j::l)⟩
  | radial j l h =>
    exact ⟨_,.add (.scale (dr i) (.field j l (Nat.le_succ_of_le h)))
      (.radial i (j::l) (Nat.succ_le_succ h)),fun _ hu => (along_radius M i).mul (hu.along i (j::l))⟩
  | add _ _ ha hb =>
    obtain ⟨f',bf,df⟩ := ha
    obtain ⟨g',bg,dg⟩ := hb
    exact ⟨_,bf.add bg,fun U hu => (df U hu).add (dg U hu)⟩
  | scale k _ ih =>
    obtain ⟨f',bf,df⟩ := ih
    exact ⟨_,bf.scale k,fun U hu => (df U hu).scale k⟩
  | sphere j h ih =>
    obtain ⟨f',bf,df⟩ := ih
    exact ⟨_,.add (h.next.rotated i j) (bf.sphere j),fun U hu => (along_coord M i j).mul (df U hu)⟩

theorem source_forcing (M : ℝ) (i : Dir) (l : Word) :
    Source (l.length+1) (fun U => forcing M U i l) := by
  have a := Source.field .T (.T::l) (le_refl (l.length+1))
  have b := Source.field .R (.T::l) (le_refl (l.length+1))
  have c := Source.field .R (.R::l) (le_refl (l.length+1))
  have d := Source.field .R l (Nat.le_succ _)
  have p := Source.radial .T (.T::l) (le_refl (l.length+1))
  have q := Source.radial .R (.R::l) (le_refl (l.length+1))
  have e : Source (l.length+1)
      (fun U x => bracket i .Z (fun j => val U (.R::j::l) x)) := by
    cases i <;> simp only [bracket] <;>
      first | exact Source.zero | exact Source.field (n := l.length+1) _ _ le_rfl | exact
        (Source.field (n := l.length+1) .R (.X::l) le_rfl).neg
  have t₁ := ((((p.scale 2).add (a.scale (2*M))).sub (b.scale (4*M))).sub (q.scale 2))
  have t₂ := ((t₁.add (c.scale (2*M))).sub (d.scale 2)).scale (dr i)
  exact (t₂.add (((a.rotated i .z).sphere .z).scale (2*M^2))).sub (e.scale (2*M))

/-- One commutator expression works for all fields satisfying the
homogeneous equation at order zero. -/
theorem Tower.sources (M : ℝ) (l : Word) :
    ∃ f, Source l.length f ∧
      ∀ U, Tower M U → (∀ x ∈ exterior M, (U []).L M x = 0) →
        EqOn (op M U l) (f U) (exterior M) := by
  induction l with
  | nil => exact ⟨_,.zero,fun U h hw x hx => (h.operator [] hx).trans (hw x hx)⟩
  | cons i l ih =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,hd⟩ := hf.differentiate M i
    exact ⟨_,hg.add (source_forcing M i l),fun U h hw => h.forced i l (he U h hw) (hd U h)⟩

end
end ExtremalKerr.Chart.Energy.Frame