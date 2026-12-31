import ExtremalKerr.ChartTerms

/-! # Angular estimates for regular derivatives on the whole sphere -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

variable {M : ℝ} {U : Fields} {f g : Fn} {n : ℕ}

theorem Term.envelope (hf : Term U n f) (h : Tower M U) (hM : 0 < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B, K ≤ B → ∀ t, 0 < t → ∀ r, M < r →
      ∀ θ ∈ Ioo 0 π, ∀ a, |f (t,r,θ,a)| ≤ System.envelope (family U n) B t r θ a := by
  obtain ⟨K,hK,hf'⟩ := hf.dom h hM
  refine ⟨K,hK,fun B hB t ht r hr θ hθ a => ?_⟩
  have hx : (t,r,θ,a) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
  apply (hf' _ hx).trans
  unfold System.envelope
  rw [← total_sq]
  apply mul_le_mul hB _ (total_nonneg _ _ _) (hK.trans hB)
  nlinarith only [sq_nonneg (total U n (t,r,θ,a)-1/2)]

theorem Term.orbit (hf : Term U n f) (h : Tower M U) (hM : 0 < M)
    (hc : Circular M (val U [])) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B, K ≤ B → ∀ t, 0 < t → ∀ r, M < r →
      ∀ θ ∈ Ioo 0 π, Trace.Orbit (fun a => f (t,r,θ,a))
        (System.envelope (family U (n+1)) B t r θ) := by
  obtain ⟨z,hz,hd⟩ := hf.differentiate h .axial
  obtain ⟨A,hA,ha⟩ := (hf.mono (Nat.le_succ n)).envelope h hM
  obtain ⟨B,_,hb⟩ := hz.envelope h hM
  refine ⟨max A B,hA.trans (le_max_left _ _),fun K hk t ht r hr θ hθ => ?_⟩
  have hx (a : ℝ) : (t,r,θ,a) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
  have hu := hz.cont
  exact ⟨fun a => hf.circular h hc _ (hx a),fun a => z (t,r,θ,a),
    hu.comp (show Continuous (fun a : ℝ => (t,r,θ,a)) by fun_prop),
    fun a => hd _ (hx a),fun a =>
      ⟨ha K ((le_max_left _ _).trans hk) t ht r hr θ hθ a,
        hb K ((le_max_right _ _).trans hk) t ht r hr θ hθ a⟩⟩

theorem Term.angular (hf : Term U n f) (h : Tower M U) (hM : 0 < M)
    (hc : Circular M (val U [])) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, 0 < t → ∀ r, M < r →
      Trace.Angular (fun θ a => f (t,r,θ,a)) (System.envelope (family U (n+3)) K t r) := by
  obtain ⟨d,hd,df⟩ := hf.differentiate h .polar
  obtain ⟨e,he,dd⟩ := hd.differentiate h .polar
  obtain ⟨K,hK,h₁⟩ := (hf.mono (show n ≤ n+2 by omega)).orbit h hM hc
  obtain ⟨B,_,h₂⟩ := (hd.mono (Nat.le_succ (n+1))).orbit h hM hc
  obtain ⟨C,_,h₃⟩ := he.orbit h hM hc
  let k := max K (max B C)
  have a₁ : K ≤ k := le_max_left _ _
  have a₂ : B ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have a₃ : C ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨k,hK.trans a₁,fun t ht r hr => ⟨fun θ a => d (t,r,θ,a),fun θ a => e (t,r,θ,a),
    ?_,?_,fun θ hθ => ⟨h₁ k a₁ t ht r hr θ hθ,h₂ k a₂ t ht r hr θ hθ,
      h₃ k a₃ t ht r hr θ hθ⟩⟩⟩
  · intro a
    have cf := hf.cont
    have cd := hd.cont
    have ce := he.cont
    have he' : Continuous (fun θ : ℝ => (t,r,θ,a)) := by fun_prop
    exact ⟨cf.comp he',cd.comp he',ce.comp he'⟩
  · intro θ hθ a
    have hx : (t,r,θ,a) ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
    exact ⟨df _ hx,dd _ hx⟩

/-- The comparison with a regular expression is needed only away from
the poles. Continuity and the trace estimates take care of the limits. -/
def Represented (M : ℝ) (U : Fields) (n : ℕ) (f : Fn) :=
  ∃ g, Term U n g ∧ EqOn f g (exterior M)

theorem Represented.diff (hf : Represented M U n f) (h : Tower M U)
    {d : AxisDir} (hd : Diff M d f g) : Represented M U (n+1) g := by
  obtain ⟨f',hf',he⟩ := hf
  obtain ⟨g',hg',hd'⟩ := hf'.differentiate h d
  exact ⟨g',hg',hd.unique (hd'.congr he)⟩

theorem Represented.next (hf : Represented M U n f) : Represented M U (n+1) f := by
  obtain ⟨g,hg,he⟩ := hf
  exact ⟨g,hg.mono (Nat.le_succ n),he⟩

end
end ExtremalKerr.Chart.Energy.Frame
