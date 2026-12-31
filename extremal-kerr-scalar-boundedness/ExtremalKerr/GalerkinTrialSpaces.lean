import ExtremalKerr.SymmetricGalerkin

/-! Nested Galerkin spans containing any prescribed countable family
of smooth tests with a common compact support. -/

namespace ExtremalKerr.GalerkinBasis
noncomputable section
open Set Filter
open scoped ContDiff

/-- Every prescribed test occurs exactly in all sufficiently late
Galerkin spaces, even when the sequence of tests has dependencies. -/
theorem exists_trialSpaces {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (v : ℕ → E → ι → ℝ)
    (hvs : ∀ n i, ContDiff ℝ ∞ (fun x => v n x i)) (hvK : ∀ n x, x ∉ K → v n x = 0) :
    ∃ (d : ℕ → ℕ) (B : ∀ n, GalerkinBasis E ι (Fin (d n))),
      (∀ n k x, x ∉ K → (B n).basis k x = 0) ∧
        ∀ m, ∀ᶠ n in atTop, ∃ b, (B n).synth b = v m := by
  classical
  let S : Submodule ℝ (E → ι → ℝ) :=
    { carrier := {u | (∀ i, ContDiff ℝ ∞ (fun x => u x i)) ∧ (∀ x ∉ K, u x = 0)}
      zero_mem' := ⟨fun _ => contDiff_const, fun _ _ => rfl⟩
      add_mem' := fun hu hw => ⟨fun i => (hu.1 i).add (hw.1 i), fun x hx => by
        change _ + _ = (0 : ι → ℝ)
        rw [hu.2 x hx,hw.2 x hx,add_zero]⟩
      smul_mem' := fun a u hu => ⟨fun i => (hu.1 i).const_smul a, fun x hx => by
        change a • u x = 0
        rw [hu.2 x hx,smul_zero]⟩ }
  let tests (n : ℕ) := (Finset.range (n+1)).image v
  let P (n : ℕ) := Submodule.span ℝ (tests n : Set (E → ι → ℝ))
  have hP (n : ℕ) : P n ≤ S := by
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨hvs m,hvK m⟩
  let (n : ℕ) : FiniteDimensional ℝ (P n) := FiniteDimensional.span_finset ℝ (tests n)
  let d (n : ℕ) := Module.finrank ℝ (P n)
  let e (n : ℕ) : Module.Basis (Fin (d n)) ℝ (P n) := Module.finBasis ℝ (P n)
  let B (n : ℕ) : GalerkinBasis E ι (Fin (d n)) :=
    { basis := fun k => ↑(e n k)
      smooth := fun k => (hP n (e n k).2).1
      compact := fun k i => by
        apply hK.of_isClosed_subset (isClosed_tsupport _)
        apply closure_minimal _ hK.isClosed
        intro x hx
        by_contra hn
        exact hx (congrFun ((hP n (e n k).2).2 x hn) i)
      independent := (e n).linearIndependent.map' (P n).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective) }
  refine ⟨d,B,fun n k => (hP n (e n k).2).2,fun m => ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have hm : v m ∈ P n := Submodule.subset_span
    (Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),rfl⟩)
  let q : P n := ⟨v m,hm⟩
  refine ⟨fun k => (e n).repr q k,?_⟩
  have he := congrArg (P n).subtype ((e n).sum_repr q)
  simp only [map_sum,map_smul] at he
  exact he

end
end ExtremalKerr.GalerkinBasis
