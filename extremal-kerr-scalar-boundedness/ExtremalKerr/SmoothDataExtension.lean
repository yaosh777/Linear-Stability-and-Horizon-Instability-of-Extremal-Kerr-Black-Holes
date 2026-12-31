import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Compactly supported smooth extensions from closed subsets of
finite-dimensional real spaces. -/

namespace ExtremalKerr

open Filter Set
open scoped ContDiff Manifold Topology

/-- A datum that locally agrees with a smooth function near every
point of a closed set, and vanishes off a compact set there, has a
compactly supported smooth extension to the whole space. -/
theorem exists_compact_smooth_extension {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S K : Set E} (hS : IsClosed S) (hK : IsCompact K) (f : S → ℝ)
    (hf : ∀ x : S, ∃ V ∈ 𝓝 (x : E), ∃ g : E → ℝ,
      ContDiffOn ℝ ∞ g V ∧ ∀ y : S, (y : E) ∈ V → g y = f y)
    (hfK : ∀ x : S, (x : E) ∉ K → f x = 0) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ x : S, F x = f x := by
  classical
  let target (x : E) : Set ℝ := if hx : x ∈ S then {f ⟨x,hx⟩} else univ
  have hconv (x : E) : Convex ℝ (target x) := by
    by_cases hx : x ∈ S
    · simpa only [target,dite_eq_left hx] using convex_singleton (f ⟨x,hx⟩)
    · simpa only [target,dite_eq_right hx] using (convex_univ : Convex ℝ (univ : Set ℝ))
  have hloc (x : E) : ∃ V ∈ 𝓝 x, ∃ g : E → ℝ,
      ContDiffOn ℝ ∞ g V ∧ ∀ y ∈ V, g y ∈ target y := by
    by_cases hx : x ∈ S
    · obtain ⟨V,hV,g,hg,he⟩ := hf ⟨x,hx⟩
      refine ⟨V,hV,g,hg,fun y hy => ?_⟩
      by_cases hyS : y ∈ S
      · simpa only [target,dite_eq_left hyS,mem_singleton_iff] using he ⟨y,hyS⟩ hy
      · simp only [target,dite_eq_right hyS,mem_univ]
    · refine ⟨Sᶜ,hS.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,fun y hy => ?_⟩
      simp only [target,dite_eq_right (show y ∉ S from hy),mem_univ]
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ, E)) hconv
    (fun x => by
      obtain ⟨V,hV,g,hg,hmem⟩ := hloc x
      exact ⟨V,hV,g,hg.contMDiffOn,hmem⟩)
  have hrestrict (x : S) : g x = f x := by
    simpa only [target,dite_eq_left x.property,mem_singleton_iff] using hg x
  obtain ⟨L,hL,hKL⟩ := exists_compact_superset hK
  obtain ⟨χ,hχ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hK.isClosed hKL
  refine ⟨fun x => χ x*g x,hχ.mul g.contMDiff.contDiff,?_,?_⟩
  · refine hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hL.isClosed)
    intro x hx
    have hxχ : x ∈ Function.support χ := by
      by_contra hn
      exact hx (mul_eq_zero_of_left (show χ x = 0 from not_ne_iff.mp hn) _)
    rw [hsupp] at hxχ
    exact interior_subset hxχ
  · intro x
    change χ x*g x = f x
    by_cases hx : (x : E) ∈ K
    · rw [(hone x).mp hx,one_mul,hrestrict]
    · rw [hrestrict,hfK x hx,mul_zero]

end ExtremalKerr
