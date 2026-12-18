import Mathlib.Tactic.FinCases
import ExtremalKerr.CanonicalSwitch

/-! # Support of every component of the commutator source -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set

open Filter Topology
attribute [local instance] positivePeriod

abbrev BasePoint := ℝ × ℝ × ℝ

def ZeroOn (S : Set BasePoint) (f : Function4) :=
  ∀ x ∈ S, ∀ a, f x.1 x.2.1 x.2.2 a = 0

variable {S : Set BasePoint} {f : Function4} {M R₀ : ℝ}

theorem ZeroOn.along (h : ZeroOn S f) (ho : IsOpen S) (c : ℝ → BasePoint)
    (hc : Continuous c) {y : ℝ} (hy : c y ∈ S) (a : ℝ) :
    (fun s => f (c s).1 (c s).2.1 (c s).2.2 a) =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [hc.continuousAt (ho.mem_nhds hy)] with s hs using h (c s) hs a

theorem ZeroOn.time (h : ZeroOn S f) (ho : IsOpen S) : ZeroOn S (Chart.T f) := by
  intro x hx a
  unfold Chart.T
  have he := h.along ho (fun y => (y,x.2)) (by fun_prop) (y := x.1) hx a
  exact ((hasDerivAt_const x.1 (0:ℂ)).congr_of_eventuallyEq he).deriv

theorem ZeroOn.radial (h : ZeroOn S f) (ho : IsOpen S) : ZeroOn S (Chart.R f) := by
  intro x hx a
  unfold Chart.R
  have he := h.along ho (fun y => (x.1,y,x.2.2)) (by fun_prop) (y := x.2.1) hx a
  exact ((hasDerivAt_const x.2.1 (0:ℂ)).congr_of_eventuallyEq he).deriv

theorem ZeroOn.polar (h : ZeroOn S f) (ho : IsOpen S) : ZeroOn S (D f) := by
  intro x hx a
  unfold D
  have he := h.along ho (fun y => (x.1,x.2.1,y)) (by fun_prop) (y := x.2.2) hx a
  exact ((hasDerivAt_const x.2.2 (0:ℂ)).congr_of_eventuallyEq he).deriv

theorem ZeroOn.azimuth (h : ZeroOn S f) : ZeroOn S (P f) := by
  intro x hx a
  unfold P
  exact ((hasDerivAt_const a (0:ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall (h x hx))).deriv

theorem ZeroOn.components (h : ZeroOn S f) (ho : IsOpen S) (i : Fin 7) :
    ZeroOn S (Chart.components f i) := by
  fin_cases i
  · exact h
  · exact h.time ho
  · exact h.radial ho
  · exact (h.time ho).time ho
  · exact (h.radial ho).time ho
  · exact (h.radial ho).radial ho
  · intro x hx a
    change spherical f x.1 x.2.1 x.2.2 a = 0
    rw [spherical,((h.polar ho).polar ho) x hx a,(h.polar ho) x hx a,
      h.azimuth.azimuth x hx a]
    simp

def outside (R₀ : ℝ) : Set BasePoint :=
  {x | x.1 < 1 ∨ 2 < x.1 ∨ R₀+128*x.1 < x.2.1}

theorem outside_open (R₀ : ℝ) : IsOpen (outside R₀) := by
  have ha : IsOpen {x : BasePoint | x.1 < 1} := isOpen_lt continuous_fst continuous_const
  have hb : IsOpen {x : BasePoint | 2 < x.1} := isOpen_lt continuous_const continuous_fst
  have hc : IsOpen {x : BasePoint | R₀+128*x.1 < x.2.1} := isOpen_lt (by fun_prop) (by fun_prop)
  exact ha.union (hb.union hc)

def positiveChart (M : ℝ) : Set BasePoint := Ioi 0 ×ˢ Ioi M ×ˢ Ioo 0 π

theorem chart_open (M : ℝ) : IsOpen (positiveChart M) :=
  isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioo)

variable {F : ExtremalKerr.Field} {f₀ f₁ : Datum} {J : Fin 7 → ExtremalKerr.Field}

theorem source_support (hc : CauchySolution M f₀ f₁ F)
    (hM : 0 < M) (hs : Localized M R₀ f₀ f₁) :
    ZeroOn (outside R₀ ∩ positiveChart M) (source M timeCutoff (lift F)) := by
  let S : Set BasePoint := {y | R₀+128*y.1 < y.2.1} ∩ positiveChart M
  have ho : IsOpen S := IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop)) (chart_open M)
  have hf : ZeroOn S (lift F) := by
    intro x hx a
    have ht : 0 < x.1 := hx.2.1
    rw [lift,hc.front hM hs ht.le hx.2.2.1 hx.1 (Ioo_subset_Icc_self hx.2.2.2)]
    rfl
  intro x hx a
  rcases hx.1 with h₁|h₂|h₃
  · apply source_cut_constant (c := 0)
    filter_upwards [Iio_mem_nhds h₁] with t ht
    simp [timeCutoff,ramp_off (show t < 1 from ht).le]
  · apply source_cut_constant (c := 1)
    filter_upwards [Ioi_mem_nhds h₂] with t ht
    simp [timeCutoff,ramp_on (show 2 < t from ht).le]
  · have hi : x ∈ S := ⟨h₃,hx.2⟩
    exact source_field_zero
      (hf.along ho (fun y => (y,x.2)) (by fun_prop) (y := x.1) hi a)
      (hf.along ho (fun y => (x.1,y,x.2.2)) (by fun_prop) (y := x.2.1) hi a)

theorem component_support (hc : CauchySolution M f₀ f₁ F) (hM : 0 < M)
    (hs : Localized M R₀ f₀ f₁) (hj : SourceComponents M timeCutoff F J)
    (i : Fin 7) {t r θ : ℝ} (ht : 0 ≤ t) (hr : M ≤ r) (hθ : θ ∈ Icc 0 π)
    (hn : J i t r θ ≠ 0) : t ∈ Icc 1 2 ∧ r ≤ R₀+128*t := by
  have ho := (outside_open R₀).inter (chart_open M)
  have he := (source_support hc hM hs).components ho i
  have hz : EqOn (fun y : BasePoint => J i y.1 y.2.1 y.2.2) (fun _ => 0)
      (outside R₀ ∩ positiveChart M) := by
    intro y hy
    ext1 u
    induction u using QuotientAddGroup.induction_on with
    | _ a =>
      change lift (J i) y.1 y.2.1 y.2.2 a = 0
      rw [hj.values i _ _ _ _ hy.2.1 hy.2.2.1 hy.2.2.2,he y hy a]
  have hp : (t,r,θ) ∈ closure (positiveChart M) := by
    rw [positiveChart,closure_prod_eq,closure_prod_eq,closure_Ioi,closure_Ioi,
      closure_Ioo Real.pi_pos.ne]
    exact ⟨ht,hr,hθ⟩
  have hx : (t,r,θ) ∉ outside R₀ := fun h =>
    hn (hz.closure (hj.continuous i) continuous_const ((outside_open R₀).inter_closure ⟨h,hp⟩))
  change ¬ (t < 1 ∨ 2 < t ∨ R₀+128*t < r) at hx
  exact ⟨⟨le_of_not_gt (fun h => hx (.inl h)),le_of_not_gt (fun h => hx (.inr (.inl h)))⟩,
    le_of_not_gt (fun h => hx (.inr (.inr h)))⟩

end
end ExtremalKerr.Chart.Energy.Frame
