import Mathlib.Tactic.FinCases
import ExtremalKerr.SourceTrace
import ExtremalKerr.ComplexSphere

/-! # Construction of all seven source components -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

attribute [local instance] positivePeriod

variable {M : ℝ} {U V : Fields} {F : ExtremalKerr.Field}

theorem Pair.components {f : Function4} (hf : Pair M U V f) (h : SmoothPair M U V)
    (i : Fin 7) : Pair M U V (Chart.components f i) := by
  fin_cases i
  · exact hf
  · exact hf.time h
  · exact hf.radial h
  · exact (hf.time h).time h
  · exact (hf.radial h).time h
  · exact (hf.radial h).radial h
  · exact hf.sphere h

theorem construct_source (h : Classical M F (U []) (V [])) (hu : Tower M U)
    (hv : Tower M V) : ∃ J, SourceComponents M timeCutoff F J := by
  obtain ⟨hp,hq⟩ := h.periodic
  have hs : SmoothPair M U V :=
    ⟨hu,hv,fun x hx => hp _ hx.1 _ hx.2.1 _ hx.2.2.1 _,
      fun x hx => hq _ hx.1 _ hx.2.1 _ hx.2.2.1 _⟩
  have hf : Pair M U V (lift F) := by
    refine ⟨_,_,.left [],.right [],fun x hx => ?_⟩
    exact h.values _ (show 0 < x.1 from hx.1).le _ (show M < x.2.1 from hx.2.1).le _
      (Ioo_subset_Icc_self hx.2.2.1) _
  have he (i : Fin 7) := (((hf.source hs).components hs i).extension hs)
  choose J hj eh using he
  exact ⟨J,hj,eh⟩

end
end ExtremalKerr.Chart.Energy.Frame
