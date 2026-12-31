import ExtremalKerr.SphereEmbedding
import ExtremalKerr.SmoothJet

/-! # Construction of all frame derivatives from an ambient smooth function -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

open scoped ContDiff

namespace Smooth

def pull (f : Smooth Ambient) : Smooth Event :=
  ⟨fun x => f.val (embed x),f.property.comp embed_smooth⟩

def angular (f : Smooth Ambient) : Smooth Event :=
  ⟨fun x => fderiv ℝ f.val (embed x) (unitA x),
    ((deriv_smooth f).comp embed_smooth).clm_apply unitA_smooth⟩

def act (f : Smooth Ambient) (i : Dir) : Smooth Ambient :=
  ⟨fun y => fderiv ℝ f.val y (vector i y),
    (deriv_smooth f).clm_apply (vector_smooth i)⟩

def profile (f : Smooth Ambient) := f.pull.pack f.angular

theorem tangents (f : Smooth Ambient) (x : Event) :
    (f.pull.atVec eT).val x = fderiv ℝ f.val (embed x) (vector .T (embed x)) ∧
    (f.pull.atVec eR).val x = fderiv ℝ f.val (embed x) (vector .R (embed x)) ∧
    (f.pull.atVec eD).val x = fderiv ℝ f.val (embed x) (unitD x) ∧
    (f.pull.atVec eA).val x = fderiv ℝ f.val (embed x) (vector .Z (embed x)) := by
  have hg := f.gradient (embed x)
  have hp := f.pull.jet x
  exact ⟨hp.t.unique (hg.comp_hasDerivAt _ (embed_time x)),
    hp.r.unique (hg.comp_hasDerivAt _ (embed_radial x)),
    hp.d.unique (hg.comp_hasDerivAt _ (embed_polar x)),
    hp.a.unique (hg.comp_hasDerivAt _ (embed_axial x))⟩

theorem unscale (f : Smooth Ambient) (x : Event) :
    (f.pull.atVec eA).val x = sin x.2.2.1 * f.angular.val x := by
  rw [(f.tangents x).2.2.2,vector_z,map_smul]
  rfl

theorem action_pull (f : Smooth Ambient) (i : Dir) (x : Event)
    (hx : x.2.2.1 ∈ Ioo 0 π) :
    (f.act i).pull.val x = applied i f.profile x := by
  have hn := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  obtain ⟨ht,hr,hd,ha⟩ := f.tangents x
  change fderiv ℝ f.val (embed x) (vector i (embed x)) =
    action i x.2.2.1 x.2.2.2 ((f.pull.atVec eT).val x) ((f.pull.atVec eR).val x)
      ((f.pull.atVec eD).val x) ((f.pull.atVec eA).val x)
  rw [ht,hr,hd,ha]
  cases i
  · rfl
  · rfl
  · rw [vector_x,action,vector_z,map_sub,map_smul,map_smul,map_smul]
    simp only [smul_eq_mul]
    field_simp
  · rw [vector_y,action,vector_z,map_add,map_smul,map_smul,map_smul]
    simp only [smul_eq_mul]
    field_simp
  · rfl

def iterate (f : Smooth Ambient) : Word → Smooth Ambient
  | [] => f
  | i::l => (iterate f l).act i

def fields (f : Smooth Ambient) (l : Word) := (f.iterate l).profile

theorem tower (M : ℝ) (f : Smooth Ambient) : Tower M f.fields := by
  constructor
  · intro l t _ r _ θ hθ a
    exact packed_jet _ _ (f.iterate l).unscale t r θ a hθ
  · intro l x _
    exact packed_angular (f.iterate l).pull (f.iterate l).angular x
  · intro i l x hx
    exact (f.iterate l).action_pull i x hx.2.2.1

end Smooth

end
end ExtremalKerr.Chart.Energy.Frame
