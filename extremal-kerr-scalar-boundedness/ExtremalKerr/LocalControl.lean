import ExtremalKerr.AngularControl
import ExtremalKerr.SystemGrowth

/-! # Verification of the local comparisons by fifth-order energies -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

variable {M : ℝ} {U : Fields} {n : ℕ}

theorem Represented.controls {f : C(Event,ℝ)} (hf : Represented M U n f)
    (h : Tower M U) (hM : 0 < M) (hc : Circular M (val U [])) :
    System.Controls (family U (n+4)) M f := by
  obtain ⟨g,hg,he⟩ := hf
  obtain ⟨d,hd,df⟩ := hg.differentiate h .radial
  obtain ⟨K,hK,hk⟩ := hd.angular h hM hc
  refine ⟨K,⟨d,hd.cont⟩,hK,fun t ht r hr => ⟨?_,hk t ht r hr⟩⟩
  intro θ hθ a
  exact df.congr he (t,r,θ,a) ⟨ht,hr,hθ,mem_univ _⟩

theorem Tower.first (h : Tower M U) :
    Represented M U 0 (U []).v ∧ Represented M U 0 (U []).q ∧
      Represented M U 0 (U []).b := by
  refine ⟨⟨_,.field .R [] (le_refl 0),fun x hx => ?_⟩,
    ⟨_,polar_term U [] (le_refl 0),fun _ hx => h.polar [] hx⟩,
    ⟨_,azimuth_term U [] (le_refl 0),fun _ hx => h.azimuth [] hx⟩⟩
  exact (h.derivative .R [] hx).symm

theorem Tower.second (h : Tower M U) :
    Represented M U 1 (U []).rr ∧ Represented M U 1 (U []).rq ∧
    Represented M U 1 (U []).br ∧ Represented M U 1 (U []).dd ∧
    Represented M U 1 (U []).bp := by
  obtain ⟨hv,hq,hb⟩ := h.first
  exact ⟨hv.diff h (d := .radial) (fun _ hx => (h.local_jet [] hx).vr),
    hq.diff h (d := .radial) (fun _ hx => (h.local_jet [] hx).qr),
    hb.diff h (d := .radial) (fun _ hx => (h.local_jet [] hx).br),
    hq.diff h (d := .polar) (fun _ hx => (h.local_jet [] hx).qθ),
    hb.diff h (d := .axial) (fun _ hx => (h.local_jet [] hx).ba)⟩

end
end ExtremalKerr.Chart.Energy.Frame
