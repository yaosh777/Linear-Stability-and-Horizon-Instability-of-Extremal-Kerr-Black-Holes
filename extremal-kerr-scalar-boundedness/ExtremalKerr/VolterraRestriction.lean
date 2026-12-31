import ExtremalKerr.VolterraParameter

/-! Consistency of the normalized Volterra solution under an increase of the cutoff. -/

namespace ExtremalKerr.Radial.Endpoint
noncomputable section
open Complex Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {r s : ℝ} {b c lam : ℂ}

def regionInclusion (hrs : r ≤ s) : C(region s,region r) :=
  ⟨fun z => ⟨z.val,z.property.1,hrs.trans z.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩

def restrictAmplitude (hrs : r ≤ s) (f : Amplitude r) : Amplitude s :=
  f.compContinuous (regionInclusion hrs)

theorem restrict_tail (hrs : r ≤ s) (f : Amplitude r) (z : region s) :
    tail b c lam (restrictAmplitude hrs f) z = tail b c lam f (regionInclusion hrs z) := by
  unfold tail
  apply integral_congr_ae
  exact Eventually.of_forall fun t => rfl

theorem solutionIntegral_from_zero (hs : 1 ≤ s) (hb : -1 ≤ b.im) (f : Amplitude s) (z : region s) :
    solutionIntegral b c lam f z = ∫ t in Ioi (0:ℝ), tail b c lam f (outward z t) := by
  rw [integral_tail hs hb]
  have ht := translated_Ioi (fun t => tail b c lam f (outward z t)) s (-s)
  rw [add_neg_cancel] at ht
  rw [← ht]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [inner, outward, sub_eq_add_neg]

theorem restrict_solutionIntegral (hr : 1 ≤ r) (hrs : r ≤ s) (hb : -1 ≤ b.im)
    (f : Amplitude r) (z : region s) :
    solutionIntegral b c lam (restrictAmplitude hrs f) z =
      solutionIntegral b c lam f (regionInclusion hrs z) := by
  rw [solutionIntegral_from_zero (hr.trans hrs) hb,solutionIntegral_from_zero hr hb]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => restrict_tail hrs f (outward z t)

theorem restrict_fixed (hr : 1 ≤ r) (hrs : r ≤ s) (hb : -1 ≤ b.im)
    {f : Amplitude r} (hf : ∀ z, f z = 1-solutionIntegral b c lam f z) (z : region s) :
    restrictAmplitude hrs f z = 1-solutionIntegral b c lam (restrictAmplitude hrs f) z := by
  rw [restrict_solutionIntegral hr hrs hb]
  exact hf (regionInclusion hrs z)

theorem restrict_extended_eq {f : Amplitude r} (hrs : r ≤ s) {w : ℂ} (hw : w ∈ openRegion s) :
    extended (restrictAmplitude hrs f) =ᶠ[𝓝 w] extended f := by
  filter_upwards [(openRegion_open s).mem_nhds hw] with v hv
  have hv' : v ∈ region s := openRegion_subset s hv
  have hv₂ : v ∈ region r := ⟨hv'.1,hrs.trans hv'.2⟩
  rw [extended,dite_eq_left hv',extended,dite_eq_left hv₂]
  rfl

end
end ExtremalKerr.Radial.Endpoint
