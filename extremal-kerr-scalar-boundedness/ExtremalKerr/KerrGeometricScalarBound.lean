import ExtremalKerr.KerrScalarCauchyExistence
import ExtremalKerr.KerrCauchyModeBound

/-! The scalar boundedness theorem for data on the geometric initial slice. -/

namespace ExtremalKerr
noncomputable section
open Set Chart Chart.Energy.Frame
open scoped BigOperators

/-- Values of the weighted field on the closed future exterior, including the
horizon and both poles. -/
def weightedExteriorValues (M : ℝ) (F : ExtremalKerr.Field) : Set ℝ :=
  {b | ∃ (x : ExtremalKerr.Point M) (a : Azimuth), b = x.r * ‖ringAt F x a‖}

/-- The pointwise estimate bounds a nonempty set and its real supremum. -/
theorem AbsoluteBound.weighted_supremum {M B : ℝ} {F : ExtremalKerr.Field}
    (h : AbsoluteBound M F B) :
    BddAbove (weightedExteriorValues M F) ∧ sSup (weightedExteriorValues M F) ≤ B := by
  let x : ExtremalKerr.Point M := ⟨0, M, 0, le_rfl, le_rfl, le_rfl, Real.pi_pos.le⟩
  have hne : (weightedExteriorValues M F).Nonempty := ⟨_, x, 0, rfl⟩
  have hub : B ∈ upperBounds (weightedExteriorValues M F) := by
    rintro _ ⟨y, a, rfl⟩
    exact h.field_le y a
  exact ⟨⟨B, hub⟩, csSup_le hne hub⟩

/-- A localized smooth datum determines a unique smooth future field on the
closed exterior. The field and its fixed-distance exterior supremum obey
the induced Cauchy Sobolev estimate for every positive radial separation. -/
theorem LocalizedScalarData.uniform_boundedness {M R₀ : ℝ} (hM : 0 < M) (hR : M ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : LocalizedScalarData M R₀,
      ∃ (fRe fIm gRe gIm u v : Smooth Ambient), d.RepresentedBy fRe fIm gRe gIm ∧
        let f : Datum := fun r θ => Smooth.field fRe fIm 0 r θ
        let g : Datum := fun r θ => Smooth.field gRe gIm 0 r θ
        let B := C*inducedCauchySobolevNorm M R₀ hM u v
        Solves M f g u v ∧
        (∀ u' v' : Smooth Ambient, Solves M f g u' v' →
          ∀ {t r θ : ℝ}, 0 ≤ t → M ≤ r → θ ∈ Icc 0 Real.pi →
          Smooth.field u v t r θ = Smooth.field u' v' t r θ) ∧
        AbsoluteBound M (Smooth.field u v) B ∧
        BddAbove (weightedExteriorValues M (Smooth.field u v)) ∧
        sSup (weightedExteriorValues M (Smooth.field u v)) ≤ B ∧
        ∀ δ > 0, BddAbove (exteriorValues M δ (Smooth.field u v)) ∧
          sSup (exteriorValues M δ (Smooth.field u v)) ≤ B/(M+δ) := by
  obtain ⟨C,hC,hBound⟩ := Solves.closed_cauchySobolev_bound hM hR
  refine ⟨C,hC,?_⟩
  intro d
  obtain ⟨fRe,fIm,gRe,gIm,u,v,hRepr,hSol,hLoc⟩ := d.exists_smooth_solution hM
  have hAbs := hBound hSol hLoc
  obtain ⟨hbdd, hsup⟩ := hAbs.weighted_supremum
  refine ⟨fRe,fIm,gRe,gIm,u,v,hRepr,hSol,?_,hAbs,hbdd,hsup,fun _ hδ => hAbs.supremum hM hδ⟩
  intro u' v' h' t r θ ht hr hθ
  exact hSol.unique h' hM ht hr hθ


/-- The smooth Cauchy evolution of every localized geometric datum obeys the
individual mode estimate and the absolutely summable azimuthal bound. -/
theorem LocalizedScalarData.absolute_azimuthal_bounds {M R₀ : ℝ} (hM : 0 < M) (hR : M ≤ R₀) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ d : LocalizedScalarData M R₀,
      ∃ (fRe fIm gRe gIm u v : Smooth Ambient), d.RepresentedBy fRe fIm gRe gIm ∧
        Solves M (fun r θ => Smooth.field fRe fIm 0 r θ)
          (fun r θ => Smooth.field gRe gIm 0 r θ) u v ∧
        (∀ m : ℤ, BddAbove (range (sizeAt (M := M) (Smooth.field u v) m)) ∧
          modeSup M (Smooth.field u v) m ≤ C₁*inducedCauchySobolevNorm M R₀ hM
            (Smooth.modeReal m u v) (Smooth.modeImag m u v)) ∧
        Summable (modeSup M (Smooth.field u v)) ∧
        (∑' m, modeSup M (Smooth.field u v) m) ≤ C₂*inducedCauchySobolevNorm M R₀ hM u v ∧
        C₂*inducedCauchySobolevNorm M R₀ hM u v ≤ C₂*inducedCauchySobolevNorm₄ M R₀ hM u v := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hBound⟩ := Solves.absolute_azimuthal_cauchy_bounds hM hR
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro d
  obtain ⟨fRe,fIm,gRe,gIm,u,v,hRepr,hSol,hLoc⟩ := d.exists_smooth_solution hM
  exact ⟨fRe,fIm,gRe,gIm,u,v,hRepr,hSol,hBound hSol hLoc⟩

end
end ExtremalKerr
