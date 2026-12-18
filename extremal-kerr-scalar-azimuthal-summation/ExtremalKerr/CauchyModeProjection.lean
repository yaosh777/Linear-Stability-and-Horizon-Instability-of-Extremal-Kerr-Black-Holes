import ExtremalKerr.ChartModeProjection
import ExtremalKerr.GeometricReduction

/-! The actual projected spacetime field has the projected geometric
Cauchy data. The construction is smooth in the ambient Cartesian variables. -/

namespace ExtremalKerr
noncomputable section
open Real Set Chart Chart.Energy.Frame
open scoped ContDiff

namespace Chart.Energy.Frame.Smooth

/-- The axial rotation in the two Cartesian coordinates perpendicular to
the axis. The time, radius and axial coordinate are retained. -/
private def rotateAxis (b : ℝ) (y : Ambient) : Ambient :=
  (y.1,y.2.1,cos b*y.2.2.1-sin b*y.2.2.2.1,
    sin b*y.2.2.1+cos b*y.2.2.2.1,y.2.2.2.2)

private theorem rotateAxis_smooth :
    ContDiff ℝ ∞ (fun p : Ambient × ℝ => rotateAxis p.2 p.1) := by
  unfold rotateAxis
  fun_prop

private theorem rotateAxis_embed (b t r θ a : ℝ) :
    rotateAxis b (embed (t,r,θ,a)) = embed (t,r,θ,b+a) := by
  simp only [rotateAxis,embed,Prod.mk.injEq,true_and,and_true,cos_add,sin_add]
  constructor <;> ring

private theorem combine_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun y => combine (u y) (v y)) := by
  unfold combine
  exact (Complex.ofRealCLM.contDiff.comp hu).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hv))

private def ambientMode (m : ℤ) (u v : Smooth Ambient) (y : Ambient) : ℂ :=
  chartMode m (fun b => combine (u.val (rotateAxis b y)) (v.val (rotateAxis b y)))

private theorem ambientMode_smooth (m : ℤ) (u v : Smooth Ambient) :
    ContDiff ℝ ∞ (ambientMode m u v) :=
  chartMode_smooth_parameter m (combine_smooth
    (u.property.comp rotateAxis_smooth) (v.property.comp rotateAxis_smooth))

/-- Real part of the globally smooth projected ambient scalar. -/
def modeReal (m : ℤ) (u v : Smooth Ambient) : Smooth Ambient :=
  ⟨fun y => (ambientMode m u v y).re,Complex.reCLM.contDiff.comp (ambientMode_smooth m u v)⟩

/-- Imaginary part of the globally smooth projected ambient scalar. -/
def modeImag (m : ℤ) (u v : Smooth Ambient) : Smooth Ambient :=
  ⟨fun y => (ambientMode m u v y).im,Complex.imCLM.contDiff.comp (ambientMode_smooth m u v)⟩

theorem field_lift_smooth (u v : Smooth Ambient) : ContDiff ℝ ∞ (packed (lift (field u v))) :=
  combine_smooth (u.property.comp embed_smooth) (v.property.comp embed_smooth)

theorem lift_field_mode (m : ℤ) (u v : Smooth Ambient) :
    lift (field (modeReal m u v) (modeImag m u v)) = project m (lift (field u v)) := by
  have hc (z : ℂ) : combine z.re z.im = z := by
    rw [combine,mul_comm Complex.I]
    exact Complex.re_add_im z
  funext t r θ a
  simp only [values,modeReal,modeImag,hc,ambientMode,project,rotateAxis_embed]

theorem field_mode (m : ℤ) (u v : Smooth Ambient) (t r θ : ℝ) :
    field (modeReal m u v) (modeImag m u v) t r θ = ringProjection m (field u v t r θ) := by
  ext a
  induction a using QuotientAddGroup.induction_on with
  | _ a =>
    change lift (field (modeReal m u v) (modeImag m u v)) t r θ a = mode (field u v t r θ) m (a : Azimuth)
    rw [lift_field_mode]
    exact chartMode_periodicLift_translate m (field u v t r θ) a

end Chart.Energy.Frame.Smooth

/-- The azimuthal projection applied to the field value or the normal datum. -/
def projectedDatum (m : ℤ) (f : Datum) : Datum :=
  fun r θ => ringProjection m (f r θ)

theorem Localized.projected {M R₀ : ℝ} {f g : Datum} (h : Localized M R₀ f g) (m : ℤ) :
    Localized M R₀ (projectedDatum m f) (projectedDatum m g) := by
  intro r hr hr₀ θ hθ
  obtain ⟨hf,hg⟩ := h r hr hr₀ θ hθ
  simp [projectedDatum,hf,hg]

/-- An actual azimuthal mode solves the scalar equation for the projected
displacement and projected unit-normal derivative. -/
theorem Solves.projected {M : ℝ} {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) (m : ℤ) :
    Solves M (projectedDatum m f) (projectedDatum m g)
      (Smooth.modeReal m u v) (Smooth.modeImag m u v) := by
  constructor
  · intro t r θ a ht hr hθ
    rw [Smooth.lift_field_mode,project_wave m M (Smooth.field_lift_smooth u v)]
    change chartMode m (fun b => wave M (lift (Smooth.field u v)) t r θ (b+a)) = 0
    have he : (fun b => wave M (lift (Smooth.field u v)) t r θ (b+a)) = fun _ => 0 :=
      funext fun b => h.equation t r θ (b+a) ht hr hθ
    rw [he,chartMode_zero]
  · intro r hr θ hθ a
    rw [Smooth.lift_field_mode,project_normal m M (Smooth.field_lift_smooth u v)]
    have hf : (fun b => lift (Smooth.field u v) 0 r θ (b+a)) =
        fun b => periodicLift (f r θ) (b+a) :=
      funext fun b => (h.initial r hr θ hθ (b+a)).1
    have hg : (fun b => normal M (lift (Smooth.field u v)) 0 r θ (b+a)) =
        fun b => periodicLift (g r θ) (b+a) :=
      funext fun b => (h.initial r hr θ hθ (b+a)).2
    constructor
    · change chartMode m (fun b => lift (Smooth.field u v) 0 r θ (b+a)) =
        mode (f r θ) m (a : Azimuth)
      rw [hf,chartMode_periodicLift_translate]
    · change chartMode m (fun b => normal M (lift (Smooth.field u v)) 0 r θ (b+a)) =
        mode (g r θ) m (a : Azimuth)
      rw [hg,chartMode_periodicLift_translate]

end
end ExtremalKerr
