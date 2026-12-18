import ExtremalKerr.TimePrimitive
import ExtremalKerr.Stationary

/-!
# The Laplace-transformed equation using a single temporal flux

Only the six spatial derivatives appearing in the stationary operator
are needed, together with the undifferentiated field. In particular
there are no moment assumptions on the time derivatives.
-/

namespace ExtremalKerr.Chart
noncomputable section
open Real Set Filter Topology MeasureTheory

def spatialPart (M : ℝ) (f : Function4) : Function4 := fun t r θ a =>
  (delta M r : ℂ)*R (R f) t r θ a + 2*((r:ℂ)-M)*R f t r θ a +
  2*M*R (P f) t r θ a + D (D f) t r θ a +
  ((cos θ / sin θ : ℝ):ℂ)*D f t r θ a + P (P f) t r θ a / (sin θ:ℂ)^2

def transport (M : ℝ) (f : Function4) : Function4 := fun t r θ a =>
  4*M*r*R f t r θ a + 2*M*f t r θ a

def momentum (M : ℝ) (f : Function4) (r θ a t : ℝ) :=
  -(timeCoeff M r θ:ℂ)*T f t r θ a + transport M f t r θ a

def momentumRate (M : ℝ) (f : Function4) (r θ a t : ℝ) :=
  wave M f t r θ a - spatialPart M f t r θ a

structure SpatialMoments (s : ℝ) (f : Function4) (r θ a : ℝ) : Prop where
  value : HasMoment s (atSpace f r θ a) (transformed s f 0 r θ a)
  radial : HasMoment s (atSpace (R f) r θ a) (R (transformed s f) 0 r θ a)
  polar : HasMoment s (atSpace (D f) r θ a) (D (transformed s f) 0 r θ a)
  rr : HasMoment s (atSpace (R (R f)) r θ a) (R (R (transformed s f)) 0 r θ a)
  rp : HasMoment s (atSpace (R (P f)) r θ a) (R (P (transformed s f)) 0 r θ a)
  dd : HasMoment s (atSpace (D (D f)) r θ a) (D (D (transformed s f)) 0 r θ a)
  pp : HasMoment s (atSpace (P (P f)) r θ a) (P (P (transformed s f)) 0 r θ a)

variable {M s r θ a k : ℝ} {f : Function4} {χ : ℝ → ℂ}

theorem SpatialMoments.spatial (h : SpatialMoments s f r θ a) (M : ℝ) :
    HasMoment s (atSpace (spatialPart M f) r θ a) (spatialPart M (transformed s f) 0 r θ a) := by
  have h₁ := (h.rr.mulLeft (delta M r : ℂ)).add (h.radial.mulLeft (2*((r:ℂ)-M)))
  have h₂ := (h₁.add (h.rp.mulLeft (2*(M:ℂ)))).add h.dd
  exact (h₂.add (h.polar.mulLeft ((cos θ / sin θ : ℝ):ℂ))).add (h.pp.divRight ((sin θ:ℂ)^2))

theorem SpatialMoments.first_order (h : SpatialMoments s f r θ a) (M : ℝ) :
    HasMoment s (atSpace (transport M f) r θ a) (transport M (transformed s f) 0 r θ a) :=
  (h.radial.mulLeft (4*(M:ℂ)*r)).add (h.value.mulLeft (2*(M:ℂ)))

theorem momentum_deriv (h : timeDiff f) (h₂ : timeDiff (T f)) (hm : timeDiff (R f))
    (M r θ a t : ℝ) : HasDerivAt (momentum M f r θ a) (momentumRate M f r θ a t) t := by
  have h₁ := (h₂ t r θ a).hasDerivAt.const_mul (-(timeCoeff M r θ:ℂ))
  have h₃ := ((hm t r θ a).hasDerivAt.const_mul (4*(M:ℂ)*r)).add
    ((h t r θ a).hasDerivAt.const_mul (2*(M:ℂ)))
  convert h₁.add h₃ using 1
  · rfl
  unfold momentumRate wave spatialPart
  change _ = -(timeCoeff M r θ:ℂ) * T (T f) t r θ a +
    (4*M*r*T (R f) t r θ a + 2*M*T f t r θ a)
  ring

theorem cut_time (h : timeDiff f) (h₂ : timeDiff (T f)) (hm : timeDiff (R f))
    (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ (deriv χ)) :
    timeDiff (cut χ f) ∧ timeDiff (T (cut χ f)) ∧ timeDiff (R (cut χ f)) := by
  refine ⟨fun t r θ a => (hχ t).mul (h t r θ a),?_,?_⟩
  · intro t r θ a
    simp only [cut_T hχ h]
    exact ((hχ' t).mul (h t r θ a)).add ((hχ t).mul (h₂ t r θ a))
  · rw [cut_R]
    exact fun t r θ a => (hχ t).mul (hm t r θ a)

theorem momentum_past (hz : ∀ t, t ≤ 0 → χ t = 0)
    (h : timeDiff (cut χ f)) (h₂ : timeDiff (T (cut χ f))) (hm : timeDiff (R (cut χ f)))
    (M r θ a : ℝ) : ∀ t, t ≤ 0 → momentum M (cut χ f) r θ a t = 0 := by
  have hc := continuous_iff_continuousAt.mpr
    (fun t => (momentum_deriv h h₂ hm M r θ a t).continuousAt)
  have he : EqOn (momentum M (cut χ f) r θ a) (fun _ => 0) (Iio 0) := by
    intro t ht
    have hs : (fun x => cut χ f x r θ a) =ᶠ[𝓝 t] (fun _ => (0:ℂ)) := by
      filter_upwards [Iio_mem_nhds (show t < 0 from ht)] with x hx
      rw [cut,hz x (le_of_lt hx),zero_mul]
    have ht' : T (cut χ f) t r θ a = 0 :=
      ((hasDerivAt_const t 0).congr_of_eventuallyEq hs).deriv
    simp [momentum,transport,ht',cut_R,cut,hz t (le_of_lt ht)]
  intro t ht
  exact he.closure hc continuous_const (by rwa [closure_Iio] : t ∈ _)

theorem SpatialMoments.rate_int (h : SpatialMoments s f r θ a)
    (hw : Integrable (damp s (atSpace (wave M f) r θ a))) :
    Integrable (damp s (momentumRate M f r θ a)) :=
  ((hasMoment_of_integrable hw).sub (h.spatial M)).integrable

theorem SpatialMoments.transformed_equation (h : SpatialMoments s f r θ a)
    (hl : SpatialMoments k f r θ a) (hk : 0 ≤ k) (hs : k < s)
    (hd : timeDiff f) (h₂ : timeDiff (T f)) (hm : timeDiff (R f))
    (hz : ∀ t, t ≤ 0 → momentum M f r θ a t = 0)
    (hw : Integrable (damp s (atSpace (wave M f) r θ a)))
    (hw' : Integrable (damp k (atSpace (wave M f) r θ a))) :
    HasMoment s (atSpace (wave M f) r θ a) (stationary M s (transformed s f) r θ a) := by
  have ht := temporal_flux_transform (f' := atSpace (T f) r θ a)
    (-(timeCoeff M r θ:ℂ)) h.value (h.first_order M) (fun t => (hd t r θ a).hasDerivAt)
    (momentum_deriv hd h₂ hm M r θ a) hz hk hs (hl.rate_int hw') (h.rate_int hw)
  have hf := ht.add (h.spatial M)
  have he : (fun t => momentumRate M f r θ a t + atSpace (spatialPart M f) r θ a t) =
      atSpace (wave M f) r θ a := by
    funext t
    simp only [momentumRate,atSpace,sub_add_cancel]
  rw [he] at hf
  convert hf using 1
  unfold stationary transport spatialPart
  ring

end
end ExtremalKerr.Chart

