import ExtremalKerr.SpatialTransform
import ExtremalKerr.Wave

/-!
# The stationary equation at a positive Laplace parameter

The physical field is the switched field on all times. We work on
the open polar chart and away from r=M. All radial and angular derivatives
of the transform are taken after integration in time.
-/

namespace ExtremalKerr.Chart
noncomputable section
open MeasureTheory Real Set Topology Filter

def atSpace (f : Function4) (r θ a : ℝ) (t : ℝ) := f t r θ a

/-- Constant extension in the time slot allows the same spatial operators
to be used before and after transformation. -/
def transformed (s : ℝ) (f : Function4) : Function4 :=
  fun _ r θ a => moment s (atSpace f r θ a)

def stationary (M s : ℝ) (f : Function4) (r θ a : ℝ) : ℂ :=
  -(timeCoeff M r θ : ℂ) * ((s:ℂ) * (s * f 0 r θ a)) +
    4*M*r*((s:ℂ) * R f 0 r θ a) + 2*M*((s:ℂ)*f 0 r θ a) +
    (delta M r : ℂ)*R (R f) 0 r θ a + 2*((r:ℂ)-M)*R f 0 r θ a +
    2*M*R (P f) 0 r θ a + D (D f) 0 r θ a +
    ((cos θ / sin θ : ℝ):ℂ)*D f 0 r θ a + P (P f) 0 r θ a / (sin θ : ℂ)^2

structure SpatialControl (s : ℝ) (f : Function4) (r θ a : ℝ) : Prop where
  radial : ControlledDerivative s r (fun x => atSpace f x θ a) (fun x => atSpace (R f) x θ a)
  polar : ControlledDerivative s θ (fun x => atSpace f r x a) (fun x => atSpace (D f) r x a)
  azimuth : ControlledDerivative s a (fun x => atSpace f r θ x) (fun x => atSpace (P f) r θ x)

structure Transformable (M s : ℝ) (f : Function4) : Prop where
  first : timeDiff f
  second : timeDiff (T f)
  mixed : timeDiff (R f)
  time_int : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
    Integrable (damp s (atSpace f r θ a)) ∧ Integrable (damp s (atSpace (T f) r θ a)) ∧
    Integrable (damp s (atSpace (T (T f)) r θ a)) ∧
    Integrable (damp s (atSpace (T (R f)) r θ a))
  spatial : ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
    SpatialControl s f r θ a ∧ SpatialControl s (R f) r θ a ∧
    SpatialControl s (D f) r θ a ∧ SpatialControl s (P f) r θ a

variable {s M r θ a : ℝ} {f : Function4}

theorem SpatialControl.R_moment (h : SpatialControl s f r θ a)
    (hi : Integrable (damp s (atSpace f r θ a))) :
    HasMoment s (atSpace (R f) r θ a) (R (transformed s f) 0 r θ a) := by
  have he := h.radial.transform hi
  exact ⟨he.1,he.2.deriv.symm⟩

theorem SpatialControl.P_moment (h : SpatialControl s f r θ a)
    (hi : Integrable (damp s (atSpace f r θ a))) :
    HasMoment s (atSpace (P f) r θ a) (P (transformed s f) 0 r θ a) := by
  have he := h.azimuth.transform hi
  exact ⟨he.1,he.2.deriv.symm⟩

theorem SpatialControl.D_moment (h : SpatialControl s f r θ a)
    (hi : Integrable (damp s (atSpace f r θ a))) :
    HasMoment s (atSpace (D f) r θ a) (D (transformed s f) 0 r θ a) := by
  have he := h.polar.transform hi
  exact ⟨he.1,he.2.deriv.symm⟩

theorem Transformable.wave_moment (h : Transformable M s f)
    (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    HasMoment s (atSpace (wave M f) r θ a)
      (stationary M s (transformed s f) r θ a) := by
  obtain ⟨hi,hit,hitt,hitr⟩ := h.time_int r hr θ hθ a
  obtain ⟨h0,hr1,hd1,hp1⟩ := h.spatial r hr θ hθ a
  have ht := (hasMoment_of_integrable hi).time_deriv hit (fun t => (h.first t r θ a).hasDerivAt)
  have htt := ht.time_deriv hitt (fun t => (h.second t r θ a).hasDerivAt)
  have hR := h0.R_moment hi
  have hD := h0.D_moment hi
  have hP := h0.P_moment hi
  have htr := hR.time_deriv hitr (fun t => (h.mixed t r θ a).hasDerivAt)
  have hrr := hr1.R_moment hR.integrable
  have hdd := hd1.D_moment hD.integrable
  have hpp := hp1.P_moment hP.integrable
  have hrp := hp1.R_moment hP.integrable
  have er : (fun y => transformed s (R f) 0 y θ a) =ᶠ[𝓝 r]
      (fun y => R (transformed s f) 0 y θ a) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact ((h.spatial y hy θ hθ a).1.R_moment (h.time_int y hy θ hθ a).1).value
  have ed : (fun y => transformed s (D f) 0 r y a) =ᶠ[𝓝 θ]
      (fun y => D (transformed s f) 0 r y a) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy
    exact ((h.spatial r hr y hy a).1.D_moment (h.time_int r hr y hy a).1).value
  have ep : (fun y => transformed s (P f) 0 r θ y) =ᶠ[𝓝 a]
      (fun y => P (transformed s f) 0 r θ y) := by
    exact Eventually.of_forall fun y =>
      ((h.spatial r hr θ hθ y).1.P_moment (h.time_int r hr θ hθ y).1).value
  have erp : (fun y => transformed s (P f) 0 y θ a) =ᶠ[𝓝 r]
      (fun y => P (transformed s f) 0 y θ a) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact ((h.spatial y hy θ hθ a).1.P_moment (h.time_int y hy θ hθ a).1).value
  have rr : R (transformed s (R f)) 0 r θ a = R (R (transformed s f)) 0 r θ a :=
    er.deriv_eq
  have dd : D (transformed s (D f)) 0 r θ a = D (D (transformed s f)) 0 r θ a :=
    ed.deriv_eq
  have pp : P (transformed s (P f)) 0 r θ a = P (P (transformed s f)) 0 r θ a :=
    ep.deriv_eq
  have rp : R (transformed s (P f)) 0 r θ a = R (P (transformed s f)) 0 r θ a :=
    erp.deriv_eq
  rw [rr] at hrr
  rw [dd] at hdd
  rw [pp] at hpp
  rw [rp] at hrp
  have h1 := (htt.mulLeft (-(timeCoeff M r θ : ℂ))).add (htr.mulLeft (4*(M:ℂ)*r))
  have h2 := (h1.add (ht.mulLeft (2*(M:ℂ)))).add (hrr.mulLeft (delta M r : ℂ))
  have h3 := (h2.add (hR.mulLeft (2*((r:ℂ)-M)))).add (hrp.mulLeft (2*(M:ℂ)))
  have h4 := (h3.add hdd).add (hD.mulLeft ((cos θ / sin θ : ℝ) : ℂ))
  exact h4.add (hpp.divRight ((sin θ:ℂ)^2))

end
end ExtremalKerr.Chart

