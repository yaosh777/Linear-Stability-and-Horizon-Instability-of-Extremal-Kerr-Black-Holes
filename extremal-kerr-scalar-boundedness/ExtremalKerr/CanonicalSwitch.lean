import ExtremalKerr.PhysicalGrowth
import ExtremalKerr.ProfileTransform

/-!
# The time cutoff and the spatial derivative bounds

Use the smooth transition on [1,2]. Outside the physical strip the
spatial cutoff profiles are extended by projecting the radius and
polar angle to the closed exterior. No derivative of that projection
is ever taken on the boundary.
-/

namespace ExtremalKerr
noncomputable section
open Set Real Filter Topology
open scoped ContDiff

def ramp (t : ℝ) := smoothTransition (t-1)
def timeCutoff (t : ℝ) : ℂ := ramp t

theorem ramp_off {t : ℝ} (ht : t ≤ 1) : ramp t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem ramp_on {t : ℝ} (ht : 2 ≤ t) : ramp t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cutoff_smooth : ContDiff ℝ ∞ timeCutoff := by
  have hr : ContDiff ℝ ∞ ramp := by unfold ramp; fun_prop
  exact Complex.ofRealCLM.contDiff.comp hr

theorem cutoff_first : Differentiable ℝ timeCutoff :=
  (contDiff_infty_iff_deriv.mp cutoff_smooth).1

theorem cutoff_second : Differentiable ℝ (deriv timeCutoff) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp cutoff_smooth).2).1

theorem cutoff_switch : Switch timeCutoff 2 := by
  refine ⟨cutoff_smooth.continuous,?_,?_,?_,?_⟩
  · intro t ht
    rw [timeCutoff,ramp_off (by linarith : t ≤ 1),Complex.ofReal_zero]
  · intro t ht
    rw [timeCutoff,ramp_on ht,Complex.ofReal_one]
  · intro t
    rw [timeCutoff,Complex.norm_real,Real.norm_eq_abs,ramp,abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  · intro t
    rw [timeCutoff,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr (by
      unfold ramp
      constructor <;> linarith [smoothTransition.nonneg (t-1),smoothTransition.le_one (t-1)])

namespace Chart.Energy

def clip (M : ℝ) (p : Point) : Point := (max M p.1,min π (max 0 p.2.1),p.2.2)

@[fun_prop] theorem clip_cont (M : ℝ) : Continuous (clip M) := by unfold clip; fun_prop

theorem clip_id {M : ℝ} {p : Point} (hr : M ≤ p.1) (hθ : p.2.1 ∈ Icc 0 π) : clip M p = p := by
  simp only [clip, max_eq_right hr, max_eq_right hθ.1, min_eq_right hθ.2]

def clipped (M : ℝ) (f : C(Event,ℝ)) (t : ℝ) : C(Point,ℝ) :=
  ⟨fun p => ramp t * f (t,clip M p), by fun_prop⟩

variable {M k t r θ a : ℝ}

theorem InteriorGrowth.envelope {f : C(Event,ℝ)} (h : InteriorGrowth M k f) :
    Envelope k (clipped M f) := by
  obtain ⟨B,hB,hb⟩ := h.closed
  refine ⟨?_,?_,B,hB,?_⟩
  · intro x
    change Continuous (fun t => ramp t * f (t,clip M x))
    unfold ramp
    fun_prop
  · intro t ht x
    change ramp t * f (t,clip M x) = 0
    rw [ramp_off (by linarith : t ≤ 1), zero_mul]
  · intro t ht x
    change |ramp t * f (t,clip M x)| ≤ _
    rw [abs_mul,abs_of_nonneg (show 0 ≤ ramp t from smoothTransition.nonneg _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one (t-1))).trans
    exact hb t ht _ (le_max_left M x.1) _
      ⟨le_min pi_pos.le (le_max_left 0 x.2.1),min_le_left _ _⟩ _

theorem clipped_deriv {f g : C(Event,ℝ)} {c : ℝ → Point} {x : ℝ} {S : Set ℝ}
    (hs : S ∈ 𝓝 x) (hc : ∀ y ∈ S, M ≤ (c y).1 ∧ (c y).2.1 ∈ Icc 0 π)
    (hd : 0 ≤ t → HasDerivAt (fun y => f (t,c y)) (g (t,c x)) x) :
    HasDerivAt (fun y => clipped M f t (c y)) (clipped M g t (c x)) x := by
  change HasDerivAt (fun y => ramp t * f (t,clip M (c y))) (ramp t * g (t,clip M (c x))) x
  rcases le_or_gt 0 t with ht|ht
  · have hx := hc x (mem_of_mem_nhds hs)
    rw [clip_id hx.1 hx.2]
    apply ((hd ht).const_mul (ramp t)).congr_of_eventuallyEq
    filter_upwards [hs] with y hy
    rw [clip_id (hc y hy).1 (hc y hy).2]
  · simp only [ramp_off (by linarith : t ≤ 1),zero_mul]
    exact hasDerivAt_const x (0:ℝ)

def Scalar.switched (U : Scalar) (M t : ℝ) : Profile where
  u := clipped M U.u t
  v := clipped M U.v t
  q := clipped M U.q t
  p := clipped M U.p t
  rr := clipped M U.rr t
  rq := clipped M U.rq t
  rp := clipped M U.rp t
  dd := clipped M U.dd t
  pp := clipped M U.pp t
  b := clipped M U.b t
  br := clipped M U.br t
  bp := clipped M U.bp t

variable {U : Scalar}

theorem Scalar.switched_jet
    (hj : ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.Jet t r θ a)
    (t : ℝ) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) : (U.switched M t).Jet r θ a := by
  constructor
  · exact clipped_deriv (M := M) (f := U.u) (g := U.v) (c := fun y => (y,θ,a))
      (x := r) (t := t) (Ioi_mem_nhds hr)
      (fun _ hy => ⟨le_of_lt hy,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).ur)
  · exact clipped_deriv (M := M) (f := U.u) (g := U.q) (c := fun y => (r,y,a))
      (x := θ) (t := t) (isOpen_Ioo.mem_nhds hθ)
      (fun _ hy => ⟨hr.le,Ioo_subset_Icc_self hy⟩) (fun ht => (hj t ht r hr θ hθ a).uθ)
  · exact clipped_deriv (M := M) (f := U.u) (g := U.p) (c := fun y => (r,θ,y))
      (x := a) (t := t) (S := univ) univ_mem
      (fun _ _ => ⟨hr.le,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).ua)
  · exact clipped_deriv (M := M) (f := U.v) (g := U.rr) (c := fun y => (y,θ,a))
      (x := r) (t := t) (Ioi_mem_nhds hr)
      (fun _ hy => ⟨le_of_lt hy,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).vr)
  · exact clipped_deriv (M := M) (f := U.v) (g := U.rq) (c := fun y => (r,y,a))
      (x := θ) (t := t) (isOpen_Ioo.mem_nhds hθ)
      (fun _ hy => ⟨hr.le,Ioo_subset_Icc_self hy⟩) (fun ht => (hj t ht r hr θ hθ a).vθ)
  · exact clipped_deriv (M := M) (f := U.v) (g := U.rp) (c := fun y => (r,θ,y))
      (x := a) (t := t) (S := univ) univ_mem
      (fun _ _ => ⟨hr.le,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).va)
  · exact clipped_deriv (M := M) (f := U.q) (g := U.rq) (c := fun y => (y,θ,a))
      (x := r) (t := t) (Ioi_mem_nhds hr)
      (fun _ hy => ⟨le_of_lt hy,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).qr)
  · exact clipped_deriv (M := M) (f := U.q) (g := U.dd) (c := fun y => (r,y,a))
      (x := θ) (t := t) (isOpen_Ioo.mem_nhds hθ)
      (fun _ hy => ⟨hr.le,Ioo_subset_Icc_self hy⟩) (fun ht => (hj t ht r hr θ hθ a).qθ)
  · exact clipped_deriv (M := M) (f := U.p) (g := U.rp) (c := fun y => (y,θ,a))
      (x := r) (t := t) (Ioi_mem_nhds hr)
      (fun _ hy => ⟨le_of_lt hy,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).pr)
  · exact clipped_deriv (M := M) (f := U.p) (g := U.pp) (c := fun y => (r,θ,y))
      (x := a) (t := t) (S := univ) univ_mem
      (fun _ _ => ⟨hr.le,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).pa)
  · exact clipped_deriv (M := M) (f := U.b) (g := U.br) (c := fun y => (y,θ,a))
      (x := r) (t := t) (Ioi_mem_nhds hr)
      (fun _ hy => ⟨le_of_lt hy,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).br)
  · exact clipped_deriv (M := M) (f := U.b) (g := U.bp) (c := fun y => (r,θ,y))
      (x := a) (t := t) (S := univ) univ_mem
      (fun _ _ => ⟨hr.le,Ioo_subset_Icc_self hθ⟩) (fun ht => (hj t ht r hr θ hθ a).ba)
  all_goals
    simp only [switched,clipped,ContinuousMap.coe_mk,clip,max_eq_right hr.le,
      max_eq_right hθ.1.le,min_eq_right hθ.2.le]
    rcases le_or_gt 0 t with ht|ht
    · have h := hj t ht r hr θ hθ a
      simp only [h.bval,h.brval,h.bpval,mul_div_assoc]
    · simp only [ramp_off (by linarith : t ≤ 1),zero_mul,zero_div]

theorem Scalar.switched_evolution {R₀ : ℝ} (hM : 0 < M) (h : DerivativeGrowth M k U)
    (hs : SpatialSupport M R₀ U)
    (hj : ∀ t, 0 ≤ t → ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a, U.Jet t r θ a) :
    Evolution M (k+1) (U.switched M) := by
  have hp : InteriorGrowth M k U.p :=
    h.b.unscale (fun t ht r hr θ hθ a => (hj t ht.le r hr θ hθ a).bval)
  have hpr : InteriorGrowth M k U.rp :=
    h.br.unscale (fun t ht r hr θ hθ a => (hj t ht.le r hr θ hθ a).brval)
  have hpp : InteriorGrowth M k U.pp :=
    h.bp.unscale (fun t ht r hr θ hθ a => (hj t ht.le r hr θ hθ a).bpval)
  exact ⟨fun t _ hr _ ht a => switched_jet hj t hr ht a,(field_growth hM h.v hs hj).envelope,
    h.v.increase.envelope,h.q.increase.envelope,hp.increase.envelope,h.rr.increase.envelope,
    h.rq.increase.envelope,hpr.increase.envelope,h.dd.increase.envelope,hpp.increase.envelope,
    h.b.increase.envelope,h.br.increase.envelope,h.bp.increase.envelope⟩

end Chart.Energy
end
end ExtremalKerr

