import ExtremalKerr.ComplexEvolution
import ExtremalKerr.ProfileTransform
import ExtremalKerr.StaticClass
import ExtremalKerr.FluxLaplace

/-!
# Spatial moments from the two real families of jets

The same representation by real profiles is used on a time slice and
after the Laplace transform. The mixed derivative is computed in the
order in which it occurs in the scalar equation.
-/

namespace ExtremalKerr
noncomputable section
open Real Set Filter Topology MeasureTheory
open Chart.Energy
attribute [local instance] positivePeriod

def SwitchedJets (M : ℝ) (χ : ℝ → ℂ) (F : Field) (p : ℂ →L[ℝ] ℝ) : Prop :=
  ∃ (k : ℝ) (U : ℝ → Profile), Evolution M k U ∧
    ∀ t r, M < r → ∀ θ ∈ Icc 0 π, ∀ a,
      (U t).u (r,θ,a) = p (Chart.cut χ (Chart.lift F) t r θ a)

def SpatialEstimates (M : ℝ) (χ : ℝ → ℂ) (F : Field) : Prop :=
  SwitchedJets M χ F Complex.reCLM ∧ SwitchedJets M χ F Complex.imCLM

namespace Chart

structure PairAt (M t : ℝ) (f : Function4) (U V : Profile) : Prop where
  left : ∀ {r θ}, M < r → θ ∈ Ioo 0 π → ∀ a, U.Jet r θ a
  right : ∀ {r θ}, M < r → θ ∈ Ioo 0 π → ∀ a, V.Jet r θ a
  values : ∀ {r θ}, M < r → θ ∈ Ioo 0 π → ∀ a,
    f t r θ a = combine (U.u (r,θ,a)) (V.u (r,θ,a))

variable {M t r θ : ℝ} {f : Function4} {U V : Profile}

theorem PairAt.radial (h : PairAt M t f U V) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    HasDerivAt (fun y => f t y θ a) (combine (U.v (r,θ,a)) (V.v (r,θ,a))) r := by
  apply (combine_deriv (h.left hr hθ a).ur (h.right hr hθ a).ur).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact h.values hy hθ a

theorem PairAt.polar (h : PairAt M t f U V) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    HasDerivAt (fun y => f t r y a) (combine (U.q (r,θ,a)) (V.q (r,θ,a))) θ := by
  apply (combine_deriv (h.left hr hθ a).uθ (h.right hr hθ a).uθ).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy
  exact h.values hr hy a

theorem PairAt.azimuth (h : PairAt M t f U V) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    HasDerivAt (fun y => f t r θ y) (combine (U.p (r,θ,a)) (V.p (r,θ,a))) a := by
  apply (combine_deriv (h.left hr hθ a).ua (h.right hr hθ a).ua).congr_of_eventuallyEq
  filter_upwards with y
  exact h.values hr hθ y

theorem PairAt.rr (h : PairAt M t f U V) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    HasDerivAt (fun y => (R f) t y θ a) (combine (U.rr (r,θ,a)) (V.rr (r,θ,a))) r := by
  apply (combine_deriv (h.left hr hθ a).vr (h.right hr hθ a).vr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact (h.radial hy hθ a).deriv

theorem PairAt.dd (h : PairAt M t f U V) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    HasDerivAt (fun y => (D f) t r y a) (combine (U.dd (r,θ,a)) (V.dd (r,θ,a))) θ := by
  apply (combine_deriv (h.left hr hθ a).qθ (h.right hr hθ a).qθ).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with y hy
  exact (h.polar hr hy a).deriv

theorem PairAt.pp (h : PairAt M t f U V) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    HasDerivAt (fun y => (P f) t r θ y) (combine (U.pp (r,θ,a)) (V.pp (r,θ,a))) a := by
  apply (combine_deriv (h.left hr hθ a).pa (h.right hr hθ a).pa).congr_of_eventuallyEq
  filter_upwards with y
  exact (h.azimuth hr hθ y).deriv

theorem PairAt.rp (h : PairAt M t f U V) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    HasDerivAt (fun y => (P f) t y θ a) (combine (U.rp (r,θ,a)) (V.rp (r,θ,a))) r := by
  apply (combine_deriv (h.left hr hθ a).pr (h.right hr hθ a).pr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact (h.azimuth hy hθ a).deriv

theorem PairAt.jet (h : PairAt M 0 f U V) (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    SpatialJet f r θ a :=
  ⟨(h.radial hr hθ a).differentiableAt,(h.polar hr hθ a).differentiableAt,
    (h.azimuth hr hθ a).differentiableAt,(h.rr hr hθ a).differentiableAt,
    (h.dd hr hθ a).differentiableAt,(h.pp hr hθ a).differentiableAt,
    (h.rp hr hθ a).differentiableAt⟩

variable {s k k' : ℝ} {X Y : Family}

theorem envelope_complex (h : Envelope k X) (hs : k < s) (x : Energy.Point) :
    HasMoment s (fun t => (X t x:ℂ)) (h.transform hs x : ℂ) := by
  have he : damp s (fun t => (X t x:ℂ)) = fun t => (Energy.integrand s X x t : ℂ) := by
    funext t
    simp only [damp,Energy.integrand,Complex.ofReal_mul]
  constructor
  · rw [he]
    exact (h.integrable hs x).ofReal
  · unfold moment
    rw [he,integral_complex_ofReal]
    rfl

theorem paired_moment (h : Envelope k X) (g : Envelope k' Y)
    (hs : k < s) (hs' : k' < s) (x : Energy.Point) :
    HasMoment s (fun t => combine (X t x) (Y t x))
      (combine (h.transform hs x) (g.transform hs' x)) :=
  (envelope_complex h hs x).add ((envelope_complex g hs' x).mulLeft Complex.I)

variable {A B : ℝ → Profile}

theorem paired_transform (hu : Evolution M k A) (hv : Evolution M k' B)
    (he : ∀ t, PairAt M t f (A t) (B t)) (hs : k < s) (hs' : k' < s) :
    PairAt M 0 (transformed s f) (hu.transform hs) (hv.transform hs') := by
  refine ⟨fun hr hθ a => hu.transformed_jet hs hr hθ a,
    fun hr hθ a => hv.transformed_jet hs' hr hθ a, ?_⟩
  intro r θ hr hθ a
  have h₁ : atSpace f r θ a = fun t => combine ((A t).u (r,θ,a)) ((B t).u (r,θ,a)) :=
    funext fun t => (he t).values hr hθ a
  rw [transformed,h₁]
  exact (paired_moment hu.u hv.u hs hs' (r,θ,a)).value

theorem paired_moments (hu : Evolution M k A) (hv : Evolution M k' B)
    (he : ∀ t, PairAt M t f (A t) (B t)) (hs : k < s) (hs' : k' < s)
    (hr : M < r) (hθ : θ ∈ Ioo 0 π) (a : ℝ) :
    SpatialMoments s f r θ a := by
  have hp := paired_transform hu hv he hs hs'
  constructor
  · have hx : atSpace f r θ a =
        fun t => combine ((A t).u (r,θ,a)) ((B t).u (r,θ,a)) :=
      funext fun t => (he t).values hr hθ a
    have hy : transformed s f 0 r θ a =
        combine ((hu.transform hs).u (r,θ,a)) ((hv.transform hs').u (r,θ,a)) :=
      hp.values hr hθ a
    rw [hx,hy]
    exact paired_moment hu.u hv.u hs hs' (r,θ,a)
  · have hx : atSpace (R f) r θ a =
        fun t => combine ((A t).v (r,θ,a)) ((B t).v (r,θ,a)) :=
      funext fun t => ((he t).radial hr hθ a).deriv
    have hy : R (transformed s f) 0 r θ a =
        combine ((hu.transform hs).v (r,θ,a)) ((hv.transform hs').v (r,θ,a)) :=
      (hp.radial hr hθ a).deriv
    rw [hx,hy]
    exact paired_moment hu.v hv.v hs hs' (r,θ,a)
  · have hx : atSpace (D f) r θ a =
        fun t => combine ((A t).q (r,θ,a)) ((B t).q (r,θ,a)) :=
      funext fun t => ((he t).polar hr hθ a).deriv
    have hy : D (transformed s f) 0 r θ a =
        combine ((hu.transform hs).q (r,θ,a)) ((hv.transform hs').q (r,θ,a)) :=
      (hp.polar hr hθ a).deriv
    rw [hx,hy]
    exact paired_moment hu.q hv.q hs hs' (r,θ,a)
  · have hx : atSpace (R (R f)) r θ a =
        fun t => combine ((A t).rr (r,θ,a)) ((B t).rr (r,θ,a)) :=
      funext fun t => ((he t).rr hr hθ a).deriv
    have hy : R (R (transformed s f)) 0 r θ a =
        combine ((hu.transform hs).rr (r,θ,a)) ((hv.transform hs').rr (r,θ,a)) :=
      (hp.rr hr hθ a).deriv
    rw [hx,hy]
    exact paired_moment hu.rr hv.rr hs hs' (r,θ,a)
  · have hx : atSpace (R (P f)) r θ a =
        fun t => combine ((A t).rp (r,θ,a)) ((B t).rp (r,θ,a)) :=
      funext fun t => ((he t).rp hr hθ a).deriv
    have hy : R (P (transformed s f)) 0 r θ a =
        combine ((hu.transform hs).rp (r,θ,a)) ((hv.transform hs').rp (r,θ,a)) :=
      (hp.rp hr hθ a).deriv
    rw [hx,hy]
    exact paired_moment hu.rp hv.rp hs hs' (r,θ,a)
  · have hx : atSpace (D (D f)) r θ a =
        fun t => combine ((A t).dd (r,θ,a)) ((B t).dd (r,θ,a)) :=
      funext fun t => ((he t).dd hr hθ a).deriv
    have hy : D (D (transformed s f)) 0 r θ a =
        combine ((hu.transform hs).dd (r,θ,a)) ((hv.transform hs').dd (r,θ,a)) :=
      (hp.dd hr hθ a).deriv
    rw [hx,hy]
    exact paired_moment hu.dd hv.dd hs hs' (r,θ,a)
  · have hx : atSpace (P (P f)) r θ a =
        fun t => combine ((A t).pp (r,θ,a)) ((B t).pp (r,θ,a)) :=
      funext fun t => ((he t).pp hr hθ a).deriv
    have hy : P (P (transformed s f)) 0 r θ a =
        combine ((hu.transform hs).pp (r,θ,a)) ((hv.transform hs').pp (r,θ,a)) :=
      (hp.pp hr hθ a).deriv
    rw [hx,hy]
    exact paired_moment hu.pp hv.pp hs hs' (r,θ,a)

end Chart

theorem SpatialEstimates.moments {M : ℝ} {χ : ℝ → ℂ} {F : Field}
    (h : SpatialEstimates M χ F) :
    ∀ᶠ s : ℝ in atTop, ∀ r, M < r → ∀ θ ∈ Ioo 0 π, ∀ a,
      Chart.SpatialMoments s (Chart.cut χ (Chart.lift F)) r θ a ∧
      Chart.SpatialJet (Chart.transformed s (Chart.cut χ (Chart.lift F))) r θ a := by
  obtain ⟨⟨k,U,hu,h₁⟩,⟨k',V,hv,h₂⟩⟩ := h
  have he (t) : Chart.PairAt M t (Chart.cut χ (Chart.lift F)) (U t) (V t) := by
    refine ⟨fun hr ht a => hu.jet t _ hr _ ht a,fun hr ht a => hv.jet t _ hr _ ht a,?_⟩
    intro r θ hr ht a
    apply Complex.ext
    · rw [Chart.combine_re, h₁ t r hr θ (Ioo_subset_Icc_self ht)]
      rfl
    · rw [Chart.combine_im, h₂ t r hr θ (Ioo_subset_Icc_self ht)]
      rfl
  filter_upwards [eventually_gt_atTop k, eventually_gt_atTop k'] with s hs hs' r hr θ ht a
  exact ⟨Chart.paired_moments hu hv he hs hs' hr ht a,
    (Chart.paired_transform hu hv he hs hs').jet hr ht a⟩

end
end ExtremalKerr

