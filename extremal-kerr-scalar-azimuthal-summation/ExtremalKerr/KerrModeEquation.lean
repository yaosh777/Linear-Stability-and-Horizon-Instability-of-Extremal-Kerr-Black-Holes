import ExtremalKerr.KerrModeJet
import ExtremalKerr.KerrRadialConjugation

/-! Projection of the regular-chart stationary equation and its radial conjugation. -/

namespace ExtremalKerr.Chart
noncomputable section
open Complex Set MeasureTheory
open Radial.Entire
attribute [local instance] positivePeriod

private theorem chartMode_formula (m : ℤ) (f : ℝ → ℂ) :
    chartMode m f = (1/(2*Real.pi):ℝ) • (∫ a in (0:ℝ)..2*Real.pi,
      fourier (-m) (a : Azimuth) • f a) := by
  rw [chartMode,fourierCoeffOn_eq_integral,sub_zero]

private def chartModeLinear (m : ℤ) : C(ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := chartMode m f
  map_add' f g := by
    change chartMode m (fun a => f a + g a) = chartMode m f + chartMode m g
    rw [chartMode_formula m (fun a => f a + g a),chartMode_formula m f,chartMode_formula m g]
    simp only [smul_add]
    have hF : Continuous (fun a : ℝ => fourier (-m) (a : Azimuth)) :=
      (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
    have hf : IntervalIntegrable (fun a : ℝ => fourier (-m) (a : Azimuth) • f a) volume 0 (2*Real.pi) :=
      (hF.smul f.continuous).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun a : ℝ => fourier (-m) (a : Azimuth) • g a) volume 0 (2*Real.pi) :=
      (hF.smul g.continuous).intervalIntegrable _ _
    have he := congrArg (fun z : ℂ => (1/(2*Real.pi):ℝ) • z) (intervalIntegral.integral_add hf hg)
    simpa only [smul_add] using he
  map_smul' c f := fourierCoeffOn.const_smul f c m Real.two_pi_pos

private def jetComponent (A B : C(Energy.Point,ℝ)) (r θ : ℝ) : C(ℝ,ℂ) where
  toFun a := combine (A (r,θ,a)) (B (r,θ,a))
  continuous_toFun := by unfold combine; fun_prop

set_option maxHeartbeats 800000 in
/-- The mode equation in the regular chart, with the mixed azimuthal derivative
replaced by its exact Fourier multiplier. -/
theorem PairAt.stationaryMode {M s : ℝ} {u : Function4} {U V : Energy.Profile}
    {J : Fin 7 → Field} {Z : ℝ → ℝ → RingField}
    (h : PairAt M 0 u U V) (hs : StationaryState M s J u Z)
    (m : ℤ) {r θ : ℝ} (hr : M < r) (hθ : θ ∈ Ioo 0 Real.pi) :
    let F := profileMode m U.u V.u r θ
    let Fr := profileMode m U.v V.v r θ
    let Frr := profileMode m U.rr V.rr r θ
    let Fθ := profileMode m U.q V.q r θ
    let Fθθ := profileMode m U.dd V.dd r θ
    let ζ : ℂ := (s:ℂ)*I
    (delta M r:ℂ)*Frr +
      (2*((r:ℂ)-M)+4*(M:ℂ)*r*(-I*ζ)+2*M*I*m)*Fr +
      ((timeCoeff M r θ:ℂ)*ζ^2-2*I*M*ζ)*F +
      (Fθθ + (Real.cos θ / Real.sin θ : ℝ)*Fθ - (m:ℂ)^2/(Real.sin θ:ℂ)^2*F) =
        chartMode m (rhs s J r θ) := by
  have hp (x : ℝ) (hx : M < x) (α : ℝ) (hα : α ∈ Ioo 0 Real.pi) :
      Function.Periodic (fun a => u 0 x α a) (2*Real.pi) := by
    intro a
    change u 0 x α (a+2*Real.pi) = u 0 x α a
    rw [← hs.represents x hx α (Ioo_subset_Icc_self hα) (a+2*Real.pi),
      ← hs.represents x hx α (Ioo_subset_Icc_self hα) a]
    simp
  obtain ⟨_,_,_,_,_,hPP,hRP⟩ := h.modeJet hp m hr hθ
  let F := jetComponent U.u V.u r θ
  let Fr := jetComponent U.v V.v r θ
  let Frr := jetComponent U.rr V.rr r θ
  let Fθ := jetComponent U.q V.q r θ
  let Fθθ := jetComponent U.dd V.dd r θ
  let Fpp := jetComponent U.pp V.pp r θ
  let Frp := jetComponent U.rp V.rp r θ
  let expr : C(ℝ,ℂ) :=
      (-(timeCoeff M r θ:ℂ)*(s:ℂ)^2 + 2*M*s) • F +
      (4*(M:ℂ)*r*s + 2*((r:ℂ)-M)) • Fr + (delta M r:ℂ) • Frr +
      (2*M:ℂ) • Frp + Fθθ + ((Real.cos θ/Real.sin θ : ℝ):ℂ) • Fθ +
      ((Real.sin θ:ℂ)^2)⁻¹ • Fpp
  have he : (expr : ℝ → ℂ) = rhs s J r θ := by
    funext a
    have hR : R u 0 r θ a = Fr a := (h.radial hr hθ a).deriv
    have hRR : R (R u) 0 r θ a = Frr a := (h.rr hr hθ a).deriv
    have hD : D u 0 r θ a = Fθ a := (h.polar hr hθ a).deriv
    have hDD : D (D u) 0 r θ a = Fθθ a := (h.dd hr hθ a).deriv
    have hPP' : P (P u) 0 r θ a = Fpp a := (h.pp hr hθ a).deriv
    have hRP' : R (P u) 0 r θ a = Frp a := (h.rp hr hθ a).deriv
    have hF : u 0 r θ a = F a := h.values hr hθ a
    have hh := hs.equation r hr θ hθ a
    rw [stationary,hF,hR,hRR,hD,hDD,hPP',hRP'] at hh
    convert hh using 1
    simp only [expr,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      div_eq_mul_inv]
    ring
  have hMode : chartModeLinear m expr = chartMode m (rhs s J r θ) :=
    congrArg (chartMode m) he
  dsimp only
  rw [← hMode]
  simp only [expr,map_add,map_smul,smul_eq_mul]
  change _ =
      (-(timeCoeff M r θ:ℂ)*(s:ℂ)^2+2*M*s)*profileMode m U.u V.u r θ +
      (4*(M:ℂ)*r*s+2*((r:ℂ)-M))*profileMode m U.v V.v r θ +
      (delta M r:ℂ)*profileMode m U.rr V.rr r θ +
      (2*M:ℂ)*profileMode m U.rp V.rp r θ + profileMode m U.dd V.dd r θ +
      ((Real.cos θ/Real.sin θ : ℝ):ℂ)*profileMode m U.q V.q r θ +
      ((Real.sin θ:ℂ)^2)⁻¹*profileMode m U.pp V.pp r θ
  rw [hRP,hPP]
  have hI : -I*((s:ℂ)*I) = (s:ℂ) := by
    rw [neg_mul, mul_left_comm I (s:ℂ), I_mul_I]
    ring
  have hs₂ : ((s:ℂ)*I)^2 = -(s:ℂ)^2 := by rw [mul_pow,I_sq]; ring
  rw [hI,hs₂]
  simp only [ofReal_div,pow_two]
  ring_nf
  simp only [I_sq]
  ring

set_option maxHeartbeats 800000 in
/-- The modal jet from the stationary Cauchy transform, expressed in the
logarithmic radial variable used by the Green kernel. -/
theorem PairAt.logarithmicMode {M s : ℝ} {u : Function4} {U V : Energy.Profile}
    {J : Fin 7 → Field} {Z : ℝ → ℝ → RingField}
    (h : PairAt M 0 u U V) (hs : StationaryState M s J u Z)
    (m : ℤ) (y : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    let ζ : ℂ := (s:ℂ)*I
    let T := kerrRadialFactor M (m:ℝ) ζ
    let B := kerrRadialDrift M (m:ℝ) ζ
    let r := fun t => M+Real.exp t
    let F := fun t => T t*profileMode m U.u V.u (r t) θ
    let G := fun t => T t*((Real.exp t:ℂ)*profileMode m U.v V.v (r t) θ+
      B t*profileMode m U.u V.u (r t) θ)
    let a := profileMode m U.dd V.dd (r y) θ +
      (Real.cos θ/Real.sin θ : ℝ)*profileMode m U.q V.q (r y) θ -
      (m:ℂ)^2/(Real.sin θ:ℂ)^2*profileMode m U.u V.u (r y) θ
    HasDerivAt F (G y) y ∧
      HasDerivAt G (T y*chartMode m (rhs s J (r y) θ) -
        (kerrModeAxisQ M (m:ℝ) (ζ,0) y+(M:ℂ)^2*ζ^2*(Real.cos θ:ℂ)^2)*F y - T y*a) y := by
  let r := M+Real.exp y
  have hr : M < r := lt_add_of_pos_right _ (Real.exp_pos _)
  have hp (x : ℝ) (hx : M < x) (α : ℝ) (hα : α ∈ Ioo 0 Real.pi) :
      Function.Periodic (fun a => u 0 x α a) (2*Real.pi) := by
    intro a
    change u 0 x α (a+2*Real.pi) = u 0 x α a
    rw [← hs.represents x hx α (Ioo_subset_Icc_self hα) (a+2*Real.pi),
      ← hs.represents x hx α (Ioo_subset_Icc_self hα) a]
    simp
  obtain ⟨hf,hg,_,_,_,_,_⟩ := h.modeJet hp m hr hθ
  let ζ : ℂ := (s:ℂ)*I
  let f := fun x => profileMode m U.u V.u x θ
  let g := fun x => profileMode m U.v V.v x θ
  let a : ℂ := profileMode m U.dd V.dd r θ +
    (Real.cos θ/Real.sin θ : ℝ)*profileMode m U.q V.q r θ - (m:ℂ)^2/(Real.sin θ:ℂ)^2*f r
  have hEq := h.stationaryMode hs m hr hθ
  dsimp only at hEq
  have heq : (delta M r:ℂ)*profileMode m U.rr V.rr r θ +
      (2*(Real.exp y:ℂ)+4*(M:ℂ)*(M+Real.exp y)*(-I*ζ)+2*M*I*(m:ℝ))*g r +
      ((timeCoeff M r θ:ℂ)*ζ^2-2*I*M*ζ)*f r + a = chartMode m (rhs s J r θ) := by
    have hRad : ((r:ℂ)-M) = (Real.exp y:ℂ) := by simp [r]
    rw [hRad] at hEq
    simpa only [f,g,a,ζ,r,Complex.ofReal_intCast,Complex.ofReal_add] using hEq
  exact kerrRadialConjugation_of_regular (M := M) (m := (m:ℝ)) (ζ := ζ) (y := y) (θ := θ)
    (f := f) (g := g) (h := profileMode m U.rr V.rr r θ) (a := a)
    (J := chartMode m (rhs s J r θ)) hf hg heq

end
end ExtremalKerr.Chart
