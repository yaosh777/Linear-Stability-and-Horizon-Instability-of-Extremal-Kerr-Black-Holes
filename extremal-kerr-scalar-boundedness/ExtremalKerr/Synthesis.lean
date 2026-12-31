import ExtremalKerr.ModeWeights
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Absolute azimuthal inversion on the full closed exterior

The estimates below concern a field continuous in the azimuthal variable.
Only one-sided continuity at the horizon is used in the radial variable.
No Fourier reconstruction identity is assumed. The bounds on the separate
frequency responses are separate analytic obligations.
-/

namespace ExtremalKerr
noncomputable section

open Real Set Filter Topology MeasureTheory
local instance positivePeriod : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev Azimuth := AddCircle (2 * π)
abbrev RingField := C(Azimuth, ℂ)
abbrev Field := ℝ → ℝ → ℝ → RingField

def coeff (f : RingField) (m : ℤ) : ℂ := fourierCoeff f m

def mode (f : RingField) (m : ℤ) (φ : Azimuth) : ℂ :=
  coeff f m • fourier m φ

theorem mode_norm (f : RingField) (m : ℤ) (φ : Azimuth) :
    ‖mode f m φ‖ = ‖coeff f m‖ := by
  rw [mode, norm_smul, fourier_apply, Circle.norm_coe, mul_one]

theorem coeff_lipschitz (m : ℤ) : LipschitzWith 1 (fun f : RingField => coeff f m) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro f g
  have hi (v : RingField) : Integrable
      (fun t : Azimuth => fourier (-m) t • v t) AddCircle.haarAddCircle :=
    ((fourier (-m)).continuous.smul v.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold coeff fourierCoeff
  rw [← integral_sub (hi f) (hi g)]
  have h := norm_integral_le_of_norm_le_const
    (μ := (AddCircle.haarAddCircle : Measure Azimuth)) (C := ‖f - g‖)
    (f := fun t : Azimuth => fourier (-m) t • f t - fourier (-m) t • g t)
    (ae_of_all _ (fun φ => by
      rw [← smul_sub, norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact (f-g).norm_coe_le_norm φ))
  simpa using h

/-- A spacetime point with the azimuth suppressed. The polar endpoints
are retained, so a field regular at either axis is covered as well. -/
structure Point (M : ℝ) where
  τ : ℝ
  r : ℝ
  θ : ℝ
  future : 0 ≤ τ
  outside : M ≤ r
  polar : θ ∈ Icc 0 π

instance (M : ℝ) : Nonempty (Point M) :=
  ⟨⟨0, M, 0, le_rfl, le_rfl, le_rfl, Real.pi_pos.le⟩⟩

def ringAt {M : ℝ} (F : Field) (x : Point M) : RingField := F x.τ x.r x.θ

def sizeAt {M : ℝ} (F : Field) (m : ℤ) (x : Point M) : ℝ :=
  x.r * ‖coeff (ringAt F x) m‖

def modeSup (M : ℝ) (F : Field) (m : ℤ) : ℝ :=
  ⨆ x : Point M, sizeAt F m x

def RegularTrace (M : ℝ) (F : Field) : Prop :=
  ∀ τ, 0 ≤ τ → ∀ θ ∈ Icc 0 π,
    Tendsto (fun r => F τ r θ) (𝓝[>] M) (𝓝 (F τ M θ))

theorem extend_by_trace {M : ℝ} {F : Field} {m : ℤ} {b : ℝ}
    (hreg : RegularTrace M F)
    (hopen : ∀ x : Point M, M < x.r → sizeAt F m x ≤ b) :
    ∀ x : Point M, sizeAt F m x ≤ b := by
  rintro ⟨τ,r,θ,hτ,hr,hθ⟩
  rcases hr.eq_or_lt with h|h
  · subst r
    have hc := (coeff_lipschitz m).continuous.continuousAt.tendsto.comp (hreg τ hτ θ hθ)
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] M) (𝓝 M) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    apply le_of_tendsto (hid.mul hc.norm)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hopen ⟨τ,r,θ,hτ,le_of_lt hr,hθ⟩ hr
  · exact hopen ⟨τ,r,θ,hτ,hr,hθ⟩ h

/-- This statement includes boundedness of the sets on which the real
suprema are taken. Neither an unbounded supremum nor a nonsummable tsum
can satisfy the statement merely by Lean's default value for it. -/
structure AbsoluteBound (M : ℝ) (F : Field) (B : ℝ) : Prop where
  mode_bdd : ∀ m, BddAbove (Set.range (sizeAt (M := M) F m))
  sum_norm : Summable (modeSup M F)
  sum_le : ∑' m, modeSup M F m ≤ B
  reconstruct : ∀ (x : Point M) (φ : Azimuth),
    HasSum (fun m => mode (ringAt F x) m φ) (ringAt F x φ)
  field_le : ∀ (x : Point M) (φ : Azimuth), x.r * ‖ringAt F x φ‖ ≤ B

theorem synthesize {M B : ℝ} {F : Field} {b : ℤ → ℝ}
    (hM : 0 < M) (hreg : RegularTrace M F)
    (hb : Summable b) (htot : ∑' m, b m ≤ B)
    (hopen : ∀ m, ∀ x : Point M, M < x.r → sizeAt F m x ≤ b m) :
    AbsoluteBound M F B := by
  have hclosed (m : ℤ) := extend_by_trace hreg (hopen m)
  have hbounded (m : ℤ) : BddAbove (Set.range (sizeAt (M := M) F m)) :=
    ⟨b m, by rintro _ ⟨x, rfl⟩; exact hclosed m x⟩
  have hsup (m : ℤ) : modeSup M F m ≤ b m := ciSup_le (hclosed m)
  have hnonneg (m : ℤ) : 0 ≤ modeSup M F m := by
    let x : Point M := ⟨0,M,0,le_rfl,le_rfl,le_rfl,Real.pi_pos.le⟩
    exact le_trans (mul_nonneg hM.le (norm_nonneg _)) (le_ciSup (hbounded m) x)
  have hs := hb.of_nonneg_of_le hnonneg hsup
  have hcoeff (x : Point M) (m : ℤ) :
      ‖coeff (ringAt F x) m‖ ≤ b m / x.r := by
    rw [le_div_iff₀ (hM.trans_le x.outside), mul_comm]
    exact hclosed m x
  have hrec (x : Point M) (φ : Azimuth) :
      HasSum (fun m => mode (ringAt F x) m φ) (ringAt F x φ) := by
    have hc : Summable (fourierCoeff (ringAt F x)) :=
      ((hb.div_const x.r).of_nonneg_of_le (fun m => norm_nonneg _) (hcoeff x)).of_norm
    exact has_pointwise_sum_fourier_series_of_summable hc φ
  refine ⟨hbounded,hs, (hs.tsum_le_tsum hsup hb).trans htot, hrec, ?_⟩
  intro x φ
  have h := (hrec x φ).norm_le_of_bounded (hb.div_const x.r).hasSum
    (by intro m; rw [mode_norm]; exact hcoeff x m)
  rw [tsum_div_const] at h
  rw [mul_comm]
  exact ((le_div_iff₀ (hM.trans_le x.outside)).mp h).trans htot

theorem AbsoluteBound.exterior {M B : ℝ} {F : Field}
    (h : AbsoluteBound M F B) (hM : 0 < M)
    {δ τ r θ : ℝ} (hδ : 0 < δ) (hτ : 0 ≤ τ) (hr : M+δ ≤ r)
    (hθ : θ ∈ Icc 0 π) (φ : Azimuth) :
    ‖F τ r θ φ‖ ≤ B / (M+δ) := by
  let x : Point M := ⟨τ,r,θ,hτ,by linarith,hθ⟩
  rw [le_div_iff₀ (add_pos hM hδ), mul_comm]
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (h.field_le x φ)

end
end ExtremalKerr

