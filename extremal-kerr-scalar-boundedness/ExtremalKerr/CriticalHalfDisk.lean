import ExtremalKerr.HalfDisk
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The logarithmic boundary estimate at a critical frequency. -/

namespace ExtremalKerr.Projection
noncomputable section
open Complex Set Filter Topology
open scoped Topology

variable {R A C : ℝ} {f : ℂ → ℂ}

private theorem disk_subset_slit_cap (R : ℝ) : disk R ⊆ cap R \ {0} := by
  intro z hz
  have hn : z ≠ 0 := fun h => by simpa [h] using hz.1
  exact ⟨⟨hz.1.le,hz.2.le⟩,hn⟩

private theorem disk_isBounded (R : ℝ) : Bornology.IsBounded (disk R) :=
  (Metric.isBounded_ball (x := (0:ℂ)) (r := R)).subset fun w hw =>
    Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw.2)

private theorem shift_up_norms {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖z‖ ≤ ‖z + (ε:ℂ)*I‖ ∧ ε ≤ ‖z + (ε:ℂ)*I‖ := by
  have hRe : (z + (ε:ℂ)*I).re = z.re := by simp [add_re,mul_re]
  have hIm : (z + (ε:ℂ)*I).im = z.im+ε := by simp [add_im,mul_im]
  refine ⟨?_, ?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply,hRe,hIm]
    nlinarith [mul_nonneg hz hε,sq_nonneg ε]
  · exact (le_add_of_nonneg_left hz).trans
      (hIm.symm ▸ (le_abs_self (z + (ε:ℂ)*I).im).trans (abs_im_le_norm _))

/-- A holomorphic response with polynomial growth at the exceptional boundary
point inherits the bound on the rest of the frontier. -/
theorem norm_le_of_polynomial_puncture {N : ℕ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hhol : DifferentiableOn ℂ f (disk R))
    (hcont : ContinuousOn f (cap R \ {0}))
    (hpoly : ∀ z ∈ cap R \ {0}, ‖f z‖ ≤ A/‖z‖^N)
    (hfront : ∀ z ∈ frontier (disk R), z ≠ 0 → ‖f z‖ ≤ C)
    {z : ℂ} (hz : z ∈ disk R) : ‖f z‖ ≤ C := by
  let F := fun (ε : ℝ) (w : ℂ) => f w * (w/(w+(ε:ℂ)*I))^(N+1)
  have hF (ε : ℝ) (hε : 0 < ε) : ‖F ε z‖ ≤ C := by
    let d := fun w : ℂ => w+(ε:ℂ)*I
    have hd : Differentiable ℂ d := by unfold d; fun_prop
    have hdn (w : ℂ) (hw : w ∈ cap R) : d w ≠ 0 :=
      norm_pos_iff.mp (hε.trans_le (shift_up_norms hε.le hw.1).2)
    have hq : DifferentiableOn ℂ (fun w => (w/d w)^(N+1)) (disk R) :=
      (differentiableOn_id.div hd.differentiableOn
        (fun w hw => hdn w (disk_subset_slit_cap R hw).1)).pow _
    have hqc : ContinuousOn (fun w => (w/d w)^(N+1)) (cap R) :=
      (continuousOn_id.div hd.continuous.continuousOn hdn).pow _
    have hFc : ContinuousOn (F ε) (cap R) := by
      intro w hw
      rcases eq_or_ne w 0 with rfl|hw₀
      · have hF₀ : F ε 0 = 0 := by simp [F]
        rw [ContinuousWithinAt,hF₀]
        apply squeeze_zero_norm' _ (by
          simpa only [norm_zero,mul_zero] using
            (continuous_norm.continuousAt (x := (0:ℂ))).continuousWithinAt.tendsto.const_mul
              (A/ε^(N+1)))
        filter_upwards [self_mem_nhdsWithin] with w hw
        rcases eq_or_ne w 0 with rfl|hw₀
        · simp [hF₀]
        have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
        change ‖f w * (w/d w)^(N+1)‖ ≤ _
        rw [norm_mul,norm_pow,norm_div]
        calc
          _ ≤ (A/‖w‖^N)*(‖w‖/ε)^(N+1) :=
            mul_le_mul (hpoly w ⟨hw,hw₀⟩)
              (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_left (norm_nonneg _) hε
                  (shift_up_norms hε.le hw.1).2) _) (by positivity) (by positivity)
          _ = _ := by rw [div_pow,pow_succ ‖w‖]; field_simp
      · have hw' : w ∈ cap R \ {0} := ⟨hw,hw₀⟩
        have hc := hcont w hw'
        change ContinuousWithinAt (F ε) (cap R) w
        have hc' : ContinuousWithinAt f (cap R) w :=
          hc.mono_of_mem_nhdsWithin (by
            filter_upwards [self_mem_nhdsWithin,
              eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hw₀)] with v hv hzero
            exact ⟨hv,hzero⟩)
        exact hc'.mul (hqc w hw)
    have hhol' : DifferentiableOn ℂ (F ε) (disk R) := hhol.mul hq
    have hdcc : DiffContOnCl ℂ (F ε) (disk R) :=
      ⟨hhol',hFc.mono (disk_closure R)⟩
    refine norm_le_of_forall_mem_frontier_norm_le (disk_isBounded R) hdcc
      (fun w hw => ?_) (subset_closure hz)
    rcases eq_or_ne w 0 with rfl|hw₀
    · simpa [F] using hC
    have hwC := disk_closure R hw.1
    have hratio : ‖w/d w‖ ≤ 1 := by
      rw [norm_div,div_le_one (norm_pos_iff.mpr (hdn w hwC))]
      exact (shift_up_norms hε.le hwC.1).1
    change ‖f w * (w/d w)^(N+1)‖ ≤ C
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hratio)).trans
      (hfront w hw hw₀)
  have hz₀ : z ≠ 0 := (disk_subset_slit_cap R hz).2
  have hcontε : ContinuousAt (fun ε : ℝ => ‖F ε z‖) 0 := by
    have hd : Continuous (fun ε : ℝ => z+(ε:ℂ)*I) := by fun_prop
    have hn : z+((0:ℝ):ℂ)*I ≠ 0 := by simpa using hz₀
    exact (continuousAt_const.mul ((continuousAt_const.div hd.continuousAt hn).pow _)).norm
  have ht : Tendsto (fun ε : ℝ => ‖F ε z‖) (𝓝[>] 0) (𝓝 ‖f z‖) := by
    simpa [F,hz₀] using hcontε.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hF ε hε

/-- The real logarithmic weight at distance `r` from the exceptional point. -/
def criticalLog (R r : ℝ) : ℝ := 1 + Real.log R - Real.log r

private def logDivisor (R : ℝ) (z : ℂ) : ℂ := (1 + (Real.log R:ℂ)) - Complex.log (-I*z)

private theorem rotate_mem_slit {z : ℂ} (hz : 0 ≤ z.im) (hz₀ : z ≠ 0) : -I*z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have hr : (-I*z).re = z.im := by simp [mul_re]
  have hi : (-I*z).im = -z.re := by simp [mul_im]
  rw [hr,hi]
  rcases hz.eq_or_lt with he|he
  · refine Or.inr (neg_ne_zero.mpr fun hre => hz₀ ?_)
    exact Complex.ext hre he.symm
  · exact Or.inl he

theorem criticalLog_one {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : 1 ≤ criticalLog R r := by
  unfold criticalLog
  linarith [Real.log_le_log hr hrR]

private theorem logDivisor_re (R : ℝ) (z : ℂ) :
    (logDivisor R z).re = criticalLog R ‖z‖ := by
  simp [logDivisor,criticalLog,Complex.log_re]

private theorem logDivisor_norm_bounds {z : ℂ} (hz : z ∈ cap R \ {0}) :
    criticalLog R ‖z‖ ≤ ‖logDivisor R z‖ ∧
    ‖logDivisor R z‖ ≤ (1+Real.pi)*criticalLog R ‖z‖ := by
  have hL := criticalLog_one (norm_pos_iff.mpr (show z ≠ 0 from hz.2)) hz.1.2
  have hIm : |(logDivisor R z).im| ≤ Real.pi := by
    simpa [logDivisor,log_im] using abs_arg_le_pi (-I*z)
  refine ⟨(logDivisor_re R z).symm.trans_le ((le_abs_self _).trans (abs_re_le_norm _)),?_⟩
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [logDivisor_re,abs_of_nonneg (zero_le_one.trans hL)]
  have h := mul_le_mul_of_nonneg_left hL Real.pi_pos.le
  linarith

/-- A polynomial bound in the upper half-disk and a squared logarithmic bound
on its real diameter give a squared logarithmic bound throughout the cap. -/
theorem criticalHalfDisk_log_bound {N : ℕ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hhol : DifferentiableOn ℂ f (disk R)) (hcont : ContinuousOn f (cap R \ {0}))
    (hpoly : ∀ z ∈ cap R \ {0}, ‖f z‖ ≤ A/‖z‖^N)
    (hreal : ∀ z ∈ cap R \ {0}, z.im = 0 → ‖f z‖ ≤ C*(criticalLog R ‖z‖)^2) :
    ∀ z ∈ cap R \ {0}, ‖f z‖ ≤ (max C (A/R^N)*(1+Real.pi)^2)*(criticalLog R ‖z‖)^2 := by
  let L := logDivisor R
  let g := fun z => f z/(L z)^2
  let D := max C (A/R^N)
  have hD : 0 ≤ D := hC.trans (le_max_left _ _)
  have hL1 (z : ℂ) (hz : z ∈ cap R \ {0}) : 1 ≤ ‖L z‖ :=
    (criticalLog_one (norm_pos_iff.mpr (show z ≠ 0 from hz.2)) hz.1.2).trans
      (logDivisor_norm_bounds hz).1
  have hLn (z : ℂ) (hz : z ∈ cap R \ {0}) : L z ≠ 0 :=
    norm_pos_iff.mp (one_pos.trans_le (hL1 z hz))
  have hGate : Differentiable ℂ (fun z : ℂ => -I*z) := by fun_prop
  have hLd : DifferentiableOn ℂ L (disk R) := by
    exact (differentiableOn_const _).sub (fun z hz =>
      (hGate z).differentiableWithinAt.clog
        (rotate_mem_slit hz.1.le (disk_subset_slit_cap R hz).2))
  have hLc : ContinuousOn L (cap R \ {0}) := by
    apply continuousOn_const.sub
    intro z hz
    exact ((Complex.hasDerivAt_log (rotate_mem_slit hz.1.1 hz.2)).continuousAt.comp
      (hGate.continuous.continuousAt (x := z))).continuousWithinAt
  have hgpoly (z : ℂ) (hz : z ∈ cap R \ {0}) : ‖g z‖ ≤ A/‖z‖^N := by
    change ‖f z/(L z)^2‖ ≤ _
    rw [norm_div,norm_pow]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (hL1 z hz))).trans (hpoly z hz)
  have hgdiam (z : ℂ) (hz : z ∈ cap R \ {0}) (hi : z.im = 0) : ‖g z‖ ≤ D := by
    change ‖f z/(L z)^2‖ ≤ D
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (one_pos.trans_le (hL1 z hz)) _)]
    apply (hreal z hz hi).trans
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀
      (zero_le_one.trans (criticalLog_one (norm_pos_iff.mpr (show z ≠ 0 from hz.2)) hz.1.2))
      (logDivisor_norm_bounds hz).1 2) (sq_nonneg _) hD
  have hfront (z : ℂ) (hz : z ∈ frontier (disk R)) (hne : z ≠ 0) : ‖g z‖ ≤ D := by
    have hzc : z ∈ cap R \ {0} := ⟨disk_closure R hz.1,hne⟩
    rcases hzc.1.1.eq_or_lt with he|he
    · exact hgdiam z hzc he.symm
    have hr : ‖z‖ = R := hzc.1.2.eq_or_lt.resolve_right fun hlt =>
      hz.2 ((disk_open R).interior_eq.symm ▸ (show z ∈ disk R from ⟨he,hlt⟩))
    exact (hgpoly z hzc).trans (hr.symm ▸ le_max_right C (A/R^N))
  intro z hz
  have hgz : ‖g z‖ ≤ D := by
    rcases hz.1.1.eq_or_lt with he|he
    · exact hgdiam z hz he.symm
    rcases hz.1.2.eq_or_lt with hR|hR
    · exact (hgpoly z hz).trans (hR.symm ▸ le_max_right C (A/R^N))
    exact norm_le_of_polynomial_puncture hD hA
      (hhol.div (hLd.pow _) (fun w hw => pow_ne_zero _ (hLn w (disk_subset_slit_cap R hw))))
      (hcont.div (hLc.pow _) (fun w hw => pow_ne_zero _ (hLn w hw))) hgpoly hfront ⟨he,hR⟩
  have hf : f z = g z*(L z)^2 := (div_mul_cancel₀ _ (pow_ne_zero _ (hLn z hz))).symm
  rw [hf,norm_mul,norm_pow]
  calc
    _ ≤ D * ((1+Real.pi)*criticalLog R ‖z‖)^2 :=
      mul_le_mul hgz (pow_le_pow_left₀ (norm_nonneg _) (logDivisor_norm_bounds hz).2 2)
        (sq_nonneg _) hD
    _ = _ := by dsimp only [D]; ring

end
end ExtremalKerr.Projection
