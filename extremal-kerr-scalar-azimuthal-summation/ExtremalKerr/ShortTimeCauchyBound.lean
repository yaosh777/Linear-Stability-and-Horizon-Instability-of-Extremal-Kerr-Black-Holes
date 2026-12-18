import ExtremalKerr.CauchyFrameEnergy
import ExtremalKerr.ShortTimeModalProjection

/-! Summation of the short-time modal estimates in the geometric Cauchy norm. -/

namespace ExtremalKerr
noncomputable section
open Real Set Filter MeasureTheory Chart.Energy Chart.Energy.Frame

/-- The commuted slice energy, uniformly on the switch interval. -/
theorem Solves.short_slice_energy {M R₀ L : ℝ} (hM : 0 < M) (hR : M ≤ R₀)
    (hL : R₀+128*2 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      Localized M R₀ f g → ∀ t ∈ Icc (0:ℝ) 2,
      System.slice (family u.fields 2) M L t+System.slice (family v.fields 2) M L t ≤
        C*cauchyFrameEnergy M R₀ f g := by
  obtain ⟨D,hD,hSystem⟩ := Tower.system_uniform hM 2
  obtain ⟨B,hB,hInitial⟩ := Solves.initialFrameEnergy_bound hM hR
  let C := Real.exp (System.rate M D*2)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro f g u v hSol hLoc t ht
  have hClass := Smooth.classical_field u v M
  obtain ⟨solU,solV⟩ := hClass.solutions hSol.classical.equation
  obtain ⟨circU,circV⟩ := hClass.periodic
  obtain ⟨supU,supV⟩ := hClass.support hM hLoc hSol.classical
  have hu := u.tower M
  have hv := v.tower M
  have hsu : Supported M R₀ (val u.fields []) :=
    fun x hx hout => supU _ hx.1 _ hx.2.1 hout _ hx.2.2.1 _
  have hsv : Supported M R₀ (val v.fields []) :=
    fun x hx hout => supV _ hx.1 _ hx.2.1 hout _ hx.2.2.1 _
  have huS := hSystem u.fields hu
    (fun x hx => circU _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
    (fun x hx => solU.equation _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
  have hvS := hSystem v.fields hv
    (fun x hx => circV _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
    (fun x hx => solV.equation _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
  have hrate : 0 ≤ System.rate M D := by unfold System.rate; positivity
  have hEstimate (W : Fields) (hw : Tower M W) (hs : Supported M R₀ (val W []))
      (hc : System.Coupled (family W 2) M D) :
      System.slice (family W 2) M L t ≤ C*System.slice (family W 2) M R₀ 0 := by
    have h₀ : 0 ≤ System.slice (family W 2) M R₀ 0 := by
      apply intervalIntegral.integral_nonneg hR
      intro r hr
      exact sphere_nonneg (onSlice (System.contE (family W 2) M) 0)
        (fun θ hθ a => hc.positive hM le_rfl hr.1 hθ a) 0
    exact (hc.estimate hM (hw.initial_energy hs 2) hR ht.1 (by linarith only [hL,ht.2])).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hrate)) h₀)
  calc
    _ ≤ C*(System.slice (family u.fields 2) M R₀ 0+System.slice (family v.fields 2) M R₀ 0) := by
      rw [mul_add]
      exact add_le_add (hEstimate u.fields hu hsu huS) (hEstimate v.fields hv hsv hvS)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hInitial hSol) hC

private theorem interval_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, F (x,y)) = ∫ y in c..d, ∫ x in a..b, F (x,y) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict (Icc c d)
  have hI : Integrable (Function.uncurry (fun x y => F (x,y))) (μ.prod ν) := by
    dsimp [μ,ν]
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simpa only [μ,ν,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hcd] using integral_integral_swap hI

private def polarIntegral (M L : ℝ) (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ r in M..L, ∫ θ in (0:ℝ)..π, p (r,θ)

private theorem polarIntegral_continuous (M L : ℝ) {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun t => polarIntegral M L (fun p => F (t,p))) := by
  unfold polarIntegral
  apply mean_cont
  apply mean_cont (f := fun p : ℝ × ℝ => fun θ => F (p.1,p.2,θ))
  unfold Function.uncurry
  exact hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

private theorem polarIntegral_mono {M L : ℝ} {F G : ℝ × ℝ → ℝ} (hML : M ≤ L)
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ r ∈ Ioo M L, ∀ θ ∈ Ioo 0 π, F (r,θ) ≤ G (r,θ)) :
    polarIntegral M L F ≤ polarIntegral M L G := by
  unfold polarIntegral
  have hF' := mean_cont (f := fun r θ => F (r,θ)) hF 0 π
  have hG' := mean_cont (f := fun r θ => G (r,θ)) hG 0 π
  apply intervalIntegral.integral_mono_on_of_le_Ioo hML
    (hF'.intervalIntegrable _ _) (hG'.intervalIntegrable _ _)
  intro r hr
  apply intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le
    ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  exact h r hr

private theorem polarIntegral_scale (M L k : ℝ) (F : ℝ × ℝ → ℝ) :
    polarIntegral M L (fun p => k*F p) = k*polarIntegral M L F := by
  simp only [polarIntegral,intervalIntegral.integral_const_mul]

private theorem polarIntegral_finsetSum {ι : Type*} (M L : ℝ) (s : Finset ι)
    {F : ι → ℝ × ℝ → ℝ} (hF : ∀ i, Continuous (F i)) :
    polarIntegral M L (fun p => ∑ i ∈ s, F i p) = ∑ i ∈ s, polarIntegral M L (F i) := by
  unfold polarIntegral
  have hInner (r : ℝ) : (∫ θ in (0:ℝ)..π, ∑ i ∈ s, F i (r,θ)) =
      ∑ i ∈ s, ∫ θ in (0:ℝ)..π, F i (r,θ) :=
    intervalIntegral.integral_finsetSum fun i _ =>
      ((hF i).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp_rw [hInner]
  exact intervalIntegral.integral_finsetSum fun i _ =>
    (mean_cont (f := fun r θ => F i (r,θ)) (hF i) 0 π).intervalIntegrable _ _

private theorem polarIntegral_time_swap {M L : ℝ} (hML : M ≤ L) {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Continuous F) :
    (polarIntegral M L (fun p => ∫ t in (0:ℝ)..2, F (t,p))) =
      ∫ t in (0:ℝ)..2, polarIntegral M L (fun p => F (t,p)) := by
  unfold polarIntegral
  have ha (r : ℝ) : (∫ θ in (0:ℝ)..π, ∫ t in (0:ℝ)..2, F (t,r,θ)) =
      ∫ t in (0:ℝ)..2, ∫ θ in (0:ℝ)..π, F (t,r,θ) :=
    interval_swap (F := fun p => F (p.2,r,p.1))
      (hF.comp (by fun_prop)) pi_pos.le (by norm_num)
  simp_rw [ha]
  exact interval_swap (F := fun p => ∫ θ in (0:ℝ)..π, F (p.2,p.1,θ))
    (mean_cont (f := fun p : ℝ × ℝ => fun θ => F (p.2,p.1,θ))
      (hF.comp (by fun_prop)) 0 π) hML (by norm_num)

private theorem polarIntegral_of_azimuth (M L t : ℝ) (F : Fn) :
    polarIntegral M L (fun p => ∫ a in (0:ℝ)..2*π, F (t,p.1,p.2,a)) = spatialIntegral M L t F := by
  simp only [polarIntegral,spatialIntegral,avg,sphere,zero_add]

private theorem combine_norm_sq (a b : ℝ) : ‖Chart.combine a b‖^2 = a^2+b^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Chart.combine_re,Chart.combine_im]
  ring

private def pairDensity (u v : Smooth Ambient) (x : Event) : ℝ :=
  derivativeDensity u.fields 2 x+derivativeDensity v.fields 2 x

private theorem pairDensity_continuous (u v : Smooth Ambient) : Continuous (pairDensity u v) :=
  (derivativeDensity_continuous u.fields 2).add (derivativeDensity_continuous v.fields 2)

private theorem pairDensity_slice {M L t : ℝ} (hM : 0 < M) (hML : M ≤ L) (ht : 0 < t)
    (u v : Smooth Ambient) :
    spatialIntegral M L t (pairDensity u v) ≤
      8*(System.slice (family u.fields 2) M L t+System.slice (family v.fields 2) M L t) := by
  unfold pairDensity
  rw [spatialIntegral_add (derivativeDensity_continuous u.fields 2)
    (derivativeDensity_continuous v.fields 2),mul_add]
  exact add_le_add ((u.tower M).spatialIntegral_derivativeDensity_le 2 hM ht hML)
    ((v.tower M).spatialIntegral_derivativeDensity_le 2 hM ht hML)

private def angularDensity (u v : Smooth Ambient) (x : Event) : ℝ :=
  Real.sin x.2.2.1*(‖Chart.combine (u.profile.q x) (v.profile.q x)‖^2+
    ‖Chart.combine (u.profile.b x) (v.profile.b x)‖^2)

private theorem angularDensity_continuous (u v : Smooth Ambient) : Continuous (angularDensity u v) := by
  unfold angularDensity Chart.combine
  fun_prop

private theorem angularDensity_word_le (u v : Smooth Ambient) (l : Word) (hl : l.length ≤ 2)
    (x : Event) (hθ : x.2.2.1 ∈ Icc 0 π) :
    angularDensity (u.iterate l) (v.iterate l) x ≤ pairDensity u v x := by
  have h (w : Smooth Ambient) := scalar_size w.fields l hl x
  have hs : 0 ≤ Real.sin x.2.2.1 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  unfold angularDensity pairDensity derivativeDensity
  rw [combine_norm_sq,combine_norm_sq,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hs
  change ((u.fields l).q x)^2+((v.fields l).q x)^2+
    (((u.fields l).b x)^2+((v.fields l).b x)^2) ≤ _
  have hu := h u
  have hv := h v
  unfold size at hu hv
  linarith only [hu,hv,mul_nonneg (sq_nonneg x.2.1)
    (add_nonneg (sq_nonneg ((u.fields l).w x)) (sq_nonneg ((u.fields l).v x))),
    mul_nonneg (sq_nonneg x.2.1)
    (add_nonneg (sq_nonneg ((v.fields l).w x)) (sq_nonneg ((v.fields l).v x)))]

private theorem angularModeEnergy_finite_bound (u v : Smooth Ambient)
    (s : Finset ℤ) (t r θ : ℝ) (hθ : θ ∈ Icc 0 π) :
    Real.sin θ*(∑ m ∈ s, angularModeEnergy m u v (t,r,θ)) ≤
      (2*π)⁻¹*∫ a in (0:ℝ)..2*π, angularDensity u v (t,r,θ,a) := by
  unfold angularModeEnergy
  rw [Finset.sum_add_distrib]
  have h := add_le_add (modeComponent_finite_parseval Scalar.q u v t r θ s)
    (modeComponent_finite_parseval Scalar.b u v t r θ s)
  have hq : Continuous (fun a : ℝ => ‖Chart.combine (u.profile.q (t,r,θ,a))
      (v.profile.q (t,r,θ,a))‖^2) := by unfold Chart.combine; fun_prop
  have hb : Continuous (fun a : ℝ => ‖Chart.combine (u.profile.b (t,r,θ,a))
      (v.profile.b (t,r,θ,a))‖^2) := by unfold Chart.combine; fun_prop
  rw [← mul_add,← intervalIntegral.integral_add (hq.intervalIntegrable _ _) (hb.intervalIntegrable _ _)] at h
  refine (mul_le_mul_of_nonneg_left h (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)).trans_eq ?_
  simp only [angularDensity,intervalIntegral.integral_const_mul]
  ring


private def commutedAngularModes (m : ℤ) (u v : Smooth Ambient) (x : ℝ × ℝ × ℝ) : ℝ :=
  (angularModeEnergy m (u.act .R) (v.act .R) x+angularModeEnergy m (u.act .Z) (v.act .Z) x)+
    (angularModeEnergy m ((u.act .R).act .T) ((v.act .R).act .T) x+
      angularModeEnergy m ((u.act .Z).act .T) ((v.act .Z).act .T) x)

private def commutedAngularDensity (m : ℤ) (u v : Smooth Ambient) (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.sin x.2.2*commutedAngularModes m u v x

private theorem commutedAngularDensity_continuous (m : ℤ) (u v : Smooth Ambient) :
    Continuous (commutedAngularDensity m u v) := by
  unfold commutedAngularDensity commutedAngularModes
  fun_prop

private theorem commutedAngularDensity_nonneg (m : ℤ) (u v : Smooth Ambient)
    (t r θ : ℝ) (hθ : θ ∈ Icc 0 π) :
    0 ≤ commutedAngularDensity m u v (t,r,θ) :=
  mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) (by
    unfold commutedAngularModes angularModeEnergy
    positivity)

private theorem commutedAngularDensity_finite_bound (u v : Smooth Ambient)
    (s : Finset ℤ) (t r θ : ℝ) (hθ : θ ∈ Icc 0 π) :
    ∑ m ∈ s, commutedAngularDensity m u v (t,r,θ) ≤
      (4*(2*π)⁻¹)*∫ a in (0:ℝ)..2*π, pairDensity u v (t,r,θ,a) := by
  let A := (2*π)⁻¹*∫ a in (0:ℝ)..2*π, pairDensity u v (t,r,θ,a)
  have hOne (l : Word) (hl : l.length ≤ 2) :
      Real.sin θ*(∑ m ∈ s, angularModeEnergy m (u.iterate l) (v.iterate l) (t,r,θ)) ≤ A := by
    refine (angularModeEnergy_finite_bound (u.iterate l) (v.iterate l) s t r θ hθ).trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.two_pi_pos.le)
    apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((angularDensity_continuous (u.iterate l) (v.iterate l)).comp
        (show Continuous (fun a : ℝ => (t,r,θ,a)) by fun_prop)).intervalIntegrable _ _)
      (((pairDensity_continuous u v).comp
        (show Continuous (fun a : ℝ => (t,r,θ,a)) by fun_prop)).intervalIntegrable _ _)
    exact fun a _ => angularDensity_word_le u v l hl (t,r,θ,a) hθ
  have hr := hOne [.R] (by decide)
  have hz := hOne [.Z] (by decide)
  have htr := hOne [.T,.R] (by decide)
  have htz := hOne [.T,.Z] (by decide)
  simp only [Smooth.iterate] at hr hz htr htz
  simp only [commutedAngularDensity,commutedAngularModes,← Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  have he : 4*A = (4*(2*π)⁻¹)*∫ a in (0:ℝ)..2*π, pairDensity u v (t,r,θ,a) := by
    dsimp only [A]
    ring
  rw [← he]
  linarith only [hr,hz,htr,htz]

private def shortModeBudget (M L : ℝ) (u v : Smooth Ambient) (m : ℤ) : ℝ :=
  √(2*∫ t in (0:ℝ)..2, polarIntegral M L (fun p => commutedAngularDensity m u v (t,p)))

private theorem shortModeBudget_sq (M L : ℝ) (hML : M ≤ L) (u v : Smooth Ambient) (m : ℤ) :
    shortModeBudget M L u v m ^2 =
      2*∫ t in (0:ℝ)..2, polarIntegral M L (fun p => commutedAngularDensity m u v (t,p)) := by
  unfold shortModeBudget
  apply Real.sq_sqrt
  apply mul_nonneg (by norm_num)
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t _
  apply intervalIntegral.integral_nonneg hML
  intro r _
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  exact fun θ hθ => commutedAngularDensity_nonneg m u v t r θ hθ

private theorem shortModeBudget_sq_spatial {M L : ℝ} (hML : M ≤ L) (u v : Smooth Ambient) (m : ℤ) :
    shortModeBudget M L u v m ^2 = 2*polarIntegral M L (fun p => Real.sin p.2*
      (angularModeTimeEnergy m (u.act .R) (v.act .R) p+angularModeTimeEnergy m (u.act .Z) (v.act .Z) p)) := by
  rw [shortModeBudget_sq M L hML,← polarIntegral_time_swap hML (commutedAngularDensity_continuous m u v)]
  congr 1
  apply congrArg (polarIntegral M L)
  funext p
  simp only [commutedAngularDensity,intervalIntegral.integral_const_mul]
  congr 1
  have hInt (a b : Smooth Ambient) :
      IntervalIntegrable (fun t => angularModeEnergy m a b (t,p)+
        angularModeEnergy m (a.act .T) (b.act .T) (t,p)) volume 0 2 :=
    (show Continuous (fun t => angularModeEnergy m a b (t,p)+
      angularModeEnergy m (a.act .T) (b.act .T) (t,p)) by fun_prop).intervalIntegrable _ _
  rw [angularModeTimeEnergy,angularModeTimeEnergy,← intervalIntegral.integral_add (hInt _ _) (hInt _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [commutedAngularModes]
  ring

private theorem shortModeBudget_finite_bound {M L : ℝ} (hM : 0 < M) (hML : M ≤ L)
    (u v : Smooth Ambient) (s : Finset ℤ) {B : ℝ}
    (hB : ∀ t ∈ Icc (0:ℝ) 2,
      System.slice (family u.fields 2) M L t+System.slice (family v.fields 2) M L t ≤ B) :
    ∑ m ∈ s, shortModeBudget M L u v m ^2 ≤ (128*(2*π)⁻¹)*B := by
  simp_rw [shortModeBudget_sq M L hML]
  rw [← Finset.mul_sum,← intervalIntegral.integral_finsetSum (fun m _ =>
    (polarIntegral_continuous M L (commutedAngularDensity_continuous m u v)).intervalIntegrable _ _)]
  have hCoeff : 0 ≤ (4*(2*π)⁻¹ : ℝ) := by positivity
  have hTime (t : ℝ) (ht : t ∈ Ioo 0 2) :
      ∑ m ∈ s, polarIntegral M L (fun p => commutedAngularDensity m u v (t,p)) ≤ (32*(2*π)⁻¹)*B := by
    rw [← polarIntegral_finsetSum M L s (F := fun m p => commutedAngularDensity m u v (t,p))
      (fun m => (commutedAngularDensity_continuous m u v).comp (continuous_const.prodMk continuous_id))]
    calc
      _ ≤ (4*(2*π)⁻¹)*spatialIntegral M L t (pairDensity u v) := by
        rw [← polarIntegral_of_azimuth,← polarIntegral_scale]
        apply polarIntegral_mono hML
        · exact continuous_finsetSum s (fun m _ =>
            (commutedAngularDensity_continuous m u v).comp (continuous_const.prodMk continuous_id))
        · apply Continuous.const_mul
          exact mean_cont (f := fun p : ℝ × ℝ => fun a => pairDensity u v (t,p.1,p.2,a))
            ((pairDensity_continuous u v).comp (continuous_const.prodMk
              (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))) 0 (2*π)
        · exact fun r _ θ hθ => commutedAngularDensity_finite_bound u v s t r θ (Ioo_subset_Icc_self hθ)
      _ ≤ _ := (mul_le_mul_of_nonneg_left ((pairDensity_slice hM hML ht.1 u v).trans
          (mul_le_mul_of_nonneg_left (hB t (Ioo_subset_Icc_self ht)) (by norm_num))) hCoeff).trans_eq
          (by ring)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 2)
    ((continuous_finsetSum s (fun m _ =>
      polarIntegral_continuous M L (commutedAngularDensity_continuous m u v))).intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume)) hTime
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [he]

private theorem nonzero_mode_coeff_le_budget {M L t r θ : ℝ} (u v : Smooth Ambient)
    (m : ℤ) (hm : m ≠ 0) (ht : t ∈ Icc 0 2) (hr : r ∈ Icc M L)
    (hθ : θ ∈ Icc 0 π) (hOuter : ∀ y ∈ Icc 0 π, Smooth.field u v t L y = 0) :
    ‖coeff (Smooth.field u v t r θ) m‖ ≤ 2*early m*shortModeBudget M L u v m := by
  have hh := nonzero_mode_spacetime_bound m hm u v ht hr hθ hOuter
  change _ ≤ 2*polarIntegral M L (fun p => Real.sin p.2*
    (angularModeTimeEnergy m (u.act .R) (v.act .R) p+angularModeTimeEnergy m (u.act .Z) (v.act .Z) p)) at hh
  rw [← shortModeBudget_sq_spatial (hr.1.trans hr.2) u v m,← sq_abs (m:ℝ),← mul_pow] at hh
  have hA : 0 ≤ shortModeBudget M L u v m := Real.sqrt_nonneg _
  have hAB : |(m:ℝ)| * ‖coeff (Smooth.field u v t r θ) m‖ ≤ shortModeBudget M L u v m :=
    le_of_sq_le_sq hh hA
  have hm₁ : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hs : scale m ≤ 2*|(m:ℝ)| := by unfold scale; linarith only [hm₁]
  have hB := (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
    (by linarith only [hAB] : 2*|(m:ℝ)| * ‖coeff (Smooth.field u v t r θ) m‖ ≤ 2*shortModeBudget M L u v m)
  have hC := (le_div_iff₀ (scale_pos m)).mpr
    (by simpa only [mul_comm] using hB :
      ‖coeff (Smooth.field u v t r θ) m‖ * scale m ≤ 2*shortModeBudget M L u v m)
  unfold early
  convert hC using 1
  ring


private theorem zero_component_word_sq {M t r θ : ℝ} (hM : 0 < M) (ht : 0 < t)
    (hr : M < r) (hθ : θ ∈ Ioo 0 π)
    (u v : Smooth Ambient) (i : Dir) (l : Word) (hl : l.length ≤ 2) :
    Real.sin θ*‖modeComponent 0 Scalar.u (u.iterate (i::l)) (v.iterate (i::l)) (t,r,θ)‖^2 ≤
      ((1/M+2)^2*(2*π)⁻¹)*∫ a in (0:ℝ)..2*π, pairDensity u v (t,r,θ,a) := by
  let K := (1/M+2)^2
  let k := (2*π)⁻¹
  let F := fun a : ℝ => ‖Chart.combine (val u.fields (i::l) (t,r,θ,a))
    (val v.fields (i::l) (t,r,θ,a))‖^2
  have hf : Continuous F := by
    change Continuous (fun a : ℝ => ‖Chart.combine ((u.fields (i::l)).u (t,r,θ,a))
      ((v.fields (i::l)).u (t,r,θ,a))‖^2)
    unfold Chart.combine
    fun_prop
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have hk : 0 ≤ k := inv_nonneg.mpr Real.two_pi_pos.le
  have hp := modeComponent_finite_parseval Scalar.u (u.iterate (i::l)) (v.iterate (i::l)) t r θ {0}
  rw [Finset.sum_singleton] at hp
  change _ ≤ k*∫ a in (0:ℝ)..2*π, F a at hp
  have hI : (∫ a in (0:ℝ)..2*π, Real.sin θ*F a) ≤ K*∫ a in (0:ℝ)..2*π, pairDensity u v (t,r,θ,a) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hf.const_mul (Real.sin θ)).intervalIntegrable _ _)
      ((((pairDensity_continuous u v).comp
        (show Continuous (fun a : ℝ => (t,r,θ,a)) by fun_prop)).const_mul K).intervalIntegrable _ _)
    intro a _
    let x : Event := (t,r,θ,a)
    have hx : x ∈ exterior M := ⟨ht,hr,hθ,mem_univ _⟩
    have hb (w : Smooth Ambient) : (val w.fields (i::l) x)^2 ≤ K*(total w.fields 2 x)^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) ((w.tower M).bound hM i l hl hx) 2
      simpa only [K,sq_abs,mul_pow] using h
    change Real.sin θ*F a ≤ K*pairDensity u v x
    simp only [F,combine_norm_sq,pairDensity,derivativeDensity]
    have h := mul_le_mul_of_nonneg_left (add_le_add (hb u) (hb v)) hs
    linarith only [h]
  calc
    _ ≤ Real.sin θ*(k*∫ a in (0:ℝ)..2*π, F a) := mul_le_mul_of_nonneg_left hp hs
    _ = k*(∫ a in (0:ℝ)..2*π, Real.sin θ*F a) := by rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hI hk).trans_eq (by dsimp only [K,k]; ring)

private theorem norm_sq_add_three (a b c : ℂ) : ‖a+b+c‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have h := (norm_add_le (a+b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

private def zeroModeDensity (u v : Smooth Ambient) (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.sin x.2.2*(‖modeComponent 0 Scalar.u (u.act .R) (v.act .R) x‖^2+
    2*π^2*‖sphericalMode 0 (u.act .R) (v.act .R) x‖^2)

private theorem zeroModeDensity_continuous (u v : Smooth Ambient) : Continuous (zeroModeDensity u v) := by
  unfold zeroModeDensity
  fun_prop

private def zeroModeConstant (M : ℝ) : ℝ :=
  (1+18*π^2)*(1/M+2)^2*(2*π)⁻¹

private theorem zeroModeConstant_nonneg (M : ℝ) : 0 ≤ zeroModeConstant M := by
  unfold zeroModeConstant
  positivity

private theorem zeroModeDensity_bound {M t r θ : ℝ} (hM : 0 < M) (ht : 0 < t)
    (hr : M < r) (hθ : θ ∈ Ioo 0 π) (u v : Smooth Ambient) :
    zeroModeDensity u v (t,r,θ) ≤ zeroModeConstant M*∫ a in (0:ℝ)..2*π, pairDensity u v (t,r,θ,a) := by
  let F := fun i : Dir => modeComponent 0 Scalar.u (((u.act .R).act i).act i)
    (((v.act .R).act i).act i) (t,r,θ)
  let B := ((1/M+2)^2*(2*π)⁻¹)*∫ a in (0:ℝ)..2*π, pairDensity u v (t,r,θ,a)
  have hrot (i : Dir) : Real.sin θ*‖F i‖^2 ≤ B :=
    zero_component_word_sq hM ht hr hθ u v i [i,.R] (by simp)
  have hR : Real.sin θ*‖modeComponent 0 Scalar.u (u.act .R) (v.act .R) (t,r,θ)‖^2 ≤ B :=
    zero_component_word_sq hM ht hr hθ u v .R [] (by decide)
  have hS : Real.sin θ*‖sphericalMode 0 (u.act .R) (v.act .R) (t,r,θ)‖^2 ≤ 9*B := by
    have h := mul_le_mul_of_nonneg_left (norm_sq_add_three (F .X) (F .Y) (F .Z))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    change Real.sin θ*‖F .X+F .Y+F .Z‖^2 ≤ _
    linarith only [h,hrot .X,hrot .Y,hrot .Z]
  have hc : zeroModeConstant M*(∫ a in (0:ℝ)..2*π, pairDensity u v (t,r,θ,a)) =
      (1+18*π^2)*B := by dsimp only [zeroModeConstant,B]; ring
  rw [hc]
  unfold zeroModeDensity
  linarith only [hR,mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ 2*π^2)]

private theorem zero_mode_coeff_sq_le {M L : ℝ} (hM : 0 < M) (hML : M ≤ L) (u v : Smooth Ambient)
    {B : ℝ}
    (hB : ∀ t ∈ Icc (0:ℝ) 2,
      System.slice (family u.fields 2) M L t+System.slice (family v.fields 2) M L t ≤ B)
    (hOuter : ∀ t ∈ Icc (0:ℝ) 2, ∀ θ ∈ Icc 0 π, Smooth.field u v t L θ = 0)
    {t r θ : ℝ} (ht : t ∈ Icc 0 2) (hr : r ∈ Icc M L) (hθ : θ ∈ Icc 0 π) :
    ‖coeff (Smooth.field u v t r θ) 0‖^2 ≤ ((L-M)*(8*zeroModeConstant M))*B := by
  let C := ((L-M)*(8*zeroModeConstant M))*B
  have hm : 0 ≤ L-M := sub_nonneg.mpr hML
  have hPositive (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 2) :
      ‖coeff (Smooth.field u v s r θ) 0‖^2 ≤ C := by
    have h := zero_mode_spatial_bound u v hs.1 hr hθ (hOuter s (Ioo_subset_Icc_self hs))
    apply h.trans
    change (L-M)*polarIntegral M L (fun p => zeroModeDensity u v (s,p)) ≤ C
    have hPol : polarIntegral M L (fun p => zeroModeDensity u v (s,p)) ≤
        zeroModeConstant M*spatialIntegral M L s (pairDensity u v) := by
      rw [← polarIntegral_of_azimuth,← polarIntegral_scale]
      have hDensity : Continuous (fun p : ℝ × ℝ => zeroModeDensity u v (s,p)) :=
        (zeroModeDensity_continuous u v).comp (continuous_const.prodMk continuous_id)
      apply polarIntegral_mono hML hDensity
      · exact (mean_cont (f := fun p : ℝ × ℝ => fun a => pairDensity u v (s,p.1,p.2,a))
          ((pairDensity_continuous u v).comp (continuous_const.prodMk
              (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))) 0 (2*π)).const_mul _
      · exact fun r' hr' θ' hθ' => zeroModeDensity_bound hM hs.1 hr'.1 hθ' u v
    exact (mul_le_mul_of_nonneg_left hPol hm).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((pairDensity_slice hM hML hs.1 u v).trans
          (mul_le_mul_of_nonneg_left (hB s (Ioo_subset_Icc_self hs)) (by norm_num)))
          (zeroModeConstant_nonneg M)) hm).trans_eq (by dsimp only [C]; ring))
  have hcont : Continuous (fun s => ‖coeff (Smooth.field u v s r θ) 0‖ ^ 2) := by
    simp_rw [← modeComponent_value]
    fun_prop
  have hc : IsClosed {s : ℝ | ‖coeff (Smooth.field u v s r θ) 0‖ ^ 2 ≤ C} :=
    isClosed_le hcont continuous_const
  have hcl : t ∈ closure (Ioo (0:ℝ) 2) := by
    rwa [closure_Ioo (by norm_num : (0:ℝ) ≠ 2)]
  exact closure_minimal hPositive hc hcl

/-- Square-summable budgets for the nonzero short-time modes, with a
separate finite estimate for the zero mode. -/
theorem Solves.short_mode_cauchy_bound {M R₀ L : ℝ} (hM : 0 < M) (hR : M ≤ R₀)
    (hL : R₀+128*2 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      Localized M R₀ f g →
      ∃ S : ℤ → ℝ, Summable S ∧ (∀ m, 0 ≤ S m) ∧
        (∑' m, S m) ≤ C*√(cauchyFrameEnergy M R₀ f g) ∧
        ∀ m (x : ExtremalKerr.Point M), x.r*‖shortPart (Smooth.field u v) timeCutoff m x‖ ≤ S m := by
  obtain ⟨D,hD,hSlice⟩ := Solves.short_slice_energy hM hR hL
  have hML : M ≤ L := by linarith only [hR,hL]
  have hL₀ := hM.le.trans hML
  let K := (128*(2*π)⁻¹)*D
  let Z := ((L-M)*(8*zeroModeConstant M))*D
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hML)
      (mul_nonneg (by norm_num) (zeroModeConstant_nonneg M))) hD
  let C := L*√Z+(2*L)*(l2size early*√K)
  have hC : 0 ≤ C := by unfold C l2size; positivity
  refine ⟨C,hC,?_⟩
  intro f g u v hSol hLoc
  let E := cauchyFrameEnergy M R₀ f g
  have hE : 0 ≤ E := cauchyFrameEnergy_nonneg hR f g
  have hB := hSlice hSol hLoc
  have hb (s : Finset ℤ) : ∑ m ∈ s, shortModeBudget M L u v m ^2 ≤ K*E :=
    (shortModeBudget_finite_bound hM hML u v s hB).trans_eq (by dsimp only [K,E]; ring)
  have hSquare : SquareBudget (shortModeBudget M L u v) (√(K*E)) :=
    ⟨Real.sqrt_nonneg _,fun _ => Real.sqrt_nonneg _,fun s => by rw [Real.sq_sqrt (mul_nonneg hK hE)]; exact hb s⟩
  obtain ⟨hSum,hTotal⟩ := weighted_sum early_nonneg early_sq_summable hSquare
  let S₁ := fun m => (2*L)*(early m*shortModeBudget M L u v m)
  let S₀ := fun m : ℤ => if m = 0 then L*√(Z*E) else 0
  have hs₁ : Summable S₁ := hSum.mul_left _
  have hs₀ : Summable S₀ := by classical exact summable_of_ne_finset_zero (s := {0}) (by
    intro m hm
    have hne : m ≠ 0 := by simpa only [Finset.mem_singleton] using hm
    simp [S₀,hne])
  have hS₀ : ∑' m, S₀ m = L*√(Z*E) := by simp [S₀,tsum_ite_eq]
  have h₀ (m : ℤ) : 0 ≤ S₀ m := by unfold S₀; split <;> positivity
  have h₁ (m : ℤ) : 0 ≤ S₁ m := by
    dsimp only [S₁]
    exact mul_nonneg (by positivity) (mul_nonneg (early_nonneg m) (Real.sqrt_nonneg _))
  have hOuter (t : ℝ) (ht : t ∈ Icc 0 2) (θ : ℝ) (hθ : θ ∈ Icc 0 π) :
      Smooth.field u v t L θ = 0 :=
    hSol.classical.front hM hLoc ht.1 (by linarith only [hR,hL]) (by linarith only [hL,ht.2]) hθ
  refine ⟨S₀+S₁,hs₀.add hs₁,fun m => add_nonneg (h₀ m) (h₁ m),?_,?_⟩
  · rw [show (S₀+S₁) = fun m => S₀ m+S₁ m from rfl,Summable.tsum_add hs₀ hs₁,hS₀]
    change L*√(Z*E)+(∑' m, (2*L)*(early m*shortModeBudget M L u v m)) ≤ _
    rw [tsum_mul_left,Real.sqrt_mul hZ]
    rw [Real.sqrt_mul hK] at hTotal
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTotal (by positivity : 0 ≤ 2*L))).trans_eq ?_
    dsimp only [C]
    ring
  · intro m x
    rcases le_or_gt 2 x.τ with hlate|ht
    · simpa only [shortPart,cutoff_switch.after _ hlate,sub_self,zero_mul,norm_zero,mul_zero,Pi.add_apply]
        using add_nonneg (h₀ m) (h₁ m)
    have ht' : x.τ ∈ Icc (0:ℝ) 2 := ⟨x.future,ht.le⟩
    rcases le_or_gt x.r L with hr|hOut
    swap
    · have hF := hSol.classical.front hM hLoc x.future
        ((show M < L by linarith only [hR,hL]).trans hOut)
        (by linarith only [hL,ht'.2,hOut]) x.polar
      have hz : coeff (ringAt (Smooth.field u v) x) m = 0 := by
        rw [ringAt,hF]
        simp [coeff,fourierCoeff]
      simpa only [shortPart,hz,mul_zero,norm_zero,Pi.add_apply] using add_nonneg (h₀ m) (h₁ m)
    have hcut : ‖shortPart (Smooth.field u v) timeCutoff m x‖ ≤
        ‖coeff (ringAt (Smooth.field u v) x) m‖ := by
      rw [shortPart,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_switch.remainder _)
    refine (mul_le_mul hr hcut (norm_nonneg _) hL₀).trans ?_
    by_cases hm : m = 0
    · subst m
      have hz := zero_mode_coeff_sq_le hM hML u v hB hOuter ht' ⟨x.outside,hr⟩ x.polar
      have he : ((L-M)*(8*zeroModeConstant M))*(D*E) = Z*E :=
        by dsimp only [Z]; ring
      rw [he] at hz
      have hd := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hz) hL₀
      exact hd.trans (by simp only [Pi.add_apply,S₀]; exact le_add_of_nonneg_right (h₁ 0))
    · have hb := nonzero_mode_coeff_le_budget u v m hm ht' ⟨x.outside,hr⟩ x.polar (hOuter _ ht')
      exact (mul_le_mul_of_nonneg_left hb hL₀).trans_eq (by simp only [Pi.add_apply,S₀,ite_eq_right hm,zero_add,S₁]; ring)

end
end ExtremalKerr
