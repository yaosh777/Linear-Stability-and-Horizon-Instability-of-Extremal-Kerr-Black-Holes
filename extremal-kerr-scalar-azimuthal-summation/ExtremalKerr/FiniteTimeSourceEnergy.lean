import ExtremalKerr.CutoffSourceBounds
import ExtremalKerr.GeometricReduction
import ExtremalKerr.KerrLaplaceWeighted
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite-time \(L^2\) control of the switched scalar source by commuted energy. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir Filter MeasureTheory Topology AngularSpectral
attribute [local instance] positivePeriod kerrPolarAreaFinite

def spatialIntegral (M L t : ℝ) (f : Fn) : ℝ :=
  ∫ r in M..L, avg 0 f t r

private theorem spatialIntegral_continuous {f : Fn} (hf : Continuous f) (M L : ℝ) :
    Continuous (fun t => spatialIntegral M L t f) :=
  mean_cont (f := avg 0 f) (avg_cont hf 0) _ _

theorem spatialIntegral_mono {M L t : ℝ} {f g : Fn}
    (hL : M ≤ L) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r ∈ Ioo M L, ∀ θ ∈ Ioo 0 π, ∀ a ∈ Icc 0 (2*π), f (t,r,θ,a) ≤ g (t,r,θ,a)) :
    spatialIntegral M L t f ≤ spatialIntegral M L t g := by
  unfold spatialIntegral
  apply intervalIntegral.integral_mono_on_of_le_Ioo hL
    ((frozen (avg_cont hf 0) t).intervalIntegrable _ _)
    ((frozen (avg_cont hg 0) t).intervalIntegrable _ _)
  intro r hr
  change (∫ θ in (0:ℝ)..π, ∫ a in (0:ℝ)..(0+2*π), f (t,r,θ,a)) ≤
    ∫ θ in (0:ℝ)..π, ∫ a in (0:ℝ)..(0+2*π), g (t,r,θ,a)
  simp only [zero_add]
  have hc {f : Fn} (h : Continuous f) :
      Continuous (fun θ => ∫ a in (0:ℝ)..2*π, f (t,r,θ,a)) := by
    apply mean_cont
    exact h.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
    ((hc hf).intervalIntegrable 0 π) ((hc hg).intervalIntegrable 0 π)
  intro θ hθ
  exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((show Continuous (fun a => f (t,r,θ,a)) from
      hf.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _)
    ((show Continuous (fun a => g (t,r,θ,a)) from
      hg.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _)
    (h r hr θ hθ)

theorem spatialIntegral_add {M L t : ℝ} {f g : Fn}
    (hf : Continuous f) (hg : Continuous g) :
    spatialIntegral M L t (fun x => f x+g x) =
      spatialIntegral M L t f+spatialIntegral M L t g := by
  unfold spatialIntegral
  have he (r : ℝ) : avg 0 (fun x => f x+g x) t r = avg 0 f t r+avg 0 g t r :=
    sphere_add (onSlice hf t) (onSlice hg t) 0 r
  simp_rw [he]
  exact intervalIntegral.integral_add ((frozen (avg_cont hf 0) t).intervalIntegrable _ _)
    ((frozen (avg_cont hg 0) t).intervalIntegrable _ _)

theorem spatialIntegral_scale (M L t k : ℝ) (f : Fn) :
    spatialIntegral M L t (fun x => k*f x) = k*spatialIntegral M L t f := by
  unfold spatialIntegral
  have he (r : ℝ) : avg 0 (fun x => k*f x) t r = k*avg 0 f t r :=
    sphere_scale (fun x => f (t,x)) 0 r k
  simp only [he,intervalIntegral.integral_const_mul]

private theorem spatialIntegral_radial_last {M L t : ℝ} {f : Fn}
    (hL : M ≤ L) (hf : Continuous f) :
    spatialIntegral M L t f = ∫ θ in (0:ℝ)..π, ∫ a in (0:ℝ)..2*π,
      ∫ r in M..L, f (t,r,θ,a) := by
  let μ := (volume : Measure ℝ).restrict (Icc M L)
  let ν := (volume : Measure ℝ).restrict (Icc 0 π)
  let η := (volume : Measure ℝ).restrict (Icc 0 (2*π))
  let g := fun (r : ℝ) (p : ℝ × ℝ) => f (t,r,p.1,p.2)
  have hi (r : ℝ) : Integrable (g r) (ν.prod η) := by
    dsimp only [ν,η]
    rw [Measure.prod_restrict]
    exact (show Continuous (g r) from hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hI : Integrable (Function.uncurry g) (μ.prod (ν.prod η)) := by
    dsimp only [μ,ν,η]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    have hg : Continuous (Function.uncurry g) := hf.comp (continuous_const.prodMk continuous_id)
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hEq :
      (∫ r, ∫ θ, ∫ a, f (t,r,θ,a) ∂η ∂ν ∂μ) =
        ∫ θ, ∫ a, ∫ r, f (t,r,θ,a) ∂μ ∂η ∂ν := by
    calc
      _ = ∫ r, ∫ p, g r p ∂ν.prod η ∂μ := by
        exact integral_congr_ae (Eventually.of_forall fun r => (integral_prod (g r) (hi r)).symm)
      _ = ∫ p, ∫ r, g r p ∂μ ∂ν.prod η := integral_integral_swap hI
      _ = _ := integral_prod _ hI.integral_prod_right
  simpa only [spatialIntegral,avg,sphere,zero_add,μ,ν,η,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL,← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le] using hEq

private theorem radial_integral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) :
    (∫ x in a..b, f x)^2 ≤ (b-a)*(∫ x in a..b, (f x)^2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hf.continuousOn
  have hF : MemLp f (ENNReal.ofReal 2) μ := by
    apply MemLp.of_bound hf.aestronglyMeasurable A
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with x hx
    exact hA x (Ioc_subset_Icc_self hx)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall hf₀) (Eventually.of_forall fun _ => zero_le_one) hF (memLp_const (1:ℝ))
  have hCS' : (∫ x in a..b, f x) ≤ Real.sqrt (∫ x in a..b, (f x)^2)*Real.sqrt (b-a) := by
    simpa only [μ,mul_one,Real.rpow_two,Real.one_rpow,one_pow,← Real.sqrt_eq_rpow,
      ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const,smul_eq_mul] using hCS
  calc
    _ ≤ (Real.sqrt (∫ x in a..b, (f x)^2)*Real.sqrt (b-a))^2 :=
      pow_le_pow_left₀ (intervalIntegral.integral_nonneg hab (fun x _ => hf₀ x)) hCS' 2
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)),
        Real.sq_sqrt (sub_nonneg.mpr hab),mul_comm]

private def fieldDensity (U : Fields) (x : Event) : ℝ := sin x.2.2.1*(val U [] x)^2
def derivativeDensity (U : Fields) (n : ℕ) (x : Event) : ℝ :=
  sin x.2.2.1*total U n x^2

private theorem fieldDensity_continuous (U : Fields) : Continuous (fieldDensity U) :=
  (Real.continuous_sin.comp continuous_snd.snd.fst).mul ((U []).u.continuous.pow 2)

theorem derivativeDensity_continuous (U : Fields) (n : ℕ) : Continuous (derivativeDensity U n) := by
  change Continuous (fun x => sin x.2.2.1*total U n x^2)
  simp_rw [total_sq]
  exact (Real.continuous_sin.comp continuous_snd.snd.fst).mul (System.contSq (family U n))

set_option maxHeartbeats 1400000 in
/-- Radial Poincaré on the compact support cylinder. No condition is imposed
on the value at the horizon. -/
private theorem Tower.spatialIntegral_fieldDensity_le {M R₀ L t : ℝ} {U : Fields} (n : ℕ)
    (hu : Tower M U) (hM : 0 < M) (hs : Supported M R₀ (val U []))
    (ht : 0 < t) (hML : M < L) (hL : R₀+128*t < L) :
    spatialIntegral M L t (fieldDensity U) ≤
      ((L-M)^2/M^2)*spatialIntegral M L t (derivativeDensity U n) := by
  let P := (L-M)^2/M^2
  rw [spatialIntegral_radial_last hML.le (fieldDensity_continuous U),
    spatialIntegral_radial_last hML.le (derivativeDensity_continuous U n),
    ← intervalIntegral.integral_const_mul]
  have hContinuous {f : Fn} (hf : Continuous f) :
      Continuous (fun θ => ∫ a in (0:ℝ)..2*π, ∫ r in M..L, f (t,r,θ,a)) := by
    apply mean_cont
    unfold Function.uncurry
    exact mean_cont (f := fun p : ℝ × ℝ => fun r => f (t,r,p.1,p.2))
      (hf.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))) _ _
  apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
    ((hContinuous (fieldDensity_continuous U)).intervalIntegrable _ _)
    (((hContinuous (derivativeDensity_continuous U n)).const_mul P).intervalIntegrable _ _)
  intro θ hθ
  rw [← intervalIntegral.integral_const_mul]
  have hi {f : Fn} (hf : Continuous f) : Continuous (fun a => ∫ r in M..L, f (t,r,θ,a)) :=
    mean_cont (f := fun a r => f (t,r,θ,a))
      (hf.comp (continuous_const.prodMk (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)))) _ _
  apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((hi (fieldDensity_continuous U)).intervalIntegrable _ _)
    (((hi (derivativeDensity_continuous U n)).const_mul P).intervalIntegrable _ _)
  intro a _
  let u := fun r => val U [] (t,r,θ,a)
  let v := fun r => (U []).v (t,r,θ,a)
  let q := fun r => total U n (t,r,θ,a)^2
  have hU : Continuous u := by unfold u val; fun_prop
  have hV : Continuous v := by unfold v; fun_prop
  have hQ : Continuous q := by
    simp only [q,total_sq]
    exact (System.contSq (family U n)).comp (by fun_prop)
  have hz : u L = 0 := hs (t,L,θ,a) ⟨ht,hML,hθ,mem_univ _⟩ hL
  have hderiv (r) (hr : M < r) : HasDerivAt u (v r) r :=
    (hu.local_jet [] (show (t,r,θ,a) ∈ exterior M from ⟨ht,hr,hθ,mem_univ _⟩)).ur
  have hvp : (∫ r in M..L, (v r)^2) ≤ (M^2)⁻¹*(∫ r in M..L, q r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hML.le ((hV.pow 2).intervalIntegrable _ _)
      ((hQ.const_mul (M^2)⁻¹).intervalIntegrable _ _)
    intro r hr
    rw [← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hM)]
    have hq := scalar_size U ([] : Word) (n := n) (by simp) (t,r,θ,a)
    unfold size at hq
    have hvM := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hr.1.le 2) (sq_nonneg (v r))
    change ((U []).v (t,r,θ,a))^2*M^2 ≤ total U n (t,r,θ,a)^2
    dsimp only [v] at hvM
    change r^2*((U []).w (t,r,θ,a)^2+(U []).v (t,r,θ,a)^2)+
      (U []).q (t,r,θ,a)^2+(U []).b (t,r,θ,a)^2 ≤ total U n (t,r,θ,a)^2 at hq
    nlinarith only [hq,hvM,mul_nonneg (sq_nonneg r) (sq_nonneg ((U []).w (t,r,θ,a))),
      sq_nonneg ((U []).q (t,r,θ,a)),sq_nonneg ((U []).b (t,r,θ,a))]
  have hPt (r) (hr : r ∈ Icc M L) : u r ^ 2 ≤ (L-M)*(∫ s in M..L, v s ^ 2) := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 hU.continuousOn
      (fun s hs => hderiv s (hr.1.trans_lt hs.1)) (hV.intervalIntegrable _ _)
    rw [hz,zero_sub] at he
    have hn := intervalIntegral.abs_integral_le_integral_abs (f := v) (μ := volume) hr.2
    rw [he,abs_neg] at hn
    have hn' := hn.trans (intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
      (Eventually.of_forall (fun r => abs_nonneg (v r))) (hV.abs.intervalIntegrable _ _))
    have hCS : (∫ s in M..L, |v s|)^2 ≤ (L-M)*(∫ s in M..L, v s^2) := by
      simpa only [sq_abs] using radial_integral_cauchy_schwarz (f := fun s => |v s|)
        hML.le hV.abs (fun s => abs_nonneg (v s))
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hn' 2).trans hCS
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hML.le
    ((hU.pow 2).intervalIntegrable _ _) intervalIntegrable_const hPt
  rw [intervalIntegral.integral_const,smul_eq_mul,← mul_assoc] at hInt
  have hPoincare : (∫ r in M..L, (u r)^2) ≤ P*(∫ r in M..L, q r) := by
    refine hInt.trans ?_
    exact (mul_le_mul_of_nonneg_left hvp (by positivity : 0 ≤ (L-M)*(L-M))).trans_eq
      (by dsimp only [P]; ring)
  change (∫ r in M..L, sin θ*(u r)^2) ≤ P*(∫ r in M..L, sin θ*q r)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,mul_left_comm P]
  exact mul_le_mul_of_nonneg_left hPoincare (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le

theorem Tower.spatialIntegral_derivativeDensity_le {M L t : ℝ} {U : Fields} (n : ℕ)
    (h : Tower M U) (hM : 0 < M) (ht : 0 < t) (hL : M ≤ L) :
    spatialIntegral M L t (derivativeDensity U n) ≤ 8*System.slice (family U n) M L t := by
  change spatialIntegral M L t (derivativeDensity U n) ≤ 8*spatialIntegral M L t (System.E (family U n) M)
  rw [← spatialIntegral_scale]
  apply spatialIntegral_mono hL (derivativeDensity_continuous U n)
    ((System.contE (family U n) M).const_mul 8)
  intro r hr θ hθ a _
  simpa only [derivativeDensity,total_sq] using h.energy_lower hM n (t,r,θ,a)
    ⟨ht,hr.1,hθ,mem_univ _⟩


private def componentDensity (J : Fin 7 → Field) (i : Fin 7) (x : Event) : ℝ :=
  sin x.2.2.1*‖packed (lift (J i)) x‖^2

private theorem componentDensity_continuous {J : Fin 7 → Field} (i : Fin 7) (hj : Joint (J i)) :
    Continuous (componentDensity J i) := by
  have hc : Continuous (packed (lift (J i))) := by
    unfold packed Chart.lift
    have h : Continuous (fun x : Event => J i x.1 x.2.1 x.2.2.1) :=
      hj.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst))
    exact h.eval ((AddCircle.continuous_mk' (2*π)).comp continuous_snd.snd.snd)
  exact (Real.continuous_sin.comp continuous_snd.snd.fst).mul (hc.norm.pow 2)

/-- Squared spacetime \(L^2\) norm of a switch component with the
ordinary round-sphere area element. -/
def sourceComponentEnergy (M L : ℝ) (J : Fin 7 → Field) (i : Fin 7) : ℝ :=
  ∫ t in (0:ℝ)..2, spatialIntegral M L t (componentDensity J i)

set_option maxHeartbeats 1200000 in
/-- The area-element source energy is \(2\pi\) times the squared \(L^2\)
norm with the normalized azimuthal measure used in the mode estimates. -/
theorem sourceComponentEnergy_normalization {M R : ℝ} (hR : 0 ≤ R)
    {J : Fin 7 → Field} (i : Fin 7) (hj : Joint (J i)) :
    fullSize ((((volume : Measure ℝ).restrict (Icc 0 R)).prod
        ((volume : Measure ℝ).restrict (Icc 0 2))).prod polarArea)
      (fun p : (ℝ × ℝ) × ℝ => J i p.1.2 (M+p.1.1) (clampPolar p.2))^2 =
        (2*π)⁻¹*sourceComponentEnergy M (M+R) J i := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 R)
  let ν := (volume : Measure ℝ).restrict (Icc 0 2)
  let f := fun p : (ℝ × ℝ) × ℝ => meanSquare (J i p.1.2 (M+p.1.1) (clampPolar p.2))
  have hF : Continuous f := meanSquare_continuous.comp
    (hj.comp (continuous_fst.snd.prodMk ((continuous_const.add continuous_fst.fst).prodMk
      (continuous_subtype_val.comp (clampPolar.continuous.comp continuous_snd)))))
  have hPolar : polarArea.restrict (Icc 0 π) = polarArea :=
    Measure.restrict_eq_self_of_ae_mem (polarArea_ae_polarInterval.mono (fun _ hθ => Ioo_subset_Icc_self hθ))
  have hI : Integrable f ((μ.prod ν).prod polarArea) := by
    dsimp only [μ,ν]
    rw [← hPolar,Measure.prod_restrict,Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have hPolarInt (x t : ℝ) :
      (∫ θ, f ((x,t),θ) ∂polarArea) = (2*π)⁻¹*avg 0 (componentDensity J i) t (M+x) := by
    have he : (∫ θ, f ((x,t),θ) ∂polarArea) =
        ∫ θ in Ioo (0:ℝ) π, sin θ*meanSquare (J i t (M+x) θ) := by
      unfold polarArea
      rw [integral_withDensity_eq_integral_toReal_smul₀
        Real.continuous_sin.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with θ hθ
      have hθ₀ : 0 ≤ sin θ := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      have hclamp : (clampPolar θ : ℝ) = θ := by
        change (projIcc 0 π Real.pi_pos.le θ : ℝ) = θ
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self hθ)]
      simp only [f,ENNReal.toReal_ofReal hθ₀,smul_eq_mul,hclamp]
    rw [he,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le Real.pi_pos.le]
    unfold avg sphere
    simp only [zero_add]
    have hθ (θ : ℝ) :
        sin θ*meanSquare (J i t (M+x) θ) =
          (2*π)⁻¹*∫ a in (0:ℝ)..2*π, componentDensity J i (t,M+x,θ,a) := by
      unfold meanSquare
      change sin θ*((2*π)⁻¹*(∫ a in (0:ℝ)..2*π, ‖J i t (M+x) θ (a:Azimuth)‖^2)) =
        (2*π)⁻¹*(∫ a in (0:ℝ)..2*π, sin θ*‖J i t (M+x) θ (a:Azimuth)‖^2)
      rw [intervalIntegral.integral_const_mul]
      ring
    simp_rw [hθ,intervalIntegral.integral_const_mul]
  rw [fullSize_sq]
  change (∫ p, f p ∂(μ.prod ν).prod polarArea) = _
  rw [integral_prod f hI,integral_prod_symm (fun p : ℝ × ℝ => ∫ θ, f (p,θ) ∂polarArea)
    hI.integral_prod_left]
  simp_rw [hPolarInt]
  have hTranslate (t : ℝ) : (∫ x, avg 0 (componentDensity J i) t (M+x) ∂μ) =
      spatialIntegral M (M+R) t (componentDensity J i) := by
    dsimp only [μ]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_comp_add_left]
    simp only [spatialIntegral,add_zero]
  simp_rw [integral_const_mul,hTranslate,ν,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),sourceComponentEnergy]


/-- Taking the difference of the zeroth and spherical components costs
at most twice the sum of their squared cylinder norms. -/
theorem sourceComponentEnergy_sub {M L : ℝ} (hML : M ≤ L)
    {J : Fin 7 → Field} {i j : Fin 7} (hi : Joint (J i)) (hj : Joint (J j)) :
    sourceComponentEnergy M L (fun _ t r θ => J i t r θ-J j t r θ) 0 ≤
      2*(sourceComponentEnergy M L J i+sourceComponentEnergy M L J j) := by
  let K : Fin 7 → Field := fun _ t r θ => J i t r θ-J j t r θ
  have hK : Joint (K 0) := hi.sub hj
  have hCi := componentDensity_continuous i hi
  have hCj := componentDensity_continuous j hj
  have hBound (t : ℝ) :
      spatialIntegral M L t (componentDensity K 0) ≤
        2*(spatialIntegral M L t (componentDensity J i)+spatialIntegral M L t (componentDensity J j)) := by
    rw [← spatialIntegral_add hCi hCj,← spatialIntegral_scale]
    apply spatialIntegral_mono hML (componentDensity_continuous 0 hK) ((hCi.add hCj).const_mul 2)
    intro r _ θ hθ a _
    let A := lift (J i) t r θ a
    let B := lift (J j) t r θ a
    have hsq : ‖A-B‖^2 ≤ 2*(‖A‖^2+‖B‖^2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2).trans
        (by nlinarith only [sq_nonneg (‖A‖-‖B‖)])
    change sin θ*‖A-B‖^2 ≤ 2*(sin θ*‖A‖^2+sin θ*‖B‖^2)
    exact (mul_le_mul_of_nonneg_left hsq (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le).trans_eq (by ring)
  unfold sourceComponentEnergy
  change (∫ t in (0:ℝ)..2, spatialIntegral M L t (componentDensity K 0)) ≤ _
  rw [← intervalIntegral.integral_add ((spatialIntegral_continuous hCi M L).intervalIntegrable _ _)
    ((spatialIntegral_continuous hCj M L).intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((spatialIntegral_continuous (componentDensity_continuous 0 hK) M L).intervalIntegrable _ _)
    ((((spatialIntegral_continuous hCi M L).add (spatialIntegral_continuous hCj M L)).const_mul 2).intervalIntegrable _ _)
    (fun t _ => hBound t)

set_option maxHeartbeats 1700000 in
/-- Each cutoff source component, including the radial and the second time
and spherical derivatives, is controlled by the initial order-two frame
energies. The constant is independent of the solution. -/
theorem sourceComponentEnergy_bound {M L : ℝ} (hM : 0 < M) (hML : M < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R₀ : ℝ} {f g : Datum} {F : Field} {J : Fin 7 → Field}
      (U V : Fields), M ≤ R₀ → R₀+128*2 < L → Localized M R₀ f g →
      Chart.CauchySolution M f g F → Classical M F (U []) (V []) →
      Tower M U → Tower M V → SourceComponents M timeCutoff F J →
      ∀ i, sourceComponentEnergy M L J i ≤
        C*(System.slice (family U 2) M R₀ 0+System.slice (family V 2) M R₀ 0) := by
  obtain ⟨C,hC,hControl⟩ := sourceComponents_control hM L
  obtain ⟨D,hD,hSystem⟩ := Tower.system_uniform hM 2
  let P := (L-M)^2/M^2
  let B := (8*C*(1+P))*Real.exp (System.rate M D*2)
  refine ⟨2*B,by dsimp [B,P]; positivity,?_⟩
  intro R₀ f g F J U V hR hL hLoc hSol hClass hu hv hJ i
  obtain ⟨solU,solV⟩ := hClass.solutions hSol.equation
  obtain ⟨circU,circV⟩ := hClass.periodic
  obtain ⟨supU,supV⟩ := hClass.support hM hLoc hSol
  have hsu : Supported M R₀ (val U []) := fun x hx hout => supU _ hx.1 _ hx.2.1 hout _ hx.2.2.1 _
  have hsv : Supported M R₀ (val V []) := fun x hx hout => supV _ hx.1 _ hx.2.1 hout _ hx.2.2.1 _
  have huS := hSystem U hu
    (fun x hx => circU _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
    (fun x hx => solU.equation _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
  have hvS := hSystem V hv
    (fun x hx => circV _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
    (fun x hx => solV.equation _ hx.1 _ hx.2.1 _ hx.2.2.1 _)
  have hrate : 0 ≤ System.rate M D := by unfold System.rate; positivity
  have hEstimate (W : Fields) (hw : Tower M W) (hs : Supported M R₀ (val W []))
      (hc : System.Coupled (family W 2) M D) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 2) :
      System.slice (family W 2) M L t ≤ Real.exp (System.rate M D*2)*System.slice (family W 2) M R₀ 0 := by
    have h₀ : 0 ≤ System.slice (family W 2) M R₀ 0 := by
      apply intervalIntegral.integral_nonneg hR
      intro r hr
      exact sphere_nonneg (onSlice (System.contE (family W 2) M) 0)
        (fun θ hθ a => hc.positive hM le_rfl hr.1 hθ a) 0
    exact (hc.estimate hM (hw.initial_energy hs 2) hR ht.1.le (by linarith only [hL,ht.2])).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hrate)) h₀)
  let u0 := System.slice (family U 2) M R₀ 0
  let v0 := System.slice (family V 2) M R₀ 0
  have hBound (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 2) :
      spatialIntegral M L t (componentDensity J i) ≤ B*(u0+v0) := by
    let fU := fieldDensity U
    let fV := fieldDensity V
    let dU := derivativeDensity U 2
    let dV := derivativeDensity V 2
    have hfU := fieldDensity_continuous U
    have hfV := fieldDensity_continuous V
    have hdU := derivativeDensity_continuous U 2
    have hdV := derivativeDensity_continuous V 2
    have hp : spatialIntegral M L t (componentDensity J i) ≤
        spatialIntegral M L t (fun x => C*((fU x+dU x)+(fV x+dV x))) := by
      apply spatialIntegral_mono hML.le (componentDensity_continuous i (hJ.continuous i))
        (((hfU.add hdU).add (hfV.add hdV)).const_mul C)
      intro r hr θ hθ a ha
      let x : Event := (t,r,θ,a)
      have hx : x ∈ exterior M ∩ switchCylinder M L :=
        ⟨⟨ht.1,hr.1,hθ,mem_univ _⟩,
          ⟨Ioo_subset_Icc_self ht,Ioo_subset_Icc_self hr,Ioo_subset_Icc_self hθ,ha⟩⟩
      have hp := hControl U V hClass hu hv hJ i x hx
      refine (mul_le_mul_of_nonneg_left hp (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le).trans_eq ?_
      dsimp [x,fieldDensity,derivativeDensity,fU,fV,dU,dV]
      ring
    have hSum := spatialIntegral_add (M := M) (L := L) (t := t)
      (f := fun x => fU x+dU x) (g := fun x => fV x+dV x) (hfU.add hdU) (hfV.add hdV)
    rw [spatialIntegral_scale,hSum,spatialIntegral_add (f := fU) (g := dU) hfU hdU,
      spatialIntegral_add (f := fV) (g := dV) hfV hdV] at hp
    have hPn (W : Fields) (hw : Tower M W) (hs : Supported M R₀ (val W [])) :
        spatialIntegral M L t (fieldDensity W)+spatialIntegral M L t (derivativeDensity W 2) ≤
          (1+P)*spatialIntegral M L t (derivativeDensity W 2) := by
      have hp := hw.spatialIntegral_fieldDensity_le 2 hM hs ht.1 hML
        (by linarith only [hL,ht.2])
      dsimp only [P]
      linarith only [hp]
    have hP₀ : 0 ≤ 1+P := by dsimp [P]; positivity
    calc
      _ ≤ C*((spatialIntegral M L t fU+spatialIntegral M L t dU)+
          (spatialIntegral M L t fV+spatialIntegral M L t dV)) := hp
      _ ≤ C*((1+P)*spatialIntegral M L t dU+(1+P)*spatialIntegral M L t dV) :=
        mul_le_mul_of_nonneg_left (add_le_add (hPn U hu hsu) (hPn V hv hsv)) hC
      _ ≤ C*((1+P)*(8*System.slice (family U 2) M L t)+
          (1+P)*(8*System.slice (family V 2) M L t)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hu.spatialIntegral_derivativeDensity_le 2 hM ht.1 hML.le) hP₀)
          (mul_le_mul_of_nonneg_left (hv.spatialIntegral_derivativeDensity_le 2 hM ht.1 hML.le) hP₀)) hC
      _ = (8*C*(1+P))*(System.slice (family U 2) M L t+System.slice (family V 2) M L t) := by ring
      _ ≤ (8*C*(1+P))*(Real.exp (System.rate M D*2)*u0+Real.exp (System.rate M D*2)*v0) :=
        mul_le_mul_of_nonneg_left (add_le_add (hEstimate U hu hsu huS t ht)
          (hEstimate V hv hsv hvS t ht)) (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hi : (∫ t in (0:ℝ)..2, spatialIntegral M L t (componentDensity J i)) ≤
      ∫ _ in (0:ℝ)..2, B*(u0+v0) :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      ((spatialIntegral_continuous (componentDensity_continuous i (hJ.continuous i)) M L).intervalIntegrable _ _)
      intervalIntegrable_const hBound
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,← mul_assoc] at hi
  exact hi



end
end ExtremalKerr.Chart.Energy.Frame

namespace ExtremalKerr
noncomputable section
open Chart.Energy Chart.Energy.Frame
attribute [local instance] positivePeriod

/-- The source estimate for the source obtained from an actual localized
geometric scalar Cauchy solution. -/
theorem Solves.sourceComponentEnergy_bound {M L : ℝ} (hM : 0 < M) (hML : M < L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient} (_ : Solves M f g u v),
        M ≤ R₀ → R₀+128*2 < L → Localized M R₀ f g →
        ∀ i, sourceComponentEnergy M L (switchedSource M u v) i ≤
          C*(System.slice (family u.fields 2) M R₀ 0+System.slice (family v.fields 2) M R₀ 0) := by
  obtain ⟨C,hC,hBound⟩ := Chart.Energy.Frame.sourceComponentEnergy_bound hM hML
  refine ⟨C,hC,?_⟩
  intro R₀ f g u v h hR hL hLoc
  exact hBound u.fields v.fields hR hL hLoc h.classical (Smooth.classical_field u v M)
    (Smooth.tower M u) (Smooth.tower M v) (Smooth.regular u v M).source_spec


open Real Set AngularSpectral MeasureTheory

/-- In the normalization used by the dyadic estimate, the three squared
source norms together are bounded by the initial order-two frame energy. -/
theorem Solves.dyadicSource_norms_bound {M R : ℝ} (hM : 0 < M) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R₀ : ℝ} {f g : Datum} {u v : Smooth Ambient} (_ : Solves M f g u v),
        M ≤ R₀ → R₀+128*2 < M+R → Localized M R₀ f g →
        let μ := (((volume : Measure ℝ).restrict (Icc 0 R)).prod
          ((volume : Measure ℝ).restrict (Icc 0 2))).prod polarArea
        let L2 := fun A : Field => fullSize μ
          (fun p : (ℝ × ℝ) × ℝ => A p.1.2 (M+p.1.1) (clampPolar p.2))
        let J := switchedSource M u v
        (L2 (J 2))^2+(L2 (J 3))^2+(L2 (fun t r θ => J 0 t r θ-J 6 t r θ))^2 ≤
          C*(System.slice (family u.fields 2) M R₀ 0+System.slice (family v.fields 2) M R₀ 0) := by
  obtain ⟨C,hC,hBound⟩ := Solves.sourceComponentEnergy_bound hM (lt_add_of_pos_right M hR)
  let k := (2*π:ℝ)⁻¹
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  refine ⟨k*(6*C),mul_nonneg hk (mul_nonneg (by norm_num) hC),?_⟩
  intro R₀ f g u v h hR₀ hL hLoc μ L2 J
  let K : Fin 7 → Field := fun _ t r θ => J 0 t r θ-J 6 t r θ
  have hJ := (Smooth.regular u v M).source_spec
  have hK : Joint (K 0) := (hJ.continuous 0).sub (hJ.continuous 6)
  have hab := hBound h hR₀ hL hLoc
  have h0 := hab 0
  have h2 := hab 2
  have h3 := hab 3
  have h6 := hab 6
  have hSub := sourceComponentEnergy_sub (M := M) (L := M+R) (le_add_of_nonneg_right hR.le)
    (hJ.continuous 0) (hJ.continuous 6)
  have hn₂ : L2 (J 2)^2 = k*sourceComponentEnergy M (M+R) J 2 :=
    sourceComponentEnergy_normalization hR.le 2 (hJ.continuous 2)
  have hn₃ : L2 (J 3)^2 = k*sourceComponentEnergy M (M+R) J 3 :=
    sourceComponentEnergy_normalization hR.le 3 (hJ.continuous 3)
  have hnK : L2 (K 0)^2 = k*sourceComponentEnergy M (M+R) K 0 :=
    sourceComponentEnergy_normalization hR.le 0 hK
  change L2 (J 2)^2+L2 (J 3)^2+L2 (K 0)^2 ≤ _
  rw [hn₂,hn₃,hnK,← mul_add,← mul_add,mul_assoc k]
  apply mul_le_mul_of_nonneg_left _ hk
  change sourceComponentEnergy M (M+R) K 0 ≤
    2*(sourceComponentEnergy M (M+R) J 0+sourceComponentEnergy M (M+R) J 6) at hSub
  dsimp only [J] at hSub ⊢
  linarith only [hSub,h0,h2,h3,h6]

end
end ExtremalKerr