import ExtremalKerr.Angular
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Simplicity of the regular polar eigenfunction at fixed azimuthal index. -/

namespace ExtremalKerr.Radial
noncomputable section
open Complex Set MeasureTheory Filter
open scoped Real

variable {M m : ℝ} {ζ Λ : ℂ} {f df g dg : ℝ → ℂ}

private theorem polar_wronskian_zero (hf : Eigenfunction M m ζ Λ f df)
    (hg : Eigenfunction M m ζ Λ g dg) :
    ∀ t ∈ Ioo 0 π, f t*angularMomentum dg t - angularMomentum df t*g t = 0 := by
  let W := fun t => f t*angularMomentum dg t - angularMomentum df t*g t
  have hd (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt W 0 t := by
    convert ((hf.first t ht).mul (hg.equation t ht)).sub
      ((hf.equation t ht).mul (hg.first t ht)) using 1
    unfold angularMomentum
    ring
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (s := Ioo 0 π) (f := W) isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv)
  have hsin : Continuous (fun t : ℝ => (Real.sin t:ℂ)) := continuous_ofReal.comp Real.continuous_sin
  have hw : ContinuousOn W (Icc 0 π) :=
    (hf.cont.mul (hsin.continuousOn.mul hg.dcont)).sub
      ((hsin.continuousOn.mul hf.dcont).mul hg.cont)
  have hclosure : closure (Ioo 0 π) = Icc 0 π := closure_Ioo Real.pi_pos.ne
  have hc' := ContinuousWithinAt.eqOn_const_closure (c := c)
    (fun t ht => (hw t (hclosure ▸ ht)).mono Ioo_subset_Icc_self) hc
  have h0 : (0:ℝ) ∈ closure (Ioo 0 π) := by
    rw [hclosure]
    exact ⟨le_rfl,Real.pi_pos.le⟩
  have hc₀ : c = 0 := by simpa [W,angularMomentum] using (hc' h0).symm
  intro t ht
  exact (hc t ht).trans hc₀

/-- At a fixed complex frequency and separation value the regular polar
boundary conditions leave a one-dimensional space of eigenfunctions. -/
theorem Eigenfunction.proportional (hf : Eigenfunction M m ζ Λ f df)
    (hg : Eigenfunction M m ζ Λ g dg) :
    ∃ c : ℂ, EqOn g (fun t => c*f t) (Ioo 0 π) := by
  have hnonzero : ∃ a ∈ Ioo 0 π, f a ≠ 0 := by
    by_contra! h
    have hZ : ∀ᵐ t ∂polarMeasure, mass f t = 0 := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 π)
        measurableSet_Ioo] with t ht
      simp [mass,h t ht]
    have hI : (∫ t, mass f t ∂polarMeasure) = 0 := by
      rw [integral_congr_ae hZ,integral_zero]
    rw [hf.normalized] at hI
    exact one_ne_zero hI
  obtain ⟨a,ha,hfa⟩ := hnonzero
  let c := g a/f a
  refine ⟨c,fun b hb => ?_⟩
  let P := angularMomentum df
  let Q := angularMomentum dg
  let u := fun t : ℝ => (g t-c*f t,Q t-c*P t)
  let s := fun t : ℝ => (Real.sin t:ℂ)
  let q := angularRhs M m ζ Λ
  have hu₀ : u a = 0 := by
    have hEq := sub_eq_zero.mp (polar_wronskian_zero hf hg a ha)
    have hQ : Q a = c*P a := by
      change Q a = g a/f a * P a
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hfa).2
      change f a*Q a = P a*g a at hEq
      linear_combination hEq
    change (g a-c*f a,Q a-c*P a) = (0,0)
    rw [hQ,sub_self]
    simp only [c,div_mul_cancel₀ _ hfa,sub_self]
  have hs : ∀ t ∈ Ioo 0 π, s t ≠ 0 :=
    fun t ht => ofReal_ne_zero.mpr (sin_range ht).1.ne'
  let du := fun t : ℝ => ((s t)⁻¹*(u t).2, q t*(u t).1)
  have hder (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt u (du t) t := by
    have h := ((hg.first t ht).sub ((hf.first t ht).const_mul c)).prodMk
      ((hg.equation t ht).sub ((hf.equation t ht).const_mul c))
    refine h.congr_deriv (Prod.ext ?_ ?_)
    · symm
      change (s t)⁻¹*(s t*dg t-c*(s t*df t)) = _
      rw [mul_left_comm c (s t),← mul_sub,← mul_assoc,inv_mul_cancel₀ (hs t ht),one_mul]
    · change _ = q t*(g t-c*f t)
      ring
  let e := fun t : ℝ => a+(b-a)*t
  have he₀ : e 0 = a := by simp [e]
  have he₁ : e 1 = b := by dsimp [e]; ring
  have heD (t : ℝ) : HasDerivAt e (b-a) t := by
    simpa [e] using (((hasDerivAt_id t).const_mul (b-a)).const_add a)
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : e t ∈ Ioo 0 π := by
    have hE : e t = (1-t) • a + t • b := by simp [e,smul_eq_mul]; ring
    rw [hE]
    exact (convex_Ioo 0 π) ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hec : Continuous e := continuous_iff_continuousAt.mpr (fun t => (heD t).continuousAt)
  have hsc : Continuous s := continuous_ofReal.comp Real.continuous_sin
  have hqc : ContinuousOn q (Ioo 0 π) := by
    have hSin : ContinuousOn Real.sin (Ioo 0 π) := Real.continuous_sin.continuousOn
    have h1 := (continuousOn_const.div hSin (fun t ht => (sin_range ht).1.ne') :
      ContinuousOn (fun t : ℝ => m^2/Real.sin t) (Ioo 0 π))
    exact (continuous_ofReal.continuousOn.comp h1 (mapsTo_univ _ _)).add
      ((hsc.continuousOn.pow 3).const_mul _) |>.sub (hsc.continuousOn.const_mul _)
  let K := Icc (0:ℝ) 1
  let d := fun t => max ‖(s (e t))⁻¹‖ ‖q (e t)‖
  have hdc : ContinuousOn d K := by
    have h1 : ContinuousOn (fun t => ‖(s (e t))⁻¹‖) K :=
      ((hsc.comp hec).continuousOn.inv₀ (fun t ht => hs (e t) (he t ht))).norm
    have h2 : ContinuousOn (fun t => ‖q (e t)‖) K := (hqc.comp hec.continuousOn he).norm
    exact continuous_max.continuousOn.comp (h1.prodMk h2) (mapsTo_univ _ _)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hdc
  let v := fun t => u (e t)
  let dv := fun t => (b-a) • du (e t)
  have hV (t : ℝ) (ht : t ∈ K) : HasDerivAt v (dv t) t := (hder (e t) (he t ht)).scomp t (heD t)
  have hbound (t : ℝ) (ht : t ∈ Ico 0 1) : ‖dv t‖ ≤ (|b-a| * B)*‖v t‖ := by
    have hBt : d t ≤ B := hB (mem_image_of_mem _ (Ico_subset_Icc_self ht))
    have hB₀ : 0 ≤ B := ((norm_nonneg _).trans (le_max_left _ _)).trans hBt
    change ‖(b-a) • du (e t)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    change max ‖(s (e t))⁻¹*(u (e t)).2‖ ‖q (e t)*(u (e t)).1‖ ≤ B * ‖u (e t)‖
    rw [norm_mul,norm_mul]
    exact max_le
      (mul_le_mul ((le_max_left _ _).trans hBt) (norm_snd_le _) (norm_nonneg _) hB₀)
      (mul_le_mul ((le_max_right _ _).trans hBt) (norm_fst_le _) (norm_nonneg _) hB₀)
  have hvc : ContinuousOn v K := fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hva : v 0 = 0 := by simpa only [v,he₀] using hu₀
  have hvb := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hvc
    (fun t ht => (hV t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hva hbound 1 ⟨zero_le_one,le_rfl⟩
  have h1 : u b = 0 := by simpa only [v,he₁] using hvb
  exact sub_eq_zero.mp (congrArg Prod.fst h1)

end
end ExtremalKerr.Radial
