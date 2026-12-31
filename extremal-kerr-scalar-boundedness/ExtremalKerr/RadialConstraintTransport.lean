import ExtremalKerr.AmbientWaveCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Preservation of the first-order gradient constraints along the
stationary radial transport curves. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

private theorem derivative_along_radial_curve (u : Smooth Ambient)
    (z : ℝ × ℝ × ℝ) {τ : ℝ → ℝ} {s v : ℝ} (hτ : HasDerivAt τ v s) :
    HasDerivAt (fun r => u.val (τ r,r,z))
      (v*(u.act .T).val (τ s,s,z)+(u.act .R).val (τ s,s,z)) s := by
  let y : Ambient := (τ s,s,z)
  have hv : (v,1,0,0,0) = v•vector .T y+vector .R y := by
    simp [vector,Prod.smul_mk,Prod.mk_add_mk]
  have hc : HasDerivAt (fun r => (τ r,r,z)) (v,1,0,0,0) s :=
    hτ.prodMk ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z))
  rw [hv] at hc
  have hd := (u.gradient y).comp_hasDerivAt s hc
  change HasDerivAt (fun r => u.val (τ r,r,z))
    (fderiv ℝ u.val y (v•vector .T y+vector .R y)) s at hd
  rw [map_add,map_smul,smul_eq_mul] at hd
  exact hd

/-- The triangular gradient-constraint system preserves zero constraints.
The radial characteristic is parametrized by radius using the integral
of the reciprocal drift speed. -/
theorem stationaryRadial_constraints_zero (c : Smooth Ambient) (e : Fin 4 → Smooth Ambient)
    (b : Fin 4 → Ambient → ℝ)
    (hstat : ∀ y : Ambient, ∀ t : ℝ, c.val (t,y.2) = c.val y)
    (hpos : ∀ y, 0 < c.val y) (hlt : ∀ y, c.val y < 1)
    (hb : ∀ y, b 0 y = (c.act .R).val y)
    (he : ∀ i y, ((e i).act .T).val y-c.val y*((e i).act .R).val y = b i y*(e 0).val y)
    (hinit : ∀ i (r : ℝ) (z : ℝ × ℝ × ℝ), (e i).val (0,r,z) = 0) :
    ∀ i (y : Ambient), (e i).val y = 0 := by
  rintro i ⟨t,r,z⟩
  let k (s : ℝ) := c.val (0,s,z)
  have hk : Continuous k := c.property.continuous.comp (by
    show Continuous (fun s : ℝ => (0,s,z))
    fun_prop)
  have hkpos (s : ℝ) : 0 < k s := hpos (0,s,z)
  have hkInv : Continuous (fun s => (k s)⁻¹) := hk.inv₀ (fun s => (hkpos s).ne')
  let Φ (s : ℝ) := ∫ q in r..s, (k q)⁻¹
  have hΦ (s : ℝ) : HasDerivAt Φ (k s)⁻¹ s :=
    intervalIntegral.integral_hasDerivAt_right (hkInv.intervalIntegrable r s)
      (hkInv.stronglyMeasurableAtFilter _ _) hkInv.continuousAt
  have hΦr : Φ r = 0 := intervalIntegral.integral_same
  let L := r-(|t|+1)
  let R := r+(|t|+1)
  have hL : L ≤ r := by dsimp [L]; linarith [abs_nonneg t]
  have hR : r ≤ R := by dsimp [R]; linarith [abs_nonneg t]
  have hInt {a b : ℝ} (hab : a ≤ b) : b-a ≤ ∫ q in a..b, (k q)⁻¹ := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := (1:ℝ))) (hkInv.intervalIntegrable a b)
      (fun s _ => show (1:ℝ) ≤ (k s)⁻¹ from by
        rw [← one_div,le_div_iff₀ (hkpos s),one_mul]
        exact (hlt (0,s,z)).le)
    rwa [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hm
  have hΦL : Φ L ≤ t := by
    calc
      Φ L = -(∫ q in L..r, (k q)⁻¹) := intervalIntegral.integral_symm L r
      _ ≤ -(r-L) := neg_le_neg (hInt hL)
      _ ≤ t := by dsimp [L]; linarith [neg_abs_le t]
  have hΦR : t ≤ Φ R :=
    (show t ≤ R-r by dsimp [R]; linarith [le_abs_self t]).trans (hInt hR)
  have hΦc : Continuous Φ := continuous_iff_continuousAt.mpr fun s => (hΦ s).continuousAt
  obtain ⟨r₀,_,hr₀Φ⟩ := intermediate_value_Icc (hL.trans hR) hΦc.continuousOn ⟨hΦL,hΦR⟩
  let a := min r r₀
  let b₀ := max r r₀
  have hre : r ∈ Icc a b₀ := ⟨min_le_left _ _,le_max_left _ _⟩
  have hr₀e : r₀ ∈ Icc a b₀ := ⟨min_le_right _ _,le_max_right _ _⟩
  let τ (s : ℝ) := t-Φ s
  have hτ (s : ℝ) : HasDerivAt τ (-(k s)⁻¹) s := by
    have hd : HasDerivAt τ (0-(k s)⁻¹) s := (hasDerivAt_const s t).sub (hΦ s)
    rwa [zero_sub] at hd
  let path (s : ℝ) : Ambient := (τ s,s,z)
  have hpath_left : path r = (t,r,z) := by simp [path,τ,hΦr]
  have hpath_right : path r₀ = (0,r₀,z) := by simp [path,τ,hr₀Φ]
  have hc (s : ℝ) : c.val (path s) = k s := hstat (0,s,z) (τ s)
  have hc' (s : ℝ) : HasDerivAt (fun q => c.val (path q)) ((c.act .R).val (path s)) s := by
    simpa only [c.act_time_stationary hstat,mul_zero,zero_add] using
      derivative_along_radial_curve c z (hτ s)
  have he' (j : Fin 4) (s : ℝ) :
      HasDerivAt (fun q => (e j).val (path q)) (-(k s)⁻¹*(b j (path s)*(e 0).val (path s))) s := by
    apply (derivative_along_radial_curve (e j) z (hτ s)).congr_deriv
    change -(k s)⁻¹*((e j).act .T).val (path s)+((e j).act .R).val (path s) = _
    have hT : ((e j).act .T).val (path s) =
        k s*((e j).act .R).val (path s)+b j (path s)*(e 0).val (path s) := by
      have h := he j (path s)
      rw [hc] at h
      linarith only [h]
    rw [hT]
    field_simp [(hkpos s).ne']
    ring
  let g (s : ℝ) := c.val (path s)*(e 0).val (path s)
  have hg' (s : ℝ) : HasDerivAt g 0 s := by
    apply ((hc' s).mul (he' 0 s)).congr_deriv
    rw [hc,hb]
    field_simp [(hkpos s).ne']
    ring
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg' s).continuousAt
  have hconstant := constant_of_has_deriv_right_zero
    (a := a) (b := b₀) hg.continuousOn (fun s _ => (hg' s).hasDerivWithinAt)
  have hgr₀ : g r₀ = 0 := by simp [g,hpath_right,hinit]
  have he₀ (s : ℝ) (hs : s ∈ Icc a b₀) : (e 0).val (path s) = 0 := by
    have hh : g s = 0 := (hconstant s hs).trans ((hconstant r₀ hr₀e).symm.trans hgr₀)
    exact (mul_eq_zero.mp hh).resolve_left (hpos _).ne'
  have hcont : Continuous (fun s => (e i).val (path s)) :=
    continuous_iff_continuousAt.mpr fun s => (he' i s).continuousAt
  have hresult := constant_of_has_deriv_right_zero
    (a := a) (b := b₀) hcont.continuousOn (fun s hs => by
      have hd := (he' i s).hasDerivWithinAt (s := Ici s)
      simpa only [he₀ s (Ico_subset_Icc_self hs),mul_zero] using hd)
  have hf := (hresult r hre).trans (hresult r₀ hr₀e).symm
  rw [hpath_left,hpath_right,hinit] at hf
  exact hf

/-- The forward constraint argument only uses the transport equation at
positive times along a characteristic with its angular coordinates fixed. -/
theorem stationaryRadial_constraints_zero_future (c : Smooth Ambient) (e : Fin 4 → Smooth Ambient)
    (b : Fin 4 → Ambient → ℝ) (z : ℝ × ℝ × ℝ)
    (hstat : ∀ y : Ambient, ∀ t : ℝ, c.val (t,y.2) = c.val y)
    (hpos : ∀ y, 0 < c.val y) (hlt : ∀ y, c.val y < 1)
    (hb : ∀ y, b 0 y = (c.act .R).val y)
    (he : ∀ i t r, 0 < t →
      ((e i).act .T).val (t,r,z)-c.val (t,r,z)*((e i).act .R).val (t,r,z) =
        b i (t,r,z)*(e 0).val (t,r,z))
    (hinit : ∀ i (r : ℝ), (e i).val (0,r,z) = 0) :
    ∀ i t r, 0 ≤ t → (e i).val (t,r,z) = 0 := by
  intro i t r ht
  let k (s : ℝ) := c.val (0,s,z)
  have hk : Continuous k := c.property.continuous.comp (by
    show Continuous (fun s : ℝ => (0,s,z))
    fun_prop)
  have hkpos (s : ℝ) : 0 < k s := hpos (0,s,z)
  have hkInv : Continuous (fun s => (k s)⁻¹) := hk.inv₀ (fun s => (hkpos s).ne')
  let Φ (s : ℝ) := ∫ q in r..s, (k q)⁻¹
  have hΦ (s : ℝ) : HasDerivAt Φ (k s)⁻¹ s :=
    intervalIntegral.integral_hasDerivAt_right (hkInv.intervalIntegrable r s)
      (hkInv.stronglyMeasurableAtFilter _ _) hkInv.continuousAt
  have hΦr : Φ r = 0 := intervalIntegral.integral_same
  have hΦmono : StrictMono Φ := strictMono_of_deriv_pos (fun s => by
    rw [(hΦ s).deriv]
    exact inv_pos.mpr (hkpos s))
  let R := r+t+1
  have hR : r ≤ R := by dsimp [R]; linarith
  have hΦR : t ≤ Φ R := by
    have hInt := intervalIntegral.integral_mono_on (μ := volume) hR
      (intervalIntegrable_const (c := (1:ℝ))) (hkInv.intervalIntegrable r R)
      (fun s _ => show (1:ℝ) ≤ (k s)⁻¹ from by
        rw [← one_div,le_div_iff₀ (hkpos s),one_mul]
        exact (hlt (0,s,z)).le)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hInt
    exact (by dsimp [R]; linarith : t ≤ R-r).trans hInt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.mpr fun s => (hΦ s).continuousAt
  obtain ⟨r₀,hr₀,hr₀Φ⟩ := intermediate_value_Icc hR hΦc.continuousOn
    ⟨hΦr.trans_le ht,hΦR⟩
  let τ (s : ℝ) := t-Φ s
  have hτ (s : ℝ) : HasDerivAt τ (-(k s)⁻¹) s := by
    have hd : HasDerivAt τ (0-(k s)⁻¹) s := (hasDerivAt_const s t).sub (hΦ s)
    rwa [zero_sub] at hd
  let path (s : ℝ) : Ambient := (τ s,s,z)
  have hpath_left : path r = (t,r,z) := by simp [path,τ,hΦr]
  have hpath_right : path r₀ = (0,r₀,z) := by simp [path,τ,hr₀Φ]
  have hτpos (s : ℝ) (hs : s ∈ Ico r r₀) : 0 < τ s :=
    sub_pos.mpr ((hΦmono hs.2).trans_le hr₀Φ.le)
  have hc (s : ℝ) : c.val (path s) = k s := hstat (0,s,z) (τ s)
  have hc' (s : ℝ) : HasDerivAt (fun q => c.val (path q)) ((c.act .R).val (path s)) s := by
    simpa only [c.act_time_stationary hstat,mul_zero,zero_add] using
      derivative_along_radial_curve c z (hτ s)
  have he' (j : Fin 4) (s : ℝ) (hs : s ∈ Ico r r₀) :
      HasDerivAt (fun q => (e j).val (path q)) (-(k s)⁻¹*(b j (path s)*(e 0).val (path s))) s := by
    apply (derivative_along_radial_curve (e j) z (hτ s)).congr_deriv
    change -(k s)⁻¹*((e j).act .T).val (path s)+((e j).act .R).val (path s) = _
    have hT : ((e j).act .T).val (path s) =
        k s*((e j).act .R).val (path s)+b j (path s)*(e 0).val (path s) := by
      have h := he j (τ s) s (hτpos s hs)
      change ((e j).act .T).val (path s)-c.val (path s)*((e j).act .R).val (path s) =
        b j (path s)*(e 0).val (path s) at h
      rw [hc] at h
      linarith only [h]
    rw [hT]
    field_simp [(hkpos s).ne']
    ring
  let g (s : ℝ) := c.val (path s)*(e 0).val (path s)
  have hg' (s : ℝ) (hs : s ∈ Ico r r₀) : HasDerivAt g 0 s := by
    apply ((hc' s).mul (he' 0 s hs)).congr_deriv
    rw [hc,hb]
    field_simp [(hkpos s).ne']
    ring
  have hpath : Continuous path := by
    dsimp only [path,τ]
    exact (continuous_const.sub hΦc).prodMk (continuous_id.prodMk continuous_const)
  have hg : Continuous g :=
    (c.property.continuous.comp hpath).mul ((e 0).property.continuous.comp hpath)
  have hconstant := constant_of_has_deriv_right_zero
    (a := r) (b := r₀) hg.continuousOn (fun s hs => (hg' s hs).hasDerivWithinAt)
  have hgr₀ : g r₀ = 0 := by simp [g,hpath_right,hinit]
  have he₀ (s : ℝ) (hs : s ∈ Icc r r₀) : (e 0).val (path s) = 0 := by
    have hh : g s = 0 := (hconstant s hs).trans ((hconstant r₀ ⟨hr₀.1,le_rfl⟩).symm.trans hgr₀)
    exact (mul_eq_zero.mp hh).resolve_left (hpos _).ne'
  have hcont : Continuous (fun s => (e i).val (path s)) := (e i).property.continuous.comp hpath
  have hresult := constant_of_has_deriv_right_zero
    (a := r) (b := r₀) hcont.continuousOn (fun s hs => by
      have hd := (he' i s hs).hasDerivWithinAt (s := Ici s)
      simpa only [he₀ s (Ico_subset_Icc_self hs),mul_zero] using hd)
  have hf := (hresult r ⟨le_rfl,hr₀.1⟩).trans (hresult r₀ ⟨hr₀.1,le_rfl⟩).symm
  rw [hpath_left,hpath_right,hinit] at hf
  exact hf

end
end ExtremalKerr.Chart.Energy.Frame
