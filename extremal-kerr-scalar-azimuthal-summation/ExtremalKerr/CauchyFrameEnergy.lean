
import ExtremalKerr.CauchyTimeJets
import ExtremalKerr.FiniteTimeSourceEnergy

/-! Order-two initial energies in terms of the geometric Cauchy data. -/

namespace ExtremalKerr
noncomputable section
open Real Set Chart Chart.Energy Chart.Energy.Frame AngularSpectral
open scoped BigOperators

abbrev SpatialWords (n : ℕ) := {s : SpatialWord // s.length ≤ n}

instance : Fintype SpatialDir := Fintype.ofFinite _
instance (n : ℕ) : Fintype (SpatialWords n) := (List.finite_length_le SpatialDir n).fintype

private def jetSquares (n : ℕ) (f g : Chart.Energy.Point → ℝ) (p : Chart.Energy.Point) : ℝ :=
  ∑ s : SpatialWords n, ((spatialIterate f s.val p)^2+(spatialIterate g s.val p)^2)

private def datumSquares (f g : Datum) (p : Chart.Energy.Point) : ℝ :=
  jetSquares 3 (datumRe f) (datumIm f) p+jetSquares 2 (datumRe g) (datumIm g) p

/-- Squared product-frame Sobolev norm of the displacement and normal datum on a compact collar. -/
def cauchyFrameEnergy (M R : ℝ) (f g : Datum) : ℝ :=
  ∫ r in M..R, ∫ θ in (0:ℝ)..π, ∫ a in (0:ℝ)..2*π, sin θ*datumSquares f g (r,θ,a)

private theorem jetSquares_nonneg (n : ℕ) (f g : Chart.Energy.Point → ℝ) (p : Chart.Energy.Point) :
    0 ≤ jetSquares n f g p :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem jetSquares_control {n : ℕ} {s : SpatialWord} (hs : s.length ≤ n)
    (f g : Chart.Energy.Point → ℝ) (p : Chart.Energy.Point) :
    (spatialIterate f s p)^2+(spatialIterate g s p)^2 ≤ jetSquares n f g p :=
  Finset.single_le_sum (f := fun j : SpatialWords n =>
    (spatialIterate f j.val p)^2+(spatialIterate g j.val p)^2)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.mem_univ (⟨s,hs⟩ : SpatialWords n))

private theorem datumSquares_nonneg (f g : Datum) (p : Chart.Energy.Point) : 0 ≤ datumSquares f g p :=
  add_nonneg (jetSquares_nonneg ..) (jetSquares_nonneg ..)

theorem cauchyFrameEnergy_nonneg {M R : ℝ} (hR : M ≤ R) (f g : Datum) :
    0 ≤ cauchyFrameEnergy M R f g := by
  unfold cauchyFrameEnergy
  apply intervalIntegral.integral_nonneg hR
  intro r _
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro θ hθ
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun a _ =>
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) (datumSquares_nonneg f g (r,θ,a))

private theorem datumSquares_control (f g : Datum) (p : Chart.Energy.Point) :
    (∀ s : SpatialWord, s.length ≤ 3 → |spatialIterate (datumRe f) s p| ≤ √(datumSquares f g p) ∧
      |spatialIterate (datumIm f) s p| ≤ √(datumSquares f g p)) ∧
    (∀ s : SpatialWord, s.length ≤ 2 → |spatialIterate (datumRe g) s p| ≤ √(datumSquares f g p) ∧
      |spatialIterate (datumIm g) s p| ≤ √(datumSquares f g p)) := by
  have bound (a b : ℝ) (h : a^2+b^2 ≤ datumSquares f g p) :
      |a| ≤ √(datumSquares f g p) ∧ |b| ≤ √(datumSquares f g p) :=
    ⟨Real.abs_le_sqrt (le_trans (le_add_of_nonneg_right (sq_nonneg b)) h),
      Real.abs_le_sqrt (le_trans (le_add_of_nonneg_left (sq_nonneg a)) h)⟩
  exact ⟨fun s hs => bound _ _ ((jetSquares_control hs _ _ _).trans
      (le_add_of_nonneg_right (jetSquares_nonneg ..))),
    fun s hs => bound _ _ ((jetSquares_control hs _ _ _).trans
      (le_add_of_nonneg_left (jetSquares_nonneg ..)))⟩

private theorem abs_mul_unit_le {c x d : ℝ} (hc : |c| ≤ 1) (hx : |x| ≤ d) : |c*x| ≤ d := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg x) hc).trans hx

private theorem initial_scalar_energy_le {M R : ℝ} (hM : 0 < M) {U : Fields}
    (h : Tower M U) (l : Word) {p : Chart.Energy.Point} (hp : p ∈ sliceInterior M) (hR : p.1 ≤ R)
    {d : ℝ} (hd : 0 ≤ d) (hval : ∀ i : Dir, |val U (i::l) (0,p)| ≤ d) :
    (U l).E M (0,p) ≤ sin p.2.1*(4*(R+M)^2+2*(R^2+M^2)+4*M+4)*(3*d)^2 := by
  let x : Event := (0,p)
  have a (i : Dir) := h.derivative_at_zero i l hp
  have ht : |(U l).w x| ≤ d := by rw [← show val U (.T::l) x = (U l).w x from a .T]; exact hval .T
  have hr : |(U l).v x| ≤ d := by rw [← show val U (.R::l) x = (U l).v x from a .R]; exact hval .R
  have hz : |(U l).p x| ≤ d := by rw [← show val U (.Z::l) x = (U l).p x from a .Z]; exact hval .Z
  have hq_eq := time_zero_eq (fun _ hy => h.polar l hy) hp
    (by fun_prop : Continuous (fun t => (U l).q (t,p)))
    (by unfold polarValue val; fun_prop)
  have hb_eq := time_zero_eq (fun _ hy => h.azimuth l hy) hp
    (by fun_prop : Continuous (fun t => (U l).b (t,p)))
    (by unfold azimuthValue val; fun_prop)
  have hq : |(U l).q x| ≤ 2*d := by
    change |(U l).q (0,p)| ≤ _
    rw [hq_eq]
    have hX := abs_mul_unit_le (abs_cos_le_one p.2.2) (hval .X)
    have hY := abs_mul_unit_le (abs_sin_le_one p.2.2) (hval .Y)
    exact (abs_add_le _ _).trans (by linarith only [hX,hY])
  have hb : |(U l).b x| ≤ 3*d := by
    change |(U l).b (0,p)| ≤ _
    rw [hb_eq]
    have hX := abs_mul_unit_le (abs_sin_le_one p.2.2) (hval .X)
    have hY := abs_mul_unit_le (abs_cos_le_one p.2.2) (hval .Y)
    have hdiff : |cos p.2.2 * val U (.Y::l) (0,p) - sin p.2.2 * val U (.X::l) (0,p)| ≤ 2*d := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [hX,hY])
    have hXY := abs_mul_unit_le (abs_cos_le_one p.2.1) hdiff
    have hZ := abs_mul_unit_le (abs_sin_le_one p.2.1) (hval .Z)
    exact (abs_add_le _ _).trans (by linarith only [hXY,hZ])
  let D := 3*d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have sq {w : ℝ} (hw : |w| ≤ D) : w^2 ≤ D^2 := by
    rw [← sq_abs w]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have prod {u v : ℝ} (hu : |u| ≤ D) (hv : |v| ≤ D) : |u*v| ≤ D^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hu hv (abs_nonneg _) hD
  have hr' : M ≤ p.1 := hp.1.le
  have hrpos := hM.trans_le hr'
  have hA : 0 ≤ timeCoeff M p.1 p.2.1 := (Chart.timeCoeff_pos hM hr' _).le
  have hR2 : p.1^2 ≤ R^2 := pow_le_pow_left₀ hrpos.le hR 2
  have hA' : timeCoeff M p.1 p.2.1 ≤ (R+M)^2 := by
    unfold timeCoeff rho2
    nlinarith only [hR2,mul_le_of_le_one_right (sq_nonneg M) (cos_sq_le_one p.2.1),
      mul_le_mul_of_nonneg_left hR hM.le]
  have htr := (abs_le.mp (prod (hr.trans (by dsimp [D]; linarith)) (ht.trans (by dsimp [D]; linarith)))).1
  have hzr := (le_abs_self _).trans
    (prod (hz.trans (by dsimp [D]; linarith)) (hr.trans (by dsimp [D]; linarith)))
  unfold Scalar.E
  change sin p.2.1 * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2).le
  unfold energy
  change 2*timeCoeff M p.1 p.2.1*((U l).w x^2-(U l).v x*(U l).w x) +
    2*(p.1^2+M^2)*(U l).v x^2+4*M*(U l).p x*(U l).v x+2*((U l).q x^2+(U l).b x^2) ≤ _
  calc
    _ ≤ 2*timeCoeff M p.1 p.2.1*(D^2+D^2)+2*(p.1^2+M^2)*D^2+4*M*D^2+2*(D^2+D^2) := by
      have hw := sq (ht.trans (by dsimp [D]; linarith))
      have hv := sq (hr.trans (by dsimp [D]; linarith))
      have hq' := sq (hq.trans (by dsimp [D]; linarith))
      linarith only [mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith only [hw,htr]) :
          (U l).w x^2-(U l).v x*(U l).w x ≤ D^2+D^2) (mul_nonneg two_pos.le hA),
        mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(p.1^2+M^2)),
        mul_le_mul_of_nonneg_left hzr (by positivity : 0 ≤ 4*M), hq', sq hb]
    _ ≤ (4*(R+M)^2+2*(R^2+M^2)+4*M+4)*D^2 := by
      linarith only [mul_le_mul_of_nonneg_right hA' (sq_nonneg D),
        mul_le_mul_of_nonneg_right hR2 (sq_nonneg D)]

def realJetDensity (n : ℕ) (u v : Smooth Ambient) (x : Event) : ℝ :=
  ∑ s : SpatialWords n, ((val u.fields (s.val.map Subtype.val) x)^2+
    (val v.fields (s.val.map Subtype.val) x)^2)

def ambientCauchyDensity (M : ℝ) (hM : 0 < M) (u v : Smooth Ambient) (x : Event) : ℝ :=
  sin x.2.2.1*(realJetDensity 3 u v x+
    realJetDensity 2 (normalExtension M hM u) (normalExtension M hM v) x)

theorem ambientCauchyDensity_continuous (M : ℝ) (hM : 0 < M) (u v : Smooth Ambient) :
    Continuous (ambientCauchyDensity M hM u v) := by
  unfold ambientCauchyDensity realJetDensity val
  fun_prop

private theorem realJetDensity_trace (M : ℝ) (n : ℕ) (u v : Smooth Ambient)
    {f g : Chart.Energy.Point → ℝ} (hu : EqOn (sliceTrace u) f (sliceInterior M))
    (hv : EqOn (sliceTrace v) g (sliceInterior M)) {p : Chart.Energy.Point} (hp : p ∈ sliceInterior M) :
    realJetDensity n u v (0,p) = jetSquares n f g p := by
  apply Finset.sum_congr rfl
  intro s _
  have hl := (spatialIterate_trace M u s.val).symm.trans (spatialIterate_congr hu s.val)
  have hr := (spatialIterate_trace M v s.val).symm.trans (spatialIterate_congr hv s.val)
  change (sliceTrace (u.iterate (s.val.map Subtype.val)) p)^2+
    (sliceTrace (v.iterate (s.val.map Subtype.val)) p)^2 = _
  rw [hl hp,hr hp]

private theorem ambientCauchyDensity_trace {M : ℝ} (hM : 0 < M) {f g : Datum} {u v : Smooth Ambient}
    (h : Solves M f g u v) {p : Chart.Energy.Point} (hp : p ∈ sliceInterior M) :
    ambientCauchyDensity M hM u v (0,p) = sin p.2.1*datumSquares f g p := by
  unfold ambientCauchyDensity datumSquares
  rw [realJetDensity_trace M 3 u v h.positionTrace.1 h.positionTrace.2 hp,
    realJetDensity_trace M 2 _ _ (h.normalTrace hM).1 (h.normalTrace hM).2 hp]

theorem initial_cauchy_integral {M R : ℝ} (hM : 0 < M) (hR : M ≤ R) {f g : Datum}
    {u v : Smooth Ambient} (h : Solves M f g u v) :
    spatialIntegral M R 0 (ambientCauchyDensity M hM u v) = cauchyFrameEnergy M R f g := by
  unfold spatialIntegral cauchyFrameEnergy avg sphere
  simp only [zero_add]
  apply intervalIntegral.integral_congr_Ioo_of_le hR
  intro r hr
  apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
  intro θ hθ
  apply intervalIntegral.integral_congr
  intro a _
  exact ambientCauchyDensity_trace hM h (p := (r,θ,a)) ⟨hr.1,hθ,mem_univ _⟩

/-- Uniform control of the initial order-two commuted energy by the spatial Cauchy norm. -/
theorem Solves.initialFrameEnergy_bound {M R : ℝ} (hM : 0 < M) (hR : M ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      System.slice (family u.fields 2) M R 0+System.slice (family v.fields 2) M R 0 ≤
        C*cauchyFrameEnergy M R f g := by
  classical
  choose K hK hB using fun l : Words 3 => initial_cauchy_word_control M R hM l.val
  let A : ℝ := ∑ j, K j
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => hK j)
  have hKA (j : Words 3) : K j ≤ A :=
    Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ j)
  let B := (4*(R+M)^2+2*(R^2+M^2)+4*M+4)
  let C := (Fintype.card (Words 2) : ℝ)*B*(3*A)^2
  have hC : 0 ≤ C := by dsimp only [C,B]; positivity
  refine ⟨2*C,by positivity,fun {f g u v} h => ?_⟩
  have hpoint (p : Chart.Energy.Point) (hp : p ∈ sliceInterior M) (hc : p ∈ Icc M R ×ˢ Icc 0 π ×ˢ Icc 0 (2*π))
      (j : Words 2) :
      (u.fields j.val).E M (0,p) ≤ B*(3*A)^2*ambientCauchyDensity M hM u v (0,p) ∧
      (v.fields j.val).E M (0,p) ≤ B*(3*A)^2*ambientCauchyDensity M hM u v (0,p) := by
    let D := √(datumSquares f g p)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hData := datumSquares_control f g p
    have hval (i : Dir) : |val u.fields (i::j.val) (0,p)| ≤ A*D ∧ |val v.fields (i::j.val) (0,p)| ≤ A*D := by
      let l : Words 3 := ⟨i::j.val,by simp only [List.length_cons]; exact Nat.succ_le_succ j.property⟩
      have h' := hB l h p hp hc D hD
        (fun s hs => hData.1 s (hs.trans l.property)) (fun s hs => hData.2 s (by have hl := l.property; omega))
      have hKA' := mul_le_mul_of_nonneg_right (hKA l) hD
      exact ⟨h'.1.trans hKA',h'.2.trans hKA'⟩
    have hu := initial_scalar_energy_le hM (u.tower M) j.val hp hc.1.2
      (mul_nonneg hA hD) (fun i => (hval i).1)
    have hv := initial_scalar_energy_le hM (v.tower M) j.val hp hc.1.2
      (mul_nonneg hA hD) (fun i => (hval i).2)
    have he : sin p.2.1*B*(3*(A*D))^2 = B*(3*A)^2*ambientCauchyDensity M hM u v (0,p) := by
      rw [ambientCauchyDensity_trace hM h hp,← Real.sq_sqrt (datumSquares_nonneg f g p)]
      change sin p.2.1*B*(3*(A*D))^2 = B*(3*A)^2*(sin p.2.1*D^2)
      ring
    exact ⟨hu.trans_eq he,hv.trans_eq he⟩
  have integrate (w : Smooth Ambient)
      (hpoint' : ∀ p ∈ sliceInterior M, p ∈ Icc M R ×ˢ Icc 0 π ×ˢ Icc 0 (2*π) → ∀ j : Words 2,
        (w.fields j.val).E M (0,p) ≤ B*(3*A)^2*ambientCauchyDensity M hM u v (0,p)) :
      System.slice (family w.fields 2) M R 0 ≤ C*cauchyFrameEnergy M R f g := by
    rw [← initial_cauchy_integral hM hR h,← spatialIntegral_scale]
    apply spatialIntegral_mono hR (System.contE _ M)
      ((ambientCauchyDensity_continuous M hM u v).const_mul C)
    intro r hr θ hθ a ha
    change (∑ j : Words 2, (w.fields j.val).E M (0,r,θ,a)) ≤ _
    calc
      _ ≤ ∑ _ : Words 2, B*(3*A)^2*ambientCauchyDensity M hM u v (0,r,θ,a) :=
        Finset.sum_le_sum fun j _ => hpoint' (r,θ,a) ⟨hr.1,hθ,mem_univ _⟩
          ⟨Ioo_subset_Icc_self hr,Ioo_subset_Icc_self hθ,ha⟩ j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,C]; ring
  have hu := integrate u (fun p hp hc j => (hpoint p hp hc j).1)
  have hv := integrate v (fun p hp hc j => (hpoint p hp hc j).2)
  linarith only [hu,hv]

/-- Control the three normalized switched-source norms by the Cauchy norm. -/
theorem Solves.dyadicSource_cauchy_bound {M R R₀ : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hR₀ : M ≤ R₀) (hL : R₀+128*2 < M+R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Datum} {u v : Smooth Ambient}, Solves M f g u v →
      Localized M R₀ f g →
      let μ := (((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Icc 0 R)).prod
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Icc 0 2))).prod AngularSpectral.polarArea
      let L2 := fun A : Field => fullSize μ
        (fun p : (ℝ × ℝ) × ℝ => A p.1.2 (M+p.1.1) (clampPolar p.2))
      let J := switchedSource M u v
      (L2 (J 2))^2+(L2 (J 3))^2+(L2 (fun t r θ => J 0 t r θ-J 6 t r θ))^2 ≤
        C*cauchyFrameEnergy M R₀ f g := by
  obtain ⟨A,hA,hA'⟩ := Solves.dyadicSource_norms_bound hM hR
  obtain ⟨B,hB,hB'⟩ := Solves.initialFrameEnergy_bound hM hR₀
  refine ⟨A*B,mul_nonneg hA hB,fun {f g u v} h hLoc => ?_⟩
  have he := hA' h hR₀ hL hLoc
  dsimp only at he ⊢
  exact he.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB' h) hA)

end
end ExtremalKerr
