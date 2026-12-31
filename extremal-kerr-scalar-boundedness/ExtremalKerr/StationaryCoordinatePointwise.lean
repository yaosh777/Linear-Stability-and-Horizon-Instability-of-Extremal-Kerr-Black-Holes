import ExtremalKerr.BoundedConvolutionJets
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-! A pointwise bound by the mixed Cartesian derivative for smooth compactly supported functions. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff

/-- The Cartesian unit directions on a finite real coordinate space. -/
def coordinateDirection {n : ℕ} (j : Fin n) : Fin n → ℝ := Pi.single j 1

/-- The word that differentiates once in each Cartesian coordinate. -/
def coordinateWord : (n : ℕ) → List (Fin n)
  | 0 => []
  | n+1 => (coordinateWord n).map Fin.succ ++ [0]

theorem iterDirectional_append {B E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : B → E) (w q : List B) (f : E → ℝ) :
    iterDirectional d (w ++ q) f = iterDirectional d w (iterDirectional d q f) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append,iterDirectional,ih]

private theorem iterDirectional_map {A B E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : B → E) (a : A → B) (w : List A) (f : E → ℝ) :
    iterDirectional d (w.map a) f = iterDirectional (d ∘ a) w f := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.map_cons,iterDirectional,ih,Function.comp_apply]

private theorem iterDirectional_affine {B X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (d : B → X)
    (L : X →L[ℝ] Y) (z : Y) (w : List B) {f : Y → ℝ} (hf : ContDiff ℝ ∞ f) :
    iterDirectional d w (fun x => f (L x+z)) =
      fun x => iterDirectional (L ∘ d) w f (L x+z) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [iterDirectional,ih]
    funext x
    have hg := iterDirectional_smooth (L ∘ d) w hf
    have hh := (hg.differentiable (by simp) (L x+z)).hasFDerivAt.comp x
      (L.hasFDerivAt.add_const z)
    change fderiv ℝ (fun y => iterDirectional (L ∘ d) w f (L y+z)) x (d b) =
      fderiv ℝ (iterDirectional (L ∘ d) w f) (L x+z) (L (d b))
    exact congrArg (fun A : X →L[ℝ] ℝ => A (d b)) hh.fderiv

private theorem compactSupport_of_retract {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : Y → ℝ} (hf : HasCompactSupport f)
    (k : X → Y) (p : Y → X) (hp : Continuous p) (hpk : Function.LeftInverse p k) :
    HasCompactSupport (fun x => f (k x)) := by
  have h := hf.image hp
  refine h.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ h.isClosed)
  intro x hx
  exact ⟨k x, subset_tsupport _ hx, hpk x⟩

private def consCoordinates (n : ℕ) :
    (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n+1) → ℝ) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ)).toContinuousLinearEquiv

private def tailInclusion (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  (consCoordinates n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))

private theorem consCoordinates_apply (n : ℕ) (s : ℝ) (y : Fin n → ℝ) :
    consCoordinates n (s,y) = Fin.cons s y := rfl

private theorem tailInclusion_direction {n : ℕ} (i : Fin n) :
    tailInclusion n (coordinateDirection i) = coordinateDirection i.succ := by
  funext j
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 (coordinateDirection i) j = coordinateDirection i.succ j
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [coordinateDirection]
  · simp [coordinateDirection,Pi.single_apply]

private theorem consCoordinates_head {n : ℕ} :
    consCoordinates n (1,0) = coordinateDirection (0 : Fin (n+1)) := by
  funext j
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 (0 : Fin n → ℝ) j = coordinateDirection (0 : Fin (n+1)) j
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [coordinateDirection]
  · simp [coordinateDirection]

private theorem tail_affine {n : ℕ} (s : ℝ) (y : Fin n → ℝ) :
    tailInclusion n y + consCoordinates n (s,0) = Fin.cons s y := by
  change consCoordinates n (0,y) + consCoordinates n (s,0) = Fin.cons s y
  rw [← map_add]
  simp [consCoordinates_apply]

private theorem coordinateHeadDerivative {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (y : Fin n → ℝ) (s : ℝ) :
    deriv (fun t => f (Fin.cons t y)) s =
      directional (coordinateDirection (0 : Fin (n+1))) f (Fin.cons s y) := by
  have hp : HasDerivAt (fun t : ℝ => (t,y)) (1,0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have he := (consCoordinates n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hp
  have hd := ((hf.differentiable (by simp) (Fin.cons s y)).hasFDerivAt).comp_hasDerivAt s he
  have hx := hd.deriv
  change deriv (fun t => f (Fin.cons t y)) s = fderiv ℝ f (Fin.cons s y) (consCoordinates n (1,0)) at hx
  exact hx.trans (congrArg (fderiv ℝ f (Fin.cons s y)) consCoordinates_head)

/-- A point evaluation is bounded by the integral of the absolute mixed derivative
that differentiates once in each Cartesian coordinate. -/
theorem abs_le_integral_coordinateWord (n : ℕ) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : Fin n → ℝ) :
    |f x| ≤ ∫ y, |iterDirectional coordinateDirection (coordinateWord n) f y| := by
  induction n with
  | zero =>
    rw [volume_pi_eq_dirac x]
    simp [coordinateWord,iterDirectional]
  | succ n ih =>
    let e := consCoordinates n
    let y : Fin n → ℝ := Fin.tail x
    let h := directional (coordinateDirection (0 : Fin (n+1))) f
    let H := iterDirectional coordinateDirection (coordinateWord (n+1)) f
    have hFn : ContDiff ℝ ∞ (fun t : ℝ => f (Fin.cons t y)) := by
      have hh : ContDiff ℝ ∞ (fun t : ℝ => e (t,y)) :=
        e.toContinuousLinearMap.contDiff.comp (contDiff_id.prodMk contDiff_const)
      exact hf.comp hh
    have hFc : HasCompactSupport (fun t : ℝ => f (Fin.cons t y)) :=
      compactSupport_of_retract hfc (fun t => Fin.cons t y) (fun z => z 0)
        (continuous_apply 0) (fun _ => rfl)
    have hh : ContDiff ℝ ∞ h := directional_smooth hf _
    have hhc : HasCompactSupport h := hfc.fderiv_apply ℝ _
    have hFx : f (Fin.cons (x 0) y) = f x := congrArg f (Fin.cons_self_tail x)
    have hHead : |f x| ≤ ∫ t : ℝ, |h (Fin.cons t y)| := by
      have hFn₁ : ContDiff ℝ 1 (fun t : ℝ => f (Fin.cons t y)) := hFn.of_le (by simp)
      have hInt := (hFn₁.continuous_deriv le_rfl).abs.integrable_of_hasCompactSupport (μ := volume) hFc.deriv.abs
      simp_rw [coordinateHeadDerivative hf y] at hInt
      rw [← hFx,← hFc.integral_Iic_deriv_eq (hFn.of_le (by simp)) (x 0),← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      simp_rw [Real.norm_eq_abs,coordinateHeadDerivative hf y]
      exact setIntegral_le_integral hInt (Eventually.of_forall fun t => abs_nonneg _)
    have hTail (t : ℝ) : |h (Fin.cons t y)| ≤ ∫ z, |H (Fin.cons t z)| := by
      have hcont : ContDiff ℝ ∞ (fun z : Fin n → ℝ => Fin.cons (α := fun _ : Fin (n+1) => ℝ) t z) := by
        have ht : ContDiff ℝ ∞ (fun z : Fin n → ℝ => ((t,z) : ℝ × (Fin n → ℝ))) :=
          contDiff_const.prodMk contDiff_id
        exact e.toContinuousLinearMap.contDiff.comp ht
      have hc' : HasCompactSupport (fun z : Fin n → ℝ => h (Fin.cons t z)) :=
        compactSupport_of_retract hhc (Fin.cons (α := fun _ : Fin (n+1) => ℝ) t) Fin.tail
          (continuous_pi fun j => continuous_apply j.succ) (fun z => Fin.tail_cons (α := fun _ : Fin (n+1) => ℝ) t z)
      have hb := ih (hh.comp hcont) hc' y
      have hId : iterDirectional coordinateDirection (coordinateWord n) (fun z => h (Fin.cons t z)) =
          fun z => H (Fin.cons t z) := by
        have heq : (tailInclusion n ∘ coordinateDirection) = coordinateDirection ∘ Fin.succ :=
          funext tailInclusion_direction
        simp_rw [← tail_affine (n := n) t] at ⊢
        rw [iterDirectional_affine _ _ _ _ hh,heq]
        funext z
        simp only [H,coordinateWord,iterDirectional_append,iterDirectional_map,iterDirectional,h]
      simpa only [Function.comp_def,hId] using hb
    let F (p : ℝ × (Fin n → ℝ)) := |H (e p)|
    have hHi := iterDirectional_smooth coordinateDirection (coordinateWord (n+1)) hf
    have hHc := iterDirectional_hasCompactSupport coordinateDirection (coordinateWord (n+1)) hfc
    have hFi : Integrable F (volume.prod volume) :=
      (hHi.continuous.comp e.continuous).abs.integrable_of_hasCompactSupport
        (compactSupport_of_retract hHc e e.symm e.symm.continuous e.left_inv).abs
    have hProd : (∫ p, F p ∂(volume.prod volume)) = ∫ z, |H z| := by
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.integral_comp']
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      change |H (Fin.cons p.1 p.2)| =
        |H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p)|
      congr 2
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
    refine hHead.trans ?_
    rw [← hProd,integral_prod F hFi]
    exact integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _)
      hFi.integral_prod_left (Eventually.of_forall hTail)

end
end ExtremalKerr.StationarySymmetricSystem
