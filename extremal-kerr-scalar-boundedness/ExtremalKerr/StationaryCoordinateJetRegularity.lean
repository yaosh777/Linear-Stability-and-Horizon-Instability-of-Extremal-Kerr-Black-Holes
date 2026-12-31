import ExtremalKerr.StationaryCoordinatePointwise
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Uniform convergence of all Cartesian jets identifies their spatially smooth limit. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open Filter Set
open scoped ContDiff Topology

variable {n : ℕ}

/-- Assemble the coordinate values of a differential into its continuous linear map. -/
def coordinateDifferential : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  ∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.proj j)).comp
    (ContinuousLinearMap.proj j)

theorem coordinateDifferential_apply (g z : Fin n → ℝ) :
    coordinateDifferential g z = ∑ j, g j*z j := by
  simp only [coordinateDifferential,_root_.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]

theorem coordinateDifferential_direction (g : Fin n → ℝ) (j : Fin n) :
    coordinateDifferential g (coordinateDirection j) = g j := by
  rw [coordinateDifferential_apply,Finset.sum_eq_single j]
  · simp [coordinateDirection]
  · intro i _ hi
    simp [coordinateDirection,Pi.single_eq_of_ne hi]
  · simp

private theorem coordinate_expansion (z : Fin n → ℝ) :
    (∑ j, z j • coordinateDirection j) = z := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [coordinateDirection]
  · intro j _ hj
    simp [coordinateDirection,Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem coordinateDifferential_fderiv (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordinateDifferential (fun j => directional (coordinateDirection j) f x) = fderiv ℝ f x := by
  ext z
  rw [coordinateDifferential_apply]
  conv_rhs => rw [← coordinate_expansion z]
  simp only [map_sum,map_smul,directional,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem tendstoUniformly_finPi {X : Type*} {u : ℕ → X → Fin n → ℝ} {v : X → Fin n → ℝ}
    (h : ∀ i, TendstoUniformly (fun k x => u k x i) (fun x => v x i) atTop) :
    TendstoUniformly u v atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hall := eventually_all.mpr fun j =>
    Metric.tendstoUniformly_iff.mp (h j) (ε/2) (half_pos hε)
  filter_upwards [hall] with k hk x
  rw [dist_eq_norm]
  have hb : ‖v x-u k x‖ ≤ ε/2 := (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
    fun j => by simpa only [← dist_eq_norm,Pi.sub_apply] using (hk j x).le
  exact hb.trans_lt (by linarith)

/-- If every Cartesian jet has a uniform limit, then those limits are exactly
the Cartesian jets of a smooth spatial function. -/
theorem coordinateJet_contDiff_of_uniformLimits {f : ℕ → (Fin n → ℝ) → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (p : List (Fin n) → (Fin n → ℝ) → ℝ)
    (hp : ∀ w, TendstoUniformly (fun k => iterDirectional coordinateDirection w (f k)) (p w) atTop) :
    (∀ w, ContDiff ℝ ∞ (p w)) ∧
    ∀ w, p w = iterDirectional coordinateDirection w (p []) := by
  have hDer (w : List (Fin n)) (x : Fin n → ℝ) :
      HasFDerivAt (p w) (coordinateDifferential (fun j => p (j::w) x)) x := by
    have hPi : TendstoUniformly (fun k x j => iterDirectional coordinateDirection (j::w) (f k) x)
        (fun x j => p (j::w) x) atTop := tendstoUniformly_finPi fun j => hp (j::w)
    have hD : TendstoUniformly (fun k x => coordinateDifferential
        (fun j => iterDirectional coordinateDirection (j::w) (f k) x))
        (fun x => coordinateDifferential (fun j => p (j::w) x)) atTop :=
      coordinateDifferential.uniformContinuous.comp_tendstoUniformly hPi
    refine hasFDerivAt_of_tendstoUniformly hD (fun k z => ?_) (hp w).tendsto_at x
    have h := (iterDirectional_smooth coordinateDirection w (hf k)).differentiable (by simp) z
    exact (coordinateDifferential_fderiv _ z).symm ▸ h.hasFDerivAt
  have hD (w : List (Fin n)) :
      fderiv ℝ (p w) = fun x => coordinateDifferential (fun j => p (j::w) x) :=
    funext fun x => (hDer w x).fderiv
  have hFin (q : ℕ) : ∀ w, ContDiff ℝ q (p w) := by
    induction q with
    | zero =>
      intro w
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hDer w x).continuousAt)
    | succ q ih =>
      intro w
      rw [Nat.cast_add,Nat.cast_one]
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun x => (hDer w x).differentiableAt, by simp, ?_⟩
      rw [hD]
      exact coordinateDifferential.contDiff.comp (contDiff_pi.mpr fun j => ih (j::w))
  refine ⟨fun w => contDiff_infty.mpr fun q => hFin q w,fun w => ?_⟩
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [iterDirectional,← ih]
    funext x
    unfold directional
    rw [hD,coordinateDifferential_direction]

end
end ExtremalKerr.StationarySymmetricSystem
