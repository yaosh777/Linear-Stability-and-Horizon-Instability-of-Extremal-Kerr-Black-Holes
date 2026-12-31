import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time and spatial principal forms for a first-order scalar wave
system in one radial and three rotational directions. -/

namespace ExtremalKerr
noncomputable section

/-- Coefficients of the stationary wave principal part after separating
the transport derivative. -/
structure WavePrincipal where
  timeWeight : ℝ
  drift : ℝ
  radialWeight : ℝ
  angularShift : Fin 3 → ℝ

/-- Displacement, momentum, and the four spatial derivatives. -/
abbrev WaveState := ℝ × ℝ × (Fin 4 → ℝ)

namespace WavePrincipal

def gradientForm (p : WavePrincipal) (q w : Fin 4 → ℝ) : ℝ :=
  p.radialWeight*q 0*w 0 +
    ∑ j, (q j.succ+p.angularShift j*q 0)*(w j.succ+p.angularShift j*w 0)

def gradientAction (p : WavePrincipal) (q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  Fin.cases
    (p.radialWeight*q 0+∑ j, p.angularShift j*(q j.succ+p.angularShift j*q 0))
    (fun j => q j.succ+p.angularShift j*q 0) i

theorem gradientForm_action (p : WavePrincipal) (q w : Fin 4 → ℝ) :
    p.gradientForm q w = ∑ i, q i*p.gradientAction w i := by
  rw [Fin.sum_univ_succ]
  change p.radialWeight*q 0*w 0 + (∑ j, (q j.succ+p.angularShift j*q 0)*
      (w j.succ+p.angularShift j*w 0)) =
    q 0*(p.radialWeight*w 0+∑ j, p.angularShift j*(w j.succ+p.angularShift j*w 0)) +
      ∑ j, q j.succ*(w j.succ+p.angularShift j*w 0)
  have he : (∑ j, (q j.succ+p.angularShift j*q 0)*(w j.succ+p.angularShift j*w 0)) =
      (∑ j, q j.succ*(w j.succ+p.angularShift j*w 0)) +
        q 0*(∑ j, p.angularShift j*(w j.succ+p.angularShift j*w 0)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  ring

theorem gradientForm_symm (p : WavePrincipal) (q w : Fin 4 → ℝ) :
    p.gradientForm q w = p.gradientForm w q := by
  unfold gradientForm
  rw [Finset.sum_congr rfl (fun j _ => mul_comm
    (q j.succ+p.angularShift j*q 0) (w j.succ+p.angularShift j*w 0))]
  ring

theorem gradientForm_nonneg (p : WavePrincipal) (hp : 0 ≤ p.radialWeight) (q : Fin 4 → ℝ) :
    0 ≤ p.gradientForm q q :=
  add_nonneg (by rw [mul_assoc]; exact mul_nonneg hp (mul_self_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem gradientForm_pos (p : WavePrincipal) (hp : 0 < p.radialWeight)
    {q : Fin 4 → ℝ} (hq : q ≠ 0) : 0 < p.gradientForm q q := by
  by_cases h₀ : q 0 = 0
  · have h : ∃ j : Fin 3, q j.succ ≠ 0 := by
      by_contra! h
      apply hq
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h₀
      · exact h j
    obtain ⟨j,hj⟩ := h
    simpa only [gradientForm,h₀,mul_zero,add_zero,zero_add] using
      (mul_self_pos.mpr hj).trans_le (Finset.single_le_sum
        (f := fun k : Fin 3 => q k.succ * q k.succ)
        (fun k _ => mul_self_nonneg (q k.succ)) (Finset.mem_univ j))
  · exact add_pos_of_pos_of_nonneg
      (by rw [mul_assoc]; exact mul_pos hp (mul_self_pos.mpr h₀))
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem gradientAction_second (p : WavePrincipal) (d : Fin 4 → Fin 4 → ℝ)
    (hd : ∀ j : Fin 3, d j.succ 0 = d 0 j.succ) :
    (∑ i, p.gradientAction (d i) i) =
      (p.radialWeight+∑ j, (p.angularShift j)^2)*d 0 0 +
        2*(∑ j, p.angularShift j*d 0 j.succ) + (∑ j : Fin 3, d j.succ j.succ) := by
  rw [Fin.sum_univ_succ]
  change (p.radialWeight*d 0 0+∑ j, p.angularShift j*(d 0 j.succ+p.angularShift j*d 0 0)) +
    (∑ j : Fin 3, (d j.succ j.succ+p.angularShift j*d j.succ 0)) = _
  simp only [hd,mul_add,Finset.sum_add_distrib,← mul_assoc,← pow_two]
  rw [show (∑ j, (p.angularShift j)^2*d 0 0) =
      (∑ j, (p.angularShift j)^2)*d 0 0 from (Finset.sum_mul ..).symm]
  ring

/-- Time coefficient of the first-order system. -/
def timeForm (p : WavePrincipal) (u v : WaveState) : ℝ :=
  u.1*v.1+p.timeWeight*u.2.1*v.2.1+p.gradientForm u.2.2 v.2.2

/-- Principal coefficient of the spatial derivative in direction `i`. -/
def spatialForm (p : WavePrincipal) (i : Fin 4) (u v : WaveState) : ℝ :=
  -(if i = 0 then p.drift else 0)*p.timeForm u v -
    u.2.1*p.gradientAction v.2.2 i - v.2.1*p.gradientAction u.2.2 i

theorem timeForm_symm (p : WavePrincipal) (u v : WaveState) :
    p.timeForm u v = p.timeForm v u := by
  unfold timeForm
  rw [p.gradientForm_symm u.2.2 v.2.2]
  ring

theorem timeForm_pos (p : WavePrincipal) (hA : 0 < p.timeWeight)
    (hD : 0 < p.radialWeight) {u : WaveState} (hu : u ≠ 0) :
    0 < p.timeForm u u := by
  rcases u with ⟨f,v,q⟩
  have hV : 0 ≤ p.timeWeight*v*v := by
    rw [mul_assoc]
    exact mul_nonneg hA.le (mul_self_nonneg _)
  by_cases hf : f = 0
  · by_cases hv : v = 0
    · have hq : q ≠ 0 := by
        intro h
        exact hu (by simp [hf,hv,h])
      simpa [timeForm,hf,hv] using p.gradientForm_pos hD hq
    · have hv' : 0 < p.timeWeight*v*v := by
        rw [mul_assoc]
        exact mul_pos hA (mul_self_pos.mpr hv)
      simpa [timeForm,hf] using add_pos_of_pos_of_nonneg hv'
        (p.gradientForm_nonneg hD.le q)
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hf) hV)
      (p.gradientForm_nonneg hD.le q)

theorem spatialForm_symm (p : WavePrincipal) (i : Fin 4) (u v : WaveState) :
    p.spatialForm i u v = p.spatialForm i v u := by
  unfold spatialForm
  rw [p.timeForm_symm u v]
  ring

private theorem timeForm_transport (p : WavePrincipal) (t r w : WaveState) :
    p.timeForm (t-p.drift•r) w = p.timeForm t w-p.drift*p.timeForm r w := by
  have he : p.drift • r = (p.drift*r.1,p.drift*r.2.1,fun i => p.drift*r.2.2 i) := rfl
  simp only [he,timeForm,gradientForm_action,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sub_mul,
    Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  ring

/-- Principal terms in the displacement, momentum and gradient rows before
multiplying the gradient equation by the spatial quadratic form. -/
def principalRows (p : WavePrincipal) (t : WaveState) (d : Fin 4 → WaveState) : WaveState :=
  let v := t-p.drift•d 0
  (v.1,p.timeWeight*v.2.1-∑ i, p.gradientAction (d i).2.2 i,
    fun i => v.2.2 i-(d i).2.1)

/-- Pairing of the first-order rows with a test state after applying the
symmetrizer to the gradient row. -/
def pairRows (p : WavePrincipal) (v w : WaveState) : ℝ :=
  v.1*w.1+v.2.1*w.2.1+p.gradientForm v.2.2 w.2.2

/-- The row system and the symmetric principal coefficients describe
the same first-order differential operator. -/
theorem principalForms_eq_rows (p : WavePrincipal) (t w : WaveState) (d : Fin 4 → WaveState) :
    p.timeForm t w+(∑ i, p.spatialForm i (d i) w) = p.pairRows (p.principalRows t d) w := by
  have he (i : Fin 4) :
      -(if i = 0 then p.drift else 0)*p.timeForm (d i) w =
        if i = 0 then -p.drift*p.timeForm (d 0) w else 0 := by
    split_ifs with hi
    · subst i
      rfl
    · simp
  simp only [spatialForm,he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [show p.timeForm t w + (-p.drift*p.timeForm (d 0) w -
      ∑ i, (d i).2.1*p.gradientAction w.2.2 i -
      ∑ i, w.2.1*p.gradientAction (d i).2.2 i) =
    p.timeForm (t-p.drift•d 0) w -
      (∑ i, (d i).2.1*p.gradientAction w.2.2 i) -
      (∑ i, w.2.1*p.gradientAction (d i).2.2 i) by rw [p.timeForm_transport]; ring]
  unfold pairRows principalRows timeForm
  simp only [gradientForm_action,sub_mul,Finset.sum_sub_distrib]
  have hsum : (∑ i, w.2.1*p.gradientAction (d i).2.2 i) =
      ∑ i, p.gradientAction (d i).2.2 i*w.2.1 :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum,Finset.sum_mul]
  ring

/-- The test-state pairing detects each row once the spatial form is
positive definite. -/
theorem pairRows_eq_zero_iff (p : WavePrincipal) (hD : 0 < p.radialWeight) (v : WaveState) :
    (∀ w, p.pairRows v w = 0) ↔ v = 0 := by
  constructor
  · intro h
    have h₁ : v.1 = 0 := by simpa [pairRows,gradientForm] using h (1,0,0)
    have h₂ : v.2.1 = 0 := by simpa [pairRows,gradientForm] using h (0,1,0)
    have h₃ : v.2.2 = 0 := by
      by_contra hv
      have he : p.gradientForm v.2.2 v.2.2 = 0 := by simpa [pairRows] using h (0,0,v.2.2)
      exact (p.gradientForm_pos hD hv).ne' he
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  · rintro rfl w
    simp [pairRows,gradientForm]

theorem pairRows_eq_iff (p : WavePrincipal) (hD : 0 < p.radialWeight) (v z : WaveState) :
    (∀ w, p.pairRows v w = p.pairRows z w) ↔ v = z := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (p.pairRows_eq_zero_iff hD (v-z)).mp
    intro w
    have he : p.pairRows (v-z) w = p.pairRows v w-p.pairRows z w := by
      simp only [pairRows,gradientForm_action,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,
        sub_mul,Finset.sum_sub_distrib]
      ring
    rw [he,h w,sub_self]
  · rintro rfl w
    rfl

end WavePrincipal
end
end ExtremalKerr
