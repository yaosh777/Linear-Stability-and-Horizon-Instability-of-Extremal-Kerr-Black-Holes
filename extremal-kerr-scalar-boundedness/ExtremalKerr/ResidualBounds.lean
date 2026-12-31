import ExtremalKerr.IteratedSource
import ExtremalKerr.WordBounds

/-! # Uniform control of the commutator in the energy inequality -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

/-- A bound with a constant independent of the event. -/
def Dominated (M : ℝ) (w f : Fn) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ exterior M, |f x| ≤ K*w x

variable {M : ℝ} {w f g : Fn} {n m : ℕ} {U : Fields}

theorem dominated_zero (M : ℝ) (w : Fn) : Dominated M w (fun _ => 0) :=
  ⟨0,le_rfl,fun _ _ => by simp⟩

theorem Dominated.add (hf : Dominated M w f) (hg : Dominated M w g) :
    Dominated M w (fun x => f x + g x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a+b,add_nonneg ha hb,fun x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))

theorem Dominated.scale (hf : Dominated M w f) (k : ℝ) :
    Dominated M w (fun x => k*f x) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨|k| * a,by positivity,fun x hx => ?_⟩
  rw [mul_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg _)

theorem Dominated.factor (hf : Dominated M w f) (hg : ∀ x, |g x| ≤ 1) :
    Dominated M w (fun x => g x*f x) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨a,ha,fun x hx => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg x)).trans (hf x hx)

theorem Tower.val_bound (h : Tower M U) (hM : 0 < M)
    (i : Dir) (l : Word) (hl : l.length ≤ n) :
    Dominated M (total U n) (val U (i::l)) :=
  ⟨1/M+2,by positivity,fun _ hx => h.bound hM i l hl hx⟩

def weight (U : Fields) (n : ℕ) (x : Event) := radius x*total U n x

/-- The bound of a fixed commutator expression has a constant which depends
on the coefficients, even before choosing a field on which to evaluate it. -/
theorem Source.control {e : Fields → Fn} (hf : Source m e) (hM : 0 < M) (hm : m ≤ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U, Tower M U → ∀ x ∈ exterior M, |e U x| ≤ K*weight U n x := by
  induction hf with
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ => by simp⟩
  | field i l hl =>
    refine ⟨(1/M+2)/M,by positivity,fun U h x hx => (h.bound hM i l (hl.trans hm) hx).trans ?_⟩
    rw [weight,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (total_nonneg _ _ _)
    rw [div_mul_eq_mul_div,le_div_iff₀ hM]
    exact mul_le_mul_of_nonneg_left (show M < radius x from hx.2.1).le (by positivity)
  | radial i l hl =>
    refine ⟨1/M+2,by positivity,fun U h x hx => ?_⟩
    have hr : 0 < radius x := hM.trans hx.2.1
    rw [weight,abs_mul,abs_of_pos hr,mul_left_comm (1/M+2)]
    exact mul_le_mul_of_nonneg_left (h.bound hM i l (hl.trans hm) hx) hr.le
  | add _ _ ha hb =>
    obtain ⟨A,hA,hf⟩ := ha
    obtain ⟨B,hB,hg⟩ := hb
    refine ⟨A+B,add_nonneg hA hB,fun U h x hx => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf U h x hx) (hg U h x hx))
  | scale k _ ih =>
    obtain ⟨A,hA,hf⟩ := ih
    refine ⟨|k| * A,by positivity,fun U h x hx => ?_⟩
    rw [mul_assoc,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf U h x hx) (abs_nonneg _)
  | sphere j _ ih =>
    obtain ⟨A,hA,hf⟩ := ih
    refine ⟨A,hA,fun U h x hx => ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (coord_le j x)).trans (hf U h x hx)

private theorem Tower.residual_each_uniform (hM : 0 < M) (j : Words n) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ U, Tower M U → (∀ x ∈ exterior M, (U []).L M x = 0) →
        ∀ x ∈ exterior M, |(family U n j).L M x| ≤ K*weight U n x := by
  obtain ⟨f,hf,he⟩ := Tower.sources M j.val
  obtain ⟨K,hK,hb⟩ := hf.control hM j.property
  refine ⟨K,hK,fun U h hw x hx => ?_⟩
  change |(U j.val).L M x| ≤ _
  rw [← h.operator j.val hx,he U h hw hx]
  exact hb U h x hx

theorem Tower.residual_each (h : Tower M U) (hM : 0 < M)
    (hw : ∀ x ∈ exterior M, (U []).L M x = 0) (j : Words n) :
    Dominated M (weight U n) ((family U n j).L M) := by
  obtain ⟨K,hK,hb⟩ := Tower.residual_each_uniform hM j
  exact ⟨K,hK,hb U h hw⟩

theorem Tower.energy_lower (h : Tower M U) (hM : 0 < M) (n : ℕ) (x : Event)
    (hx : x ∈ exterior M) :
    sin x.2.2.1 * System.squares (family U n) x ≤ 8*System.E (family U n) M x := by
  unfold System.squares System.E
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs := sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2
  have hp : (family U n i).p x = sin x.2.2.1*(family U n i).b x := by
    have hb : (family U n i).b x = (family U n i).p x / sin x.2.2.1 :=
      (h.local_jet i.val hx).bval
    rw [hb,mul_div_cancel₀ _ hs.ne']
  simp only [Scalar.E]
  rw [mul_left_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (energy_control hM (show M < x.2.1 from hx.2.1).le hp) hs.le

theorem Tower.residual_uniform (hM : 0 < M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ U, Tower M U → (∀ x ∈ exterior M, (U []).L M x = 0) →
        ∀ x ∈ exterior M,
      sin x.2.2.1 * (∑ j, (family U n j).L M x ^ 2) ≤
        x.2.1^2*C*System.E (family U n) M x := by
  have hi (j : Words n) := Tower.residual_each_uniform hM j
  choose K _ hb using hi
  let B := ∑ j, K j ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨8*B,by positivity,fun U h hw x hx => ?_⟩
  have hs := sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2
  have h₁ (j : Words n) : (family U n j).L M x ^ 2 ≤ K j ^ 2 * weight U n x ^ 2 := by
    rw [← mul_pow]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb j U h hw x hx) 2
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h₁ j)
  rw [← Finset.sum_mul,weight,mul_pow,total_sq] at he
  apply (mul_le_mul_of_nonneg_left he hs.le).trans
  change sin x.2.2.1 * (B*(x.2.1^2 * System.squares (family U n) x)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h.energy_lower hM n x hx)
    (mul_nonneg (sq_nonneg x.2.1) hB)]

theorem Tower.residual (h : Tower M U) (hM : 0 < M)
    (hw : ∀ x ∈ exterior M, (U []).L M x = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ exterior M,
      sin x.2.2.1 * (∑ j, (family U n j).L M x ^ 2) ≤
        x.2.1^2*C*System.E (family U n) M x := by
  obtain ⟨C,hC,hb⟩ := Tower.residual_uniform hM n
  exact ⟨C,hC,hb U h hw⟩

end
end ExtremalKerr.Chart.Energy.Frame
