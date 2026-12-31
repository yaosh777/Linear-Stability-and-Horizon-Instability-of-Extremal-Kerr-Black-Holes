import ExtremalKerr.ResidualBounds
import ExtremalKerr.DerivativeSupport

/-! # The closed energy system for all words of bounded length -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section
open Real Set Dir

variable {M R₀ : ℝ} {U : Fields}

theorem Tower.flux_periodic (h : Tower M U) (hc : Circular M (val U []))
    (l : Word) : Circular M ((U l).H M) := by
  intro x hx
  have hs : shift x ∈ exterior M := ⟨hx.1,hx.2.1,hx.2.2.1,mem_univ _⟩
  have he (i : Dir) := h.circular hc (i::l) x hx
  have hw : (U l).w (shift x) = (U l).w x := by
    simpa only [h.derivative .T l hs,h.derivative .T l hx,applied,action] using he .T
  have hv : (U l).v (shift x) = (U l).v x := by
    simpa only [h.derivative .R l hs,h.derivative .R l hx,applied,action] using he .R
  have hp : (U l).p (shift x) = (U l).p x := by
    simpa only [h.derivative .Z l hs,h.derivative .Z l hx,applied,action] using he .Z
  have hb : (U l).b (shift x) = (U l).b x := by
    have a : (U l).b (shift x) = (U l).p (shift x)/sin x.2.2.1 := (h.local_jet l hs).bval
    have b : (U l).b x = (U l).p x/sin x.2.2.1 := (h.local_jet l hx).bval
    rw [a,hp,b]
  rw [Scalar.H,Scalar.H,hv,hw,hb]
  rfl

/-- For a fixed derivative order the coupled energy inequality has a
constant depending only on the Kerr mass and the order. -/
theorem Tower.system_uniform (hM : 0 < M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ U, Tower M U → Circular M (val U []) →
        (∀ x ∈ exterior M, (U []).L M x = 0) → System.Coupled (family U n) M C := by
  obtain ⟨C,hC,he⟩ := Tower.residual_uniform hM n
  refine ⟨C,hC,fun U h hc hw => ⟨fun i => h.jet i.val,?_,?_⟩⟩
  · intro t ht r hr θ hθ a
    exact Finset.sum_congr rfl (fun j _ => h.flux_periodic hc j.val
      (t,r,θ,a) ⟨ht,hr,hθ,mem_univ _⟩)
  · intro t ht r hr θ hθ a
    exact he U h hw (t,r,θ,a) ⟨ht,hr,hθ,mem_univ _⟩

theorem Tower.system (h : Tower M U) (hM : 0 < M) (hc : Circular M (val U []))
    (hw : ∀ x ∈ exterior M, (U []).L M x = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ System.Coupled (family U n) M C := by
  obtain ⟨C,hC,hb⟩ := Tower.system_uniform hM n
  exact ⟨C,hC,hb U h hc hw⟩

theorem Tower.initial_energy (h : Tower M U) (hs : Supported M R₀ (val U [])) (n : ℕ) :
    System.Initial (family U n) M R₀ := by
  intro r hr hr' θ hθ a
  exact Finset.sum_eq_zero fun j _ => h.initial hs j.val hr hr' hθ a

/-- Uniform finite-time propagation of commuted slice energies for all
solutions and all supporting radii. -/
theorem Tower.estimate_uniform (hM : 0 < M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R₀ : ℝ} (U : Fields), Tower M U → M ≤ R₀ →
        Circular M (val U []) → Supported M R₀ (val U []) →
        (∀ x ∈ exterior M, (U []).L M x = 0) →
        ∀ t L : ℝ, 0 ≤ t → R₀+128*t < L →
          System.slice (family U n) M L t ≤
            exp (System.rate M C*t)*System.slice (family U n) M R₀ 0 := by
  obtain ⟨C,hC,hb⟩ := Tower.system_uniform hM n
  exact ⟨C,hC,fun U h hR hc hs hw _ _ ht hL =>
    (hb U h hc hw).estimate hM (h.initial_energy hs n) hR ht hL⟩

theorem Tower.estimate (h : Tower M U) (hM : 0 < M) (hR : M ≤ R₀)
    (hc : Circular M (val U [])) (hs : Supported M R₀ (val U []))
    (hw : ∀ x ∈ exterior M, (U []).L M x = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t L : ℝ, 0 ≤ t → R₀+128*t < L →
      System.slice (family U n) M L t ≤
        exp (System.rate M C*t)*System.slice (family U n) M R₀ 0 := by
  obtain ⟨C,hC,hb⟩ := Tower.estimate_uniform hM n
  exact ⟨C,hC,hb U h hR hc hs hw⟩

end
end ExtremalKerr.Chart.Energy.Frame
