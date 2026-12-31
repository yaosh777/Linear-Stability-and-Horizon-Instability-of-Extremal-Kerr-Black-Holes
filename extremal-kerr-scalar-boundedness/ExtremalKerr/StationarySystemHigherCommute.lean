import ExtremalKerr.StationarySystemSpatialCommute

/-! Repeated spatial differentiation of the normalized stationary operator. -/

namespace ExtremalKerr.StationarySymmetricSystem
noncomputable section
open scoped ContDiff

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate fixed spatial derivatives in the order specified by the word. -/
def iterDirectional (d : B → E) : List B → (E → ℝ) → E → ℝ
  | [], f => f
  | b :: w, f => directional (d b) (iterDirectional d w f)

theorem iterDirectional_smooth (d : B → E) (w : List B) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (iterDirectional d w f) := by
  induction w with
  | nil => exact hf
  | cons b w ih => exact directional_smooth ih (d b)

/-- The nonprincipal terms in the iterated Leibniz rule. The two
words record the derivatives that fall on the coefficient and the state. -/
def leibnizSplits : List B → List (List B × List B)
  | [] => []
  | b :: w => ([b],w) :: ((leibnizSplits w).map (fun (v,s) => (b::v,s)) ++
      (leibnizSplits w).map (fun (v,s) => (v,b::s)))

theorem leibnizSplits_length {w v s : List B} (h : (v,s) ∈ leibnizSplits w) :
    0 < v.length ∧ v.length + s.length = w.length := by
  induction w generalizing v s with
  | nil => simp [leibnizSplits] at h
  | cons b w ih =>
      simp only [leibnizSplits,List.mem_cons,List.mem_append,List.mem_map] at h
      rcases h with h | (⟨⟨v',s'⟩,hm,he⟩ | ⟨⟨v',s'⟩,hm,he⟩)
      · cases h
        simp [Nat.add_comm]
      · cases he
        obtain ⟨hp,hl⟩ := ih hm
        simp only [List.length_cons]
        omega
      · cases he
        obtain ⟨hp,hl⟩ := ih hm
        simp only [List.length_cons]
        omega

private theorem directional_add_fun (a : E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional a (fun y => f y + g y) x = directional a f x + directional a g x := by
  change fderiv ℝ (f+g) x a = _
  rw [fderiv_add hf hg]
  rfl

private theorem directional_sub_fun (a : E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional a (fun y => f y - g y) x = directional a f x - directional a g x := by
  change fderiv ℝ (f-g) x a = _
  rw [fderiv_sub hf hg]
  rfl

private theorem smooth_list_sum {A : Type*} (l : List A) {f : A → E → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => (l.map (fun i => f i x)).sum) := by
  induction l with
  | nil => exact contDiff_const
  | cons a l ih => exact (hf a).add ih

private theorem directional_list_sum {A : Type*} (l : List A) {f : A → E → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (a x : E) :
    directional a (fun y => (l.map fun i => f i y).sum) x =
      (l.map fun i => directional a (f i) x).sum := by
  induction l with
  | nil => simp [directional]
  | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [directional_add_fun a ((hf i).differentiable (by simp) x)
        ((smooth_list_sum l hf).differentiable (by simp) x),ih]

/-- Iterated spatial derivatives distribute over a finite sum of smooth functions. -/
theorem iterDirectional_sum {A : Type*} (d : B → E) (w : List B)
    {f : A → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (s : Finset A) :
    iterDirectional d w (fun y => ∑ i ∈ s, f i y) =
      fun y => ∑ i ∈ s, iterDirectional d w (f i) y := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [iterDirectional,ih]
      funext x
      exact directional_sum (d b) s fun i _ =>
        (iterDirectional_smooth d w (hf i)).differentiable (by simp) x

/-- Iterated spatial derivatives distribute over addition of smooth functions. -/
theorem iterDirectional_add (d : B → E) (w : List B) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    iterDirectional d w (fun y => f y+g y) =
      fun y => iterDirectional d w f y+iterDirectional d w g y := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [iterDirectional,ih]
      funext x
      exact directional_add_fun (d b) ((iterDirectional_smooth d w hf).differentiable (by simp) x)
        ((iterDirectional_smooth d w hg).differentiable (by simp) x)

/-- Iterated spatial derivatives distribute over subtraction of smooth functions. -/
theorem iterDirectional_sub (d : B → E) (w : List B) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    iterDirectional d w (fun y => f y-g y) =
      fun y => iterDirectional d w f y-iterDirectional d w g y := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [iterDirectional,ih]
      funext x
      exact directional_sub_fun (d b) ((iterDirectional_smooth d w hf).differentiable (by simp) x)
        ((iterDirectional_smooth d w hg).differentiable (by simp) x)

theorem iterDirectional_directional (d : B → E) (w : List B) (a : E)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    iterDirectional d w (directional a f) = directional a (iterDirectional d w f) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [iterDirectional,ih]
      exact funext fun x => directional_commute (iterDirectional_smooth d w hf) (d b) a x

/-- Repeated Leibniz rule with the undifferentiated coefficient singled out. -/
theorem iterDirectional_mul (d : B → E) (w : List B) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    iterDirectional d w (fun y => f y*g y) x =
      f x*iterDirectional d w g x +
        ((leibnizSplits w).map fun (v,s) => iterDirectional d v f x*iterDirectional d s g x).sum := by
  induction w generalizing x with
  | nil => simp [iterDirectional,leibnizSplits]
  | cons b w ih =>
      let P (y : E) := f y*iterDirectional d w g y
      let Q (p : List B × List B) (y : E) := iterDirectional d p.1 f y*iterDirectional d p.2 g y
      have hP : ContDiff ℝ ∞ P := hf.mul (iterDirectional_smooth d w hg)
      have hQ (p : List B × List B) : ContDiff ℝ ∞ (Q p) :=
        (iterDirectional_smooth d p.1 hf).mul (iterDirectional_smooth d p.2 hg)
      have hw : iterDirectional d w (fun y => f y*g y) =
          fun y => P y+((leibnizSplits w).map fun p => Q p y).sum :=
        funext ih
      simp only [iterDirectional,hw]
      rw [directional_add_fun (d b) (hP.differentiable (by simp) x)
        ((smooth_list_sum _ hQ).differentiable (by simp) x),directional_list_sum _ hQ]
      have h (p : List B × List B) :
          directional (d b) (Q p) x =
            Q (b::p.1,p.2) x+Q (p.1,b::p.2) x :=
        directional_mul _ ((iterDirectional_smooth d p.1 hf).differentiable (by simp) x)
          ((iterDirectional_smooth d p.2 hg).differentiable (by simp) x)
      change directional (d b) (fun y => f y*iterDirectional d w g y) x +
        ((leibnizSplits w).map fun p => directional (d b) (Q p) x).sum =
        f x*directional (d b) (iterDirectional d w g) x + ((leibnizSplits (b::w)).map fun p => Q p x).sum
      rw [directional_mul _ (hf.differentiable (by simp) x)
        ((iterDirectional_smooth d w hg).differentiable (by simp) x)]
      simp only [h,List.sum_map_add,leibnizSplits,List.map_cons,List.sum_cons,
        List.map_append,List.sum_append,List.map_map,Function.comp_def]
      change directional (d b) f x*iterDirectional d w g x + _ + _ =
        f x*directional (d b) (iterDirectional d w g) x +
        (directional (d b) f x*iterDirectional d w g x + _)
      ring

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The principal part is unchanged at every order. All correction terms
differentiate a coefficient at least once. -/
theorem iterDirectional_normalizedSpatialAction (c : StationarySymmetricSystem E ι J)
    (d : B → E) (w : List B) {u : E → ι → ℝ}
    (hu : ∀ j, ContDiff ℝ ∞ (fun x => u x j)) (x : E) (i : ι) :
    iterDirectional d w (fun y => c.normalizedSpatialAction u y i) x =
      c.normalizedSpatialAction (fun y j => iterDirectional d w (fun z => u z j) y) x i +
        ((∑ j, ((leibnizSplits w).map fun (v,s) =>
          iterDirectional d v (fun y => c.normalizedLower y i j) x *
            iterDirectional d s (fun y => u y j) x).sum) -
          ∑ a, ∑ j, ((leibnizSplits w).map fun (v,s) =>
            iterDirectional d v (fun y => c.normalizedFlux a y i j) x *
              directional (c.direction a) (iterDirectional d s (fun y => u y j)) x).sum) := by
  let L (j : ι) (y : E) := c.normalizedLower y i j*u y j
  let A (a : J) (j : ι) (y : E) :=
    c.normalizedFlux a y i j*directional (c.direction a) (fun z => u z j) y
  have hL (j : ι) : ContDiff ℝ ∞ (L j) := (c.normalizedLower_smooth i j).mul (hu j)
  have hA (a : J) (j : ι) : ContDiff ℝ ∞ (A a j) :=
    (c.normalizedFlux_smooth a i j).mul (directional_smooth (hu j) (c.direction a))
  have hA' (a : J) : ContDiff ℝ ∞ (fun y => ∑ j, A a j y) := ContDiff.sum fun j _ => hA a j
  change iterDirectional d w (fun y => (∑ j, L j y)-∑ a, ∑ j, A a j y) x = _
  rw [iterDirectional_sub d w (ContDiff.sum fun j _ => hL j) (ContDiff.sum fun a _ => hA' a),
    iterDirectional_sum d w hL Finset.univ,iterDirectional_sum d w hA' Finset.univ]
  have h (a : J) := iterDirectional_sum d w (hA a) Finset.univ
  simp_rw [h]
  unfold L A normalizedSpatialAction
  simp_rw [iterDirectional_mul d w (c.normalizedLower_smooth i _) (hu _),
    iterDirectional_mul d w (c.normalizedFlux_smooth _ i _)
      (directional_smooth (hu _) (c.direction _)),
    iterDirectional_directional d _ _ (hu _),Finset.sum_add_distrib]
  ring

/-- The source produced by commuting a word of spatial derivatives
through the normalized equation. -/
def normalizedSpatialCommutator (c : StationarySymmetricSystem E ι J)
    (d : B → E) (w : List B) (u : E → ι → ℝ) (x : E) (i : ι) : ℝ :=
  iterDirectional d w (fun y => c.normalizedSpatialAction u y i) x -
    c.normalizedSpatialAction (fun y j => iterDirectional d w (fun z => u z j) y) x i

private theorem iterDirectional_slice (d : B → E) (w : List B)
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : E) :
    iterDirectional d w (fun y => f (t,y)) x =
      iterDirectional (fun b => (0,d b)) w f (t,x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
      simp only [iterDirectional]
      rw [funext ih]
      exact joint_spatial_directional (iterDirectional_smooth (fun b => (0,d b)) w hf) (d b) t x

/-- A spatial jet of a smooth solution satisfies the normalized
equation with the differentiated original force and the commutator.
The original equation is required on the whole slice at the time in question. -/
theorem hasDerivAt_iterDirectional_of_normalizedEquation
    (c : StationarySymmetricSystem E ι J) (d : B → E) (w : List B)
    {u : ℝ × E → ι → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (fun z => u z i))
    (t : ℝ) {F : E → ι → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (fun y => F y i))
    (h : ∀ x i, directional (1,0) (fun z => u z i) (t,x) =
      c.normalizedSpatialAction (fun y => u (t,y)) x i + F x i)
    (x : E) (i : ι) :
    HasDerivAt (fun s => iterDirectional d w (fun y => u (s,y) i) x)
      (c.normalizedSpatialAction (fun y j => iterDirectional d w (fun z => u (t,z) j) y) x i +
        c.normalizedSpatialCommutator d w (fun y => u (t,y)) x i +
        iterDirectional d w (fun y => F y i) x) t := by
  let dp (b : B) : ℝ × E := (0,d b)
  have hd := joint_time_hasDerivAt (iterDirectional_smooth dp w (hu i)) t x
  rw [← iterDirectional_directional dp w (1,0) (hu i)] at hd
  change HasDerivAt (fun s => iterDirectional (fun b => (0,d b)) w (fun z => u z i) (s,x))
    (iterDirectional (fun b => (0,d b)) w (directional (1,0) (fun z => u z i)) (t,x)) t at hd
  simp_rw [← iterDirectional_slice d w (hu i),
    ← iterDirectional_slice d w (directional_smooth (hu i) (1,0)),h] at hd
  have hU (j : ι) : ContDiff ℝ ∞ (fun y => u (t,y) j) :=
    (hu j).comp (contDiff_const.prodMk contDiff_id)
  have hA : ContDiff ℝ ∞ (fun y => c.normalizedSpatialAction (fun z => u (t,z)) y i) := by
    unfold normalizedSpatialAction
    exact (ContDiff.sum fun j _ => (c.normalizedLower_smooth i j).mul (hU j)).sub
      (ContDiff.sum fun a _ => ContDiff.sum fun j _ => (c.normalizedFlux_smooth a i j).mul
        (directional_smooth (hU j) (c.direction a)))
  rw [iterDirectional_add d w hA (hF i)] at hd
  convert hd using 1
  unfold normalizedSpatialCommutator
  ring

end
end ExtremalKerr.StationarySymmetricSystem
