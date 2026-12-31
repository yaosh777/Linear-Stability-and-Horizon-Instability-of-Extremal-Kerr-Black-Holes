import ExtremalKerr.KerrSystemMatrices
import ExtremalKerr.SmoothDataExtension

/-! Passage from localized geometric data on the closed Kerr initial
slice to smooth, compactly supported data in the ambient coordinates. -/

namespace ExtremalKerr.Chart.Energy.Frame
noncomputable section

open Filter Set
open scoped ContDiff Topology

/-- The closed initial exterior in the radius and sphere coordinates. -/
def kerrInitialSlice (M : ℝ) : Set WaveCoordinates :=
  {x | M ≤ x 0 ∧ (x 1)^2+(x 2)^2+(x 3)^2 = 1}

theorem isClosed_kerrInitialSlice (M : ℝ) : IsClosed (kerrInitialSlice M) := by
  have h : Continuous (fun x : WaveCoordinates => (x 1)^2+(x 2)^2+(x 3)^2) :=
    (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2)
  exact (isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_eq h continuous_const)

theorem isCompact_kerrInitialSlice_truncated (M R₀ : ℝ) :
    IsCompact (kerrInitialSlice M ∩ {x | x 0 ≤ R₀}) := by
  let B := max (max |M| |R₀|) 1
  have hB : 1 ≤ B := le_max_right _ _
  refine (isCompact_closedBall (0 : WaveCoordinates) B).of_isClosed_subset
    ((isClosed_kerrInitialSlice M).inter (isClosed_le (continuous_apply 0) continuous_const)) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)]
  obtain ⟨⟨hm,hs⟩,hR⟩ := hx
  intro i
  fin_cases i
  · rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))).trans
      ((neg_abs_le M).trans hm),hR.trans ((le_abs_self _).trans
        ((le_max_right _ _).trans (le_max_left _ _)))⟩
  · change |x 1| ≤ B
    exact (abs_le_of_sq_le_sq (by nlinarith only [hs,sq_nonneg (x 2),sq_nonneg (x 3)])
      zero_le_one).trans hB
  · change |x 2| ≤ B
    exact (abs_le_of_sq_le_sq (by nlinarith only [hs,sq_nonneg (x 1),sq_nonneg (x 3)])
      zero_le_one).trans hB
  · change |x 3| ≤ B
    exact (abs_le_of_sq_le_sq (by nlinarith only [hs,sq_nonneg (x 1),sq_nonneg (x 2)])
      zero_le_one).trans hB

/-- The initial spherical chart takes values in the closed exterior
slice, also at the two poles. -/
theorem waveSpatial_embed_mem_kerrInitialSlice {M r : ℝ} (hr : M ≤ r) (θ a : ℝ) :
    waveSpatial (embed (0,r,θ,a)) ∈ kerrInitialSlice M := by
  refine ⟨hr,?_⟩
  change (Real.sin θ*Real.cos a)^2+(Real.sin θ*Real.sin a)^2+(Real.cos θ)^2 = 1
  calc
    _ = Real.sin θ^2*(Real.cos a^2+Real.sin a^2)+Real.cos θ^2 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq,mul_one,Real.sin_sq_add_cos_sq]

/-- Smoothness up to the boundary, expressed by local smooth
representatives in the radius and sphere embedding. -/
def SmoothOnKerrInitialSlice {M : ℝ} (f : kerrInitialSlice M → ℝ) : Prop :=
  ∀ x : kerrInitialSlice M, ∃ V ∈ 𝓝 (x : WaveCoordinates), ∃ g : WaveCoordinates → ℝ,
    ContDiffOn ℝ ∞ g V ∧ ∀ y : kerrInitialSlice M, (y : WaveCoordinates) ∈ V → g y = f y

/-- The radius and two Cartesian sphere coordinates in a hemisphere chart. -/
def kerrSliceChart (j k : Fin 3) (x : WaveCoordinates) : ℝ × ℝ × ℝ :=
  (x 0,x j.succ,x k.succ)

/-- Smoothness in local hemisphere coordinates suffices for local
smoothness in the embedding, including at the horizon. -/
theorem SmoothOnKerrInitialSlice.of_localCharts {M : ℝ} {f : kerrInitialSlice M → ℝ}
    (hf : ∀ x : kerrInitialSlice M, ∃ j k : Fin 3, ∃ W ∈ 𝓝 (kerrSliceChart j k x),
      ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g W ∧
        ∀ᶠ y in 𝓝 (x : WaveCoordinates), ∀ hy : y ∈ kerrInitialSlice M,
          g (kerrSliceChart j k y) = f ⟨y,hy⟩) :
    SmoothOnKerrInitialSlice f := by
  intro x
  obtain ⟨j,k,W,hW,g,hg,he⟩ := hf x
  have hp : ContDiff ℝ ∞ (kerrSliceChart j k) :=
    (contDiff_apply ℝ ℝ 0).prodMk ((contDiff_apply ℝ ℝ j.succ).prodMk
      (contDiff_apply ℝ ℝ k.succ))
  let V := kerrSliceChart j k ⁻¹' W ∩
    {y | ∀ hy : y ∈ kerrInitialSlice M, g (kerrSliceChart j k y) = f ⟨y,hy⟩}
  have hV : V ∈ 𝓝 (x : WaveCoordinates) :=
    inter_mem (hp.continuous.continuousAt.preimage_mem_nhds hW) he
  refine ⟨V,hV,g ∘ kerrSliceChart j k,hg.comp hp.contDiffOn (fun y hy => hy.1),?_⟩
  exact fun y hy => hy.2 y.property

/-- Coordinate projection to radius and sphere variables is smooth. -/
theorem waveSpatial_smooth : ContDiff ℝ ∞ waveSpatial := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd.fst
  · exact contDiff_snd.snd.snd.fst
  · exact contDiff_snd.snd.snd.snd

@[simp] theorem waveSpatial_waveEvent (t : ℝ) (x : WaveCoordinates) :
    waveSpatial (waveEvent t x) = x := by
  funext i
  fin_cases i <;> rfl

/-- A localized geometric datum has a smooth ambient representative
whose restriction to the complete ambient initial slice has compact support. -/
theorem exists_kerrInitial_extension {M R₀ : ℝ} (f : kerrInitialSlice M → ℝ)
    (hf : SmoothOnKerrInitialSlice f) (hR : ∀ x : kerrInitialSlice M, R₀ < x.val 0 → f x = 0) :
    ∃ (F : Smooth Ambient) (K : Set WaveCoordinates), IsCompact K ∧
      (∀ x ∉ K, F.val (waveEvent 0 x) = 0) ∧
      ∀ x : kerrInitialSlice M, F.val (waveEvent 0 x) = f x := by
  let A := kerrInitialSlice M ∩ {x | x 0 ≤ R₀}
  have hA : IsCompact A := isCompact_kerrInitialSlice_truncated M R₀
  have hzero (x : kerrInitialSlice M) (hx : x.val ∉ A) : f x = 0 :=
    hR x (lt_of_not_ge fun hr => hx ⟨x.property,hr⟩)
  obtain ⟨G,hG,hGc,hGf⟩ := exists_compact_smooth_extension
    (isClosed_kerrInitialSlice M) hA f hf hzero
  refine ⟨⟨G ∘ waveSpatial,hG.comp waveSpatial_smooth⟩,tsupport G,hGc,?_,?_⟩
  · intro x hx
    change G (waveSpatial (waveEvent 0 x)) = 0
    rw [waveSpatial_waveEvent]
    exact image_eq_zero_of_notMem_tsupport hx
  · intro x
    change G (waveSpatial (waveEvent 0 x)) = f x
    rw [waveSpatial_waveEvent]
    exact hGf x

/-- Two localized data admit ambient representatives supported in the
same compact set of the ambient initial slice. -/
theorem exists_kerrInitial_pair_extension {M R₀ : ℝ} (f g : kerrInitialSlice M → ℝ)
    (hf : SmoothOnKerrInitialSlice f) (hg : SmoothOnKerrInitialSlice g)
    (hRf : ∀ x : kerrInitialSlice M, R₀ < x.val 0 → f x = 0)
    (hRg : ∀ x : kerrInitialSlice M, R₀ < x.val 0 → g x = 0) :
    ∃ (F G : Smooth Ambient) (K : Set WaveCoordinates), IsCompact K ∧
      (∀ x ∉ K, F.val (waveEvent 0 x) = 0) ∧ (∀ x ∉ K, G.val (waveEvent 0 x) = 0) ∧
      ∀ x : kerrInitialSlice M, F.val (waveEvent 0 x) = f x ∧ G.val (waveEvent 0 x) = g x := by
  obtain ⟨F,Kf,hKf,hF,hFf⟩ := exists_kerrInitial_extension f hf hRf
  obtain ⟨G,Kg,hKg,hG,hGg⟩ := exists_kerrInitial_extension g hg hRg
  refine ⟨F,G,Kf ∪ Kg,hKf.union hKg,?_,?_,fun x => ⟨hFf x,hGg x⟩⟩
  · exact fun x hx => hF x fun h => hx (Or.inl h)
  · exact fun x hx => hG x fun h => hx (Or.inr h)

end
end ExtremalKerr.Chart.Energy.Frame
