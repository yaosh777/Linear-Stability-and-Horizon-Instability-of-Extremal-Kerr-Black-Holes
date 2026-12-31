import ExtremalKerr.CompactFrequency

/-! Endpoint amplitude and derivative estimates on the quantitative ray segment. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Filter Endpoint
open scoped Topology

theorem cutoff_formula (k b c lam : ℂ) :
    cutoff k b c lam = max 1 (4*cost b (c*(-I*k)) lam) := by
  unfold cutoff Endpoint.radius Endpoint.integralCost cost
  congr 1
  ring

theorem norm_real_sign {s : ℝ} (hs : s^2 = 1) : ‖(s:ℂ)‖ = 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mpr
    (sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (by norm_num)))

theorem tail_coordinates {s θ X : ℝ} {k : ℂ}
    (hs : s^2 = 1) (hk : k ≠ 0) (hX : 0 < X) :
    let Y := line θ (outwardLog s ‖k‖ X)
    ‖toRay k (endpointPosition s Y)‖ = X ∧
    (toRay k (endpointPosition s Y)).re = X*(Radial.phase (k.arg+s*θ)).im := by
  have hp := norm_pos_iff.mpr hk
  have h := tail_coords (k := k) (θ := θ) (t := Real.log (X/‖k‖)) hs
  rw [Real.exp_log (div_pos hX hp)] at h
  have he : ‖k‖*(X/‖k‖) = X := by field_simp
  rw [he] at h
  exact h

theorem infinity_rayA_ge {ζ κ : ℂ} (hζ : ζ ≠ 0) {X : ℝ} (hX : 0 < X) :
    X ≤ rayA ζ κ (outwardLog 1 ‖ζ‖ X) := by
  have hp := norm_pos_iff.mpr hζ
  have he : ‖ζ‖*(X/‖ζ‖) = X := by field_simp
  unfold rayA outwardLog
  rw [one_mul,Real.exp_log (div_pos hX hp),he]
  exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by positivity))

theorem horizon_rayA_ge {ζ κ : ℂ} (hk : κ ≠ 0) {X : ℝ} (hX : 0 < X) :
    X ≤ rayA ζ κ (outwardLog (-1) ‖κ‖ X) := by
  have hp := norm_pos_iff.mpr hk
  have he : ‖κ‖/(X/‖κ‖)⁻¹ = X := by field_simp
  unfold rayA outwardLog
  rw [neg_one_mul,Real.exp_neg,Real.exp_log (div_pos hX hp),he]
  exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (by positivity))

theorem tail_estimates {M m E S L s X : ℝ} {ζ k c : ℂ}
    (hM : 0 < M) (hζ : 0 ≤ ζ.im) (hB : ParameterBounds M m E S ζ L)
    (hs : s^2 = 1) (hk : k ≠ 0) (hkL : ‖k‖ ≤ L) (hcL : ‖c‖ ≤ L)
    (hηk : ζ.im ≤ etaFactor M*‖k‖)
    (hangle : k.arg+s*angle ζ (kappa M m ζ) = meanAngle ζ (kappa M m ζ))
    (hψ : 0 < meanAngle ζ (kappa M m ζ)) (hψ' : meanAngle ζ (kappa M m ζ) < Real.pi)
    (hX : X ∈ Icc (tailStart L) (tailStart L+1/height ζ (kappa M m ζ)))
    (F : LogEnd s (logQ M m E S ζ) k (2*M*ζ) c (angularValue M m E S ζ)) :
    let Y := line (angle ζ (kappa M m ζ)) (outwardLog s ‖k‖ X)
    tailConstant M L * ‖k‖/X ≤ ‖(F.state Y).1‖^2 ∧
      (tailConstant M L/4)*‖k‖*X ≤ ‖(F.state Y).2‖^2 := by
  let θ := angle ζ (kappa M m ζ)
  let Y := line θ (outwardLog s ‖k‖ X)
  let h := height ζ (kappa M m ζ)
  let b := 2*(M:ℂ)*ζ
  let lam := angularValue M m E S ζ
  let K := cost b (c*(-I*k)) lam
  let w := toRay k (endpointPosition s Y)
  have hh : 0 < h := height_pos hψ hψ'
  have hL : 0 ≤ L := zero_le_one.trans hB.one
  have hK := endpoint_cost_bound hL hkL hB.coulomb hcL hB.angular
  have hK' : 0 ≤ costBound L := costBound_nonneg hL
  have hcut : cutoff k b c lam < X := by
    rw [cutoff_formula,max_lt_iff]
    have hR : tailStart L ≤ X := hX.1
    unfold tailStart at hR
    change K ≤ costBound L at hK
    exact ⟨by linarith, by linarith⟩
  have hpos : 0 < X := (cutoff_pos _ _ _ _).trans hcut
  have hZ : ‖w‖ = X := (tail_coordinates (k := k) (θ := θ) hs hk hpos).1
  have hwRe : w.re = h*‖w‖ := by
    have he := (tail_coordinates (k := k) (θ := θ) hs hk hpos).2
    change w.re = X*(Radial.phase (k.arg+s*θ)).im at he
    rw [show k.arg+s*θ = meanAngle ζ (kappa M m ζ) from hangle,height_phase] at he
    rw [hZ,mul_comm h X]
    exact he
  have hY : Y ∈ strip s k (cutoff k b c lam) :=
    tail_member hs (by rwa [hangle]) (by rwa [hangle])
      (Real.log_lt_log (div_pos (cutoff_pos _ _ _ _) (norm_pos_iff.mpr hk))
        (div_lt_div_of_pos_right hcut (norm_pos_iff.mpr hk)))
  have hw : w ∈ openRegion (cutoff k b c lam) :=
    strip_maps hk (cutoff_pos _ _ _ _) hY
  have hb : |b.re| ≤ L := (abs_re_le_norm _).trans hB.coulomb
  have h8 : 8*K ≤ ‖w‖ := by
    rw [hZ]
    have hR : tailStart L ≤ X := hX.1
    unfold tailStart at hR
    change K ≤ costBound L at hK
    linarith
  have hder : 2*(‖b‖+1/2+2*K) ≤ ‖w‖ := by
    rw [hZ]
    have hR : tailStart L ≤ X := hX.1
    unfold tailStart at hR
    have hb' : ‖b‖ ≤ L := hB.coulomb
    change K ≤ costBound L at hK
    linarith
  have hfield := tail_field_square F.bound hk hw h8 hζ hM.le hh (height_le_one _ _)
    (hL.trans (tailStart_gt hB.one).le) (by positivity : 0 ≤ 2*L)
    (by rw [hZ]; exact hX.2) hwRe
    (eta_height hM hζ hB hh.le) hηk (b_im _ _) hb
  have hd := logarithmic_derivative_lower (norm_real_sign hs) F.bound hw h8 hder
  let v := endpointState s (outgoingField k b F.amplitude) (outgoingMomentum k b F.amplitude) Y
  change tailConstant M L * ‖k‖/‖w‖ ≤ ‖v.1‖^2 at hfield
  change ‖w‖/2*‖v.1‖ ≤ ‖v.2‖ at hd
  rw [hZ] at hfield hd
  change tailConstant M L * ‖k‖/X ≤ ‖(F.state Y).1‖^2 ∧ _
  rw [F.agreement hY]
  refine ⟨hfield,?_⟩
  have hd' := pow_le_pow_left₀ (show 0 ≤ X/2*‖v.1‖ by positivity) hd 2
  rw [mul_pow] at hd'
  apply le_trans _ hd'
  apply le_trans _ (mul_le_mul_of_nonneg_left hfield (sq_nonneg (X/2)))
  apply le_of_eq
  field_simp
  ring

theorem ray_current_limit {s θ : ℝ} {q : ℂ → ℂ} {k b c lam γ : ℂ}
    (hs : s^2 = 1) (hk : k ≠ 0) (hb : 0 ≤ b.im)
    (hL : 0 < k.arg+s*θ) (hH : k.arg+s*θ < Real.pi)
    (F : LogEnd s q k b c lam) :
    Tendsto (fun t : ℝ => current γ (F.state (line θ (s*t))).1 (F.state (line θ (s*t))).2)
      atTop (𝓝 0) := by
  have h := outgoing_limit hs hk hb hL hH F.bound F.agreement
  have hc := (current_continuous γ).continuousAt.tendsto.comp h
  simpa [Function.comp_def,current] using hc

end
end ExtremalKerr.Radial.Entire
