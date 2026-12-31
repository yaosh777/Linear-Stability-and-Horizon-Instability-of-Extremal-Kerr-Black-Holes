import ExtremalKerr.RayHeight
import ExtremalKerr.TailPhaseLower
import ExtremalKerr.QuantitativeCurrent

/-! Uniform endpoint constants on bounded Kerr frequency sets. -/

namespace ExtremalKerr.Radial.Entire
noncomputable section
open Complex Set Endpoint

structure ParameterBounds (M m E S : ℝ) (ζ : ℂ) (L : ℝ) : Prop where
  one : 1 ≤ L
  frequency : ‖ζ‖ ≤ L
  horizon : ‖kappa M m ζ‖ ≤ L
  coulomb : ‖2*(M:ℂ)*ζ‖ ≤ L
  angular : ‖angularValue M m E S ζ‖ ≤ L
  azimuth : |m| ≤ L

def frequencyScale (M K : ℝ) := (2+2*M^2+3*M)*K

theorem bounded_parameters {M m E S K : ℝ} {ζ : ℂ} (hM : 0 ≤ M) (hK : 1 ≤ K)
    (hζ : ‖ζ‖ ≤ K) (hm : |m| ≤ K) (hl : ‖angularValue M m E S ζ‖ ≤ K) :
    ParameterBounds M m E S ζ (frequencyScale M K) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hcoef : 1 ≤ 2+2*M^2+3*M := by nlinarith [sq_nonneg M]
  have hlarge : K ≤ frequencyScale M K := le_mul_of_one_le_left hK₀ hcoef
  refine ⟨hK.trans hlarge,hζ.trans hlarge,?_,?_,hl.trans hlarge,hm.trans hlarge⟩
  · unfold kappa
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,norm_pow,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
    unfold frequencyScale
    nlinarith [mul_le_mul_of_nonneg_left hζ (show 0 ≤ 2*M^2 by positivity),
      mul_le_mul_of_nonneg_left hm hM, mul_nonneg (sq_nonneg M) hK₀,mul_nonneg hM hK₀]
  · simp only [norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
    unfold frequencyScale
    nlinarith [mul_le_mul_of_nonneg_left hζ (show 0 ≤ 2*M by positivity),
      mul_nonneg (sq_nonneg M) hK₀,mul_nonneg hM hK₀]

def costBound (L : ℝ) := Real.exp (4*Real.pi*L)*(L^4+2*L^3+2*L^2+2*L)

theorem costBound_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ costBound L := by unfold costBound; positivity

theorem endpoint_cost_bound {L : ℝ} (hL : 0 ≤ L) {k b c lam : ℂ}
    (hk : ‖k‖ ≤ L) (hb : ‖b‖ ≤ L) (hc : ‖c‖ ≤ L) (hl : ‖lam‖ ≤ L) :
    cost b (c*(-I*k)) lam ≤ costBound L := by
  let v := c*(-I*k)
  have hv : ‖v‖ ≤ L^2 := by
    unfold v
    simp only [norm_mul,norm_neg,norm_I,one_mul,sq]
    exact mul_le_mul hc hk (norm_nonneg _) hL
  have hres : residualBound I b v lam ≤ L^4+2*L^3+2*L^2+2*L := by
    unfold residualBound
    have h₁ := (norm_sub_le (2*I*v-lam) (I*b)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    have h₂ : ‖2*I*v‖ ≤ 2*L^2 := by
      simpa only [norm_mul,norm_I,norm_ofNat,mul_one] using
        mul_le_mul_of_nonneg_left hv (show 0 ≤ (2:ℝ) by norm_num)
    have h₃ : ‖2*b*v‖ ≤ 2*L^3 := by
      calc
        _ = 2*(‖b‖*‖v‖) := by rw [norm_mul,norm_mul,norm_ofNat,mul_assoc]
        _ ≤ 2*(L*L^2) := mul_le_mul_of_nonneg_left (mul_le_mul hb hv (norm_nonneg _) hL) (by norm_num)
        _ = _ := by ring
    have h₄ : ‖v^2‖ ≤ L^4 := by rw [norm_pow,show L^4 = (L^2)^2 by ring]; exact pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [show ‖I*b‖ = ‖b‖ by simp] at h₁
    linarith
  have hratio : ratioBound b ≤ Real.exp (4*Real.pi*L) := by
    unfold ratioBound
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ((abs_re_le_norm b).trans hb) (by positivity)
  exact mul_le_mul hratio hres (by unfold residualBound; positivity) (Real.exp_pos _).le

def tailStart (L : ℝ) := 2+2*L+12*costBound L
def etaFactor (M : ℝ) := max 1 (1/(2*M^2))
def tailExponent (M L : ℝ) :=
  tailStart L+1+2*M*((2*L)*(tailStart L+1)+etaFactor M)+2*Real.pi*L
def tailConstant (M L : ℝ) := Real.exp (-tailExponent M L)^2/4

theorem tailConstant_pos (M L : ℝ) : 0 < tailConstant M L := by unfold tailConstant; positivity

theorem tailStart_gt {L : ℝ} (hL : 1 ≤ L) : L < tailStart L := by
  unfold tailStart
  linarith [costBound_nonneg (zero_le_one.trans hL)]

theorem eta_frequency {M m : ℝ} {ζ : ℂ} (hM : 0 < M) :
    ζ.im ≤ etaFactor M*‖ζ‖ ∧ ζ.im ≤ etaFactor M*‖kappa M m ζ‖ := by
  constructor
  · exact (im_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · have h := im_le_norm (kappa M m ζ)
    rw [kappa_im] at h
    have hp : 0 < 2*M^2 := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ hp]
    simpa only [mul_comm] using h

theorem eta_height {M m E S L : ℝ} {ζ : ℂ} (hM : 0 < M) (hζ : 0 ≤ ζ.im)
    (hB : ParameterBounds M m E S ζ L) (hh : 0 ≤ height ζ (kappa M m ζ)) :
    ζ.im ≤ (2*L)*height ζ (kappa M m ζ) := by
  have hk : 0 ≤ (kappa M m ζ).im := by rw [kappa_im]; positivity
  exact (im_le_height hk hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB.frequency (by norm_num)) hh)

end
end ExtremalKerr.Radial.Entire
