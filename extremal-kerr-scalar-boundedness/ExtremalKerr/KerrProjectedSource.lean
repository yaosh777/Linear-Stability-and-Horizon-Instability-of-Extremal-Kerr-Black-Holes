import ExtremalKerr.KerrContourGreenPatch
import ExtremalKerr.KerrModeSource

/-! The contour-projected radial response to compactly supported angular-valued forcing. -/

namespace ExtremalKerr.AngularSpectral
noncomputable section
open Complex Set Metric
open Radial.Entire

local instance : NormedSpace ℝ AngularCoefficients := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ AngularCoefficients := IsScalarTower.restrictScalars ℝ ℂ _

def kerrContourSource {M : ℝ} (hM : 0 < M) (m : ℤ) (c : ℂ) (r : ℝ) (ζ : ℂ)
    (J : ℝ → AngularCoefficients) (y : ℝ) : AngularCoefficients :=
  normalizedCircle (fun ν => angularResolvent m (kerrModePotential M m ζ) ν
    (kerrModeResponse hM (m:ℝ) (ζ,ν) J y)) c r

def kerrContourSourceDeriv {M : ℝ} (hM : 0 < M) (m : ℤ) (c : ℂ) (r : ℝ) (ζ : ℂ)
    (J : ℝ → AngularCoefficients) (y : ℝ) : AngularCoefficients :=
  normalizedCircle (fun ν => angularResolvent m (kerrModePotential M m ζ) ν
    (kerrModeResponseDeriv hM (m:ℝ) (ζ,ν) J y)) c r

end
end ExtremalKerr.AngularSpectral
