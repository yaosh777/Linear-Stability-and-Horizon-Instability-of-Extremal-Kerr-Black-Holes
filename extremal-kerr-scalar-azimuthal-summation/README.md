# Absolute Summability of Azimuthal Modes for Massless Scalar Fields on Extremal Kerr

Shaohui Yao  
College of Physics, Nanjing University of Aeronautics and Astronautics, Nanjing, China

This project covers the estimates in Theorem 2 (*Absolute summation over azimuthal numbers*) of *Linear Stability and Horizon Instability of Extremal Kerr Black Holes — Scalar Fields and Linearized Vacuum Gravity*. The [project entry point](ExtremalKerr.lean) imports [KerrCauchyModeBound.lean](ExtremalKerr/KerrCauchyModeBound.lean). The main theorem is `ExtremalKerr.Solves.absolute_azimuthal_cauchy_bounds`.

## Theorem 2

Set $a=M>0$ and $\tau=v-r$. Consider a smooth solution of the massless Klein–Gordon equation $\square_g\phi=0$ for all future times. The Cauchy data $F=(f,h)$ consist of the field and its derivative along the future unit normal on the slice $\tau=0$. Both vanish for $r>R_0$, where $R_0\ge M$. They may be nonzero on the horizon. In Lean, `Solves` specifies the solution through its smooth extensions, the equation and the initial conditions. The predicate `Localized` specifies the support condition.

Let $P_m$ be the Fourier projection of order $m$ under axial rotations. Set $F_m=P_mF$ and $\phi_m=P_m\phi$. Using the induced metric on the initial slice, define
$$
\mathcal N_k(F)=\|f\|_{H^{k+1}}+\|h\|_{H^k}.
$$

For each $m\in\mathbb Z$, take the weighted supremum over the entire closed exterior before summing over the modes.
$$
A_m=\sup_{\tau\ge0,\ r\ge M,\ \omega\in\mathbb S^2} r|\phi_m(\tau,r,\omega)|.
$$

There exist nonnegative constants $C_1,C_2$ depending only on $M,R_0$ such that
$$
A_m\le C_1\mathcal N_2(F_m),\qquad
\sum_{m\in\mathbb Z}A_m\le C_2\mathcal N_2(F)\le C_2\mathcal N_4(F).
$$

The same $C_1$ works for every integer mode. The estimate for the sum uses the original, unprojected data and allows infinitely many azimuthal modes. The main theorem proves that each set of values is bounded above (`BddAbove`) and that the series converges (`Summable`). The definition `modeSup` uses the modulus of the Fourier coefficient to compute $A_m$ because the azimuthal phase factor in the projection has modulus one.

## Source guide

| Step in the proof | Lean files and declarations |
| --- | --- |
| Smooth solutions and localized data | `Solves` in [GeometricReduction.lean](ExtremalKerr/GeometricReduction.lean) and `Localized` in [CauchyData.lean](ExtremalKerr/CauchyData.lean) |
| Commutation of axial projection with differential operators | `Chart.project_wave` and `Chart.project_normal` in [ChartModeProjection.lean](ExtremalKerr/ChartModeProjection.lean) |
| Initial data and support of the projected solution | `Solves.projected` and `Localized.projected` in [CauchyModeProjection.lean](ExtremalKerr/CauchyModeProjection.lean) |
| Induced Sobolev norms and comparison of orders | `inducedCauchySobolevNorm`, `inducedCauchySobolevNorm₄` and `inducedCauchySobolevNorm_le_order_four` in [CauchySobolevEnergy.lean](ExtremalKerr/CauchySobolevEnergy.lean) |
| Weighted suprema and the sum on the closed exterior | `modeSup` and `AbsoluteBound` in [Synthesis.lean](ExtremalKerr/Synthesis.lean) and `Solves.closed_cauchySobolev_bound` in [KerrCauchySobolevBound.lean](ExtremalKerr/KerrCauchySobolevBound.lean) |
| Individual mode estimates and Theorem 2 | `Solves.mode_cauchySobolev_bound` and `Solves.absolute_azimuthal_cauchy_bounds` in [KerrCauchyModeBound.lean](ExtremalKerr/KerrCauchyModeBound.lean) |

## Build and verification

This standalone project contains 361 local modules copied from `formalization`, including the main theorem and all its transitive dependencies. It uses Lean 4.34.1 and Mathlib v4.34.1. Run the following commands from the project root.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

On Windows, [Verify.ps1](Verify.ps1) can reuse a precompiled copy of the same Mathlib version. Replace the example paths with your Mathlib root and the directory containing the Lean executables.

```powershell
.\Verify.ps1 -MathlibRoot 'D:\Mathlib' -LeanBin 'D:\Lean\bin' -Jobs 4
```

The script compiles all local modules and the entry point in dependency order in a temporary directory, runs [Audit.lean](Audit.lean) and removes the build files. The audit lists the solution hypotheses, the definitions of the azimuthal mode supremum and the initial data norms, and the types and axiom dependencies of the main theorem and related results.
