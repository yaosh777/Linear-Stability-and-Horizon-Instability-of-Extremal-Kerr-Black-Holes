# Uniform Boundedness and Absolute Summability of Azimuthal Modes for Massless Scalar Fields on Extremal Kerr

Shaohui Yao  
College of Physics, Nanjing University of Aeronautics and Astronautics, Nanjing, China

This Lean 4 library starts with smooth, radially localized Cauchy data on the closed initial exterior of an extremal Kerr black hole. It constructs a smooth future solution of the massless Klein–Gordon equation, proves uniqueness of the physical field and establishes two estimates uniform in time. The data may be nonzero on the horizon and may have arbitrary angular dependence.

## Main results

Both statements are in [KerrGeometricScalarBound.lean](ExtremalKerr/KerrGeometricScalarBound.lean). The [library entry point](ExtremalKerr.lean) imports their full dependency graph.

| Result | Lean declaration |
| --- | --- |
| Theorem 1. Uniform boundedness on the closed exterior | `ExtremalKerr.LocalizedScalarData.uniform_boundedness` |
| Theorem 2. Absolute summation over azimuthal numbers | `ExtremalKerr.LocalizedScalarData.absolute_azimuthal_bounds` |

Fix $a=M>0$ and $R_0\ge M$. In ingoing coordinates set $\tau=v-r$. Write $F=(f,h)$ for the initial field and its derivative along the future unit normal on $\Sigma_0=\{\tau=0,\ r\ge M\}$. Each component vanishes for $r>R_0$. With the induced metric on $\Sigma_0$, put

$$
\mathcal N_k(F)=\lVert f\rVert_{H^{k+1}(\Sigma_0)}
                 +\lVert h\rVert_{H^k(\Sigma_0)}.
$$

**Theorem 1.** Each such datum determines a unique smooth physical field $\phi$ on the closed future exterior. A constant $C$ depending only on $M,R_0$ gives both estimates for every $\delta>0$,

$$
\sup_{\tau\ge0,\ r\ge M,\ \Omega\in\mathbb S^2}r|\phi|
   \le C\mathcal N_2(F),\qquad
\sup_{\tau\ge0,\ r\ge M+\delta,\ \Omega\in\mathbb S^2}|\phi|
   \le \frac{C}{M+\delta}\mathcal N_2(F).
$$

The statement includes `BddAbove` for each set of values and an explicit bound on its real supremum. The `AbsoluteBound` conclusion also gives a pointwise bound and Fourier reconstruction at each exterior point.

**Theorem 2.** Let $P_m$ denote the Fourier projection under axial rotation. Write $F_m=P_mF$, $\phi_m=P_m\phi$ and $A_m=\sup_{\tau\ge0,\ r\ge M,\ \Omega\in\mathbb S^2} r|\phi_m|$. There are constants $C_1,C_2$ depending only on $M,R_0$ such that

$$
A_m\le C_1\mathcal N_2(F_m)\quad (m\in\mathbb Z),\qquad
\sum_{m\in\mathbb Z}A_m\le C_2\mathcal N_2(F)\le C_2\mathcal N_4(F).
$$

The same $C_1$ applies to every integer $m$. The theorem proves boundedness for each mode and `Summable` for the sequence of its suprema. The azimuthal phase has unit modulus, so `modeSup` uses the absolute value of the Fourier coefficient. The polar angle ranges over $[0,\pi]$ at every $m$.

## Mathematical definitions and proof

1. [KerrInitialExtension.lean](ExtremalKerr/KerrInitialExtension.lean) defines the geometric initial slice and smoothness by local smooth representatives. [KerrScalarCauchyExistence.lean](ExtremalKerr/KerrScalarCauchyExistence.lean) defines `LocalizedScalarData` and proves `LocalizedScalarData.exists_smooth_solution`. The construction extends the initial data, solves a first-order system for each real component and recovers the scalar field.
2. [GeometricReduction.lean](ExtremalKerr/GeometricReduction.lean) defines `Solves` using [the coordinate operator](ExtremalKerr/Wave.lean) $\rho^2\square_g$ and [the unit-normal derivative](ExtremalKerr/Localization.lean). The equation is imposed at $\tau>0,\ r>M,\ 0<\theta<\pi$, and the traces at $\tau=0$ on the open spatial chart. The two smooth ambient representatives restrict to the sphere and extend to the poles and the horizon. `Solves.unique` identifies the fields on the closed future exterior. The ambient extensions away from that region can differ.
3. [KerrModePair.lean](ExtremalKerr/KerrModePair.lean), [RealModePair.lean](ExtremalKerr/RealModePair.lean) and [KerrGreen.lean](ExtremalKerr/KerrGreen.lean) treat the radial equation. [KerrRealProfileInversion.lean](ExtremalKerr/KerrRealProfileInversion.lean) recovers the solution from its real-frequency profile. [KerrDyadicPointwiseBound.lean](ExtremalKerr/KerrDyadicPointwiseBound.lean) and [Synthesis.lean](ExtremalKerr/Synthesis.lean) lead to the summable bounds and Fourier reconstruction.
4. In [CauchyTimeJets.lean](ExtremalKerr/CauchyTimeJets.lean), `Solves.positionTrace` and `Solves.normalTrace` identify the initial traces of the solution representatives with the prescribed data on the open chart. [CauchySobolevEnergy.lean](ExtremalKerr/CauchySobolevEnergy.lean) defines `inducedCauchySobolevNorm` and `inducedCauchySobolevNorm₄` using those traces. The integrals run over the support collar $M\le r\le R_0$. [KerrCauchySobolevBound.lean](ExtremalKerr/KerrCauchySobolevBound.lean) controls the field and the sum in the order-two norm.
5. [CauchyModeProjection.lean](ExtremalKerr/CauchyModeProjection.lean) proves that the projected field solves the equation for the projected data. [KerrCauchyModeBound.lean](ExtremalKerr/KerrCauchyModeBound.lean) applies the same estimate to every projection. Both main theorems invoke the geometric existence result internally.

## Verification

The [toolchain](lean-toolchain) specifies Lean 4.34.1. [lake-manifest.json](lake-manifest.json) pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and records all eight transitive package revisions. The library has 437 local modules and one entry point.

### Lake

Run the following commands from the project directory with Lean and Git available. The first command retrieves the Mathlib build cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

### Windows with precompiled Mathlib

[Verify.ps1](Verify.ps1) takes the root of a precompiled Mathlib checkout at the pinned revision. Its dependencies must be available under `.lake/packages`. The compiler defaults to `lean.exe` on the search path. The optional `-LeanBin` argument selects the directory containing the compiler.

```powershell
.\Verify.ps1 -MathlibRoot 'D:\Mathlib' -LeanBin 'D:\Lean\bin' -Jobs 2
```

Replace the example directories with the local paths. The script constructs the import graph, compiles all local modules in a fresh temporary directory, runs the audit and removes its build products. Use `-Jobs 1` on systems with limited memory.

### Axiom audit

[Audit.lean](Audit.lean) prints the definitions, the two theorem statements and the axiom dependencies of the main results and selected intermediate theorems. It also checks the transitive axioms of every theorem declaration in the imported project modules. It fails on any local axiom or any theorem using an axiom outside `propext`, `Classical.choice` and `Quot.sound`. This excludes `sorryAx`.

With Lean 4.34.1, the audit of this version checked 5,306 theorem declarations in 438 modules, including the library entry point. Each main theorem depends on exactly the three standard axioms listed above. Running the audit directly and through Lake with the same compiled modules produced identical output.
