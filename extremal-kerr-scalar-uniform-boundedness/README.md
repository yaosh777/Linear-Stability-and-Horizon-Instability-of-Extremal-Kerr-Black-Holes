# Uniform Boundedness of Massless Scalar Fields on Extremal Kerr

Shaohui Yao  
College of Physics, Nanjing University of Aeronautics and Astronautics, Nanjing, China

This standalone project contains 329 local modules extracted from `linear-1-11/formalization`. They comprise [KerrPointwiseBound.lean](ExtremalKerr/KerrPointwiseBound.lean) and all its transitive local dependencies. The project uses Lean 4.34.1 and Mathlib v4.34.1.

In his 2025 paper [The stability problem for extremal black holes, §5.4](https://link.springer.com/article/10.1007/s10714-025-03394-1), Mihalis Dafermos asks whether massless scalar fields on extremal Kerr arising from general regular localized data remain bounded for all future times even in regions away from the horizon. The result here allows arbitrary angular dependence and includes every integer azimuthal mode.

## Theorem and hypotheses

Fix $a=M>0$ and use the ingoing time coordinate $v$ to define $\tau=v-r$. Let $\phi$ be a given smooth complex solution of $\square_{g_{M,M}}\phi=0$. On the initial slice $\tau=0$, assume that the field $f$ and its [derivative along the future unit normal](ExtremalKerr/Localization.lean) $g$ vanish for $r>R_0$, where $R_0\ge M$. The data may be nonzero on the horizon.

In the [project entry point](ExtremalKerr.lean), the theorem `ExtremalKerr.Solves.uniform_bound_away_from_horizon` gives a single real constant $B\ge0$ such that for every $\delta>0$,

$$
\sup_{\substack{\tau\ge0,\ r\ge M+\delta\\
0\le\theta\le\pi,\ \widetilde\varphi\in\mathbb R/(2\pi\mathbb Z)}}
|\phi(\tau,r,\theta,\widetilde\varphi)|
\le \frac{B}{M+\delta}.
$$

The original theorem `ExtremalKerr.Solves.exterior_uniform_bound` gives this estimate for a fixed $\delta>0$. The corollary in the entry point first applies `Solves.closed_uniform_bound` to bound $r|\phi|$ on the closed exterior, then uses `AbsoluteBound.supremum` to restrict that bound to each exterior region. It proves that the set of values is bounded above (`BddAbove`) and gives an estimate for its supremum (`sSup`).

**Scope of the proof**  The hypothesis `Solves M f g u v` assumes two smooth real functions whose restrictions to the unit sphere define the complex solution. The equation and the initial conditions hold in the open coordinate chart. Smooth extension covers both poles. Constructing a global smooth future solution for arbitrary admissible data remains a separate existence problem.

## Source guide

| Topic | Definitions and theorems |
| --- | --- |
| Extremal Kerr coordinates and scalar field equation | [Geometry.lean](ExtremalKerr/Geometry.lean) and `Chart.wave` in [Wave.lean](ExtremalKerr/Wave.lean) |
| Spherical embedding and smooth fields | `embed` in [SphereEmbedding.lean](ExtremalKerr/SphereEmbedding.lean) and `Smooth.field` in [AmbientData.lean](ExtremalKerr/AmbientData.lean) |
| Geometric Cauchy data and localization | `Solves` in [GeometricReduction.lean](ExtremalKerr/GeometricReduction.lean) and `Localized` in [CauchyData.lean](ExtremalKerr/CauchyData.lean) |
| Real-frequency inversion and summable bounds for all azimuthal modes | [KerrRealProfileInversion.lean](ExtremalKerr/KerrRealProfileInversion.lean) and [KerrPointwiseBound.lean](ExtremalKerr/KerrPointwiseBound.lean) |
| Fourier reconstruction and the exterior supremum | `AbsoluteBound` in [Synthesis.lean](ExtremalKerr/Synthesis.lean) and `exteriorValues` in [Inversion.lean](ExtremalKerr/Inversion.lean) |

## Build and verification

Run the following commands from the project root.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

On Windows, if matching versions of Lean and precompiled Mathlib are available, you can also run [Verify.ps1](Verify.ps1). Replace the example paths with your local directories.

```powershell
.\Verify.ps1 -LeanBin 'D:\Lean\bin' -MathlibRoot 'D:\Mathlib' -Jobs 4
```

The script reads the local dependencies from the entry point, compiles them in a temporary directory, runs [Audit.lean](Audit.lean) and removes the build files. `Audit.lean` prints the theorem types, definitions of the hypotheses and axiom dependencies. The standard Lean axioms include `propext`, `Classical.choice` and `Quot.sound`.
