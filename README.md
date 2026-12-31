# Linear Stability and Horizon Instability of Extremal Kerr Black Holes

*Scalar Fields and Linearized Vacuum Gravity*

**Shaohui Yao**  
College of Physics, Nanjing University of Aeronautics and Astronautics, Nanjing, China

**[Read the main manuscript](extremal-kerr-linear-1-11.pdf)** · Version 2 · December 31, 2026

The main manuscript studies massless scalar fields and linearized vacuum gravity on extremal Kerr. The companion paper gives a self-contained treatment of the first two scalar field theorems. The Lean 4 project constructs the solution from smooth Cauchy data of compact radial support and proves both theorems on the closed future exterior, including the event horizon.

## Documents

| Document | PDF | Source | Bibliography |
| --- | --- | --- | --- |
| Linear Stability and Horizon Instability of Extremal Kerr Black Holes | [Manuscript](extremal-kerr-linear-1-11.pdf) | [TeX](extremal-kerr-linear-1-11.tex) | [BibTeX](extremal-kerr-linear-1-11.bib) |
| Uniform Boundedness and Absolute Summability of Azimuthal Modes for Massless Scalar Fields on Extremal Kerr | [Companion paper](extremal-kerr-scalar-boundedness.pdf) | [TeX](extremal-kerr-scalar-boundedness.tex) | [BibTeX](extremal-kerr-scalar-boundedness.bib) |
| A Lean 4 Proof from Smooth Cauchy Data | [Proof note](extremal-kerr-scalar-boundedness-lean.pdf) | [TeX](extremal-kerr-scalar-boundedness-lean.tex) | Included in the TeX source |
| Lean Checklist | [Verification checklist](extremal-kerr-scalar-boundedness-lean-checklist.pdf) | [Lean project](extremal-kerr-scalar-boundedness/) | |

## Theorems 1 and 2

The checklist uses the equation numbers of the proof note. The same estimates appear on pages 7–8 of the main manuscript, page 2 of the companion paper and page 1 of the proof note.

| Quantity or result | Main manuscript | Companion paper | Proof note |
| --- | --- | --- | --- |
| Sobolev norm of the data | (5) | (1) | (1) |
| Azimuthal projection | (7) | (2) | (2) |
| Theorem 1. Uniform boundedness | (9)–(10) | (4)–(5) | (3) |
| Theorem 2. Absolute summability of azimuthal modes | (11) | (6) | (4) |

Both declarations are in [KerrGeometricScalarBound.lean](extremal-kerr-scalar-boundedness/ExtremalKerr/KerrGeometricScalarBound.lean).

- Theorem 1 — `ExtremalKerr.LocalizedScalarData.uniform_boundedness`
- Theorem 2 — `ExtremalKerr.LocalizedScalarData.absolute_azimuthal_bounds`

The [project README](extremal-kerr-scalar-boundedness/README.md) describes the hypotheses, build and [axiom audit](extremal-kerr-scalar-boundedness/Audit.lean). Page 7 of the checklist gives the source checksum and commands for reproducing the audit. Run them from the Lean project directory with the original line endings.

## Building the documents

For the main manuscript and the companion paper, keep each bibliography with the matching TeX source. Run XeLaTeX, BibTeX and two more passes of XeLaTeX on each document. For the proof note, run XeLaTeX twice. The checklist is supplied as a PDF.

## Version history and licenses

The [first version](https://doi.org/10.5281/zenodo.25398891) included two separate Lean projects. Version 2 combines the two results in one project and includes the existence and uniqueness argument for the scalar field.

The documents, their LaTeX sources and bibliographies are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean project is distributed under the [MIT License](extremal-kerr-scalar-boundedness/LICENSE).
