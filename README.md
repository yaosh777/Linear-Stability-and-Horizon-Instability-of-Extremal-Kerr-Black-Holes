# Linear Stability and Horizon Instability of Extremal Kerr Black Holes

Manuscript of Linear Stability and Horizon Instability of Extremal Kerr Black Holes. This archive contains the manuscript PDF, its LaTeX source, the BibTeX bibliography, and two Lean 4 formalizations with their accompanying verification papers and LaTeX sources.

**Shaohui Yao**  
College of Physics, Nanjing University of Aeronautics and Astronautics, Nanjing, China

## Manuscript

[Read the manuscript](extremal-kerr-linear-1-11.pdf) · [LaTeX source](extremal-kerr-linear-1-11.tex) · [BibTeX bibliography](extremal-kerr-linear-1-11.bib)

## Formal verification

| Result | Verification paper | LaTeX source | Lean 4 project |
| --- | --- | --- | --- |
| Uniform boundedness of massless scalar fields | [PDF](formal-verification-extremal-kerr-scalar-uniform-boundedness.pdf) | [TeX](formal-verification-extremal-kerr-scalar-uniform-boundedness.tex) | [Source and build instructions](extremal-kerr-scalar-uniform-boundedness/README.md) |
| Absolute summability of azimuthal modes | [PDF](formal-verification-extremal-kerr-scalar-azimuthal-summation.pdf) | [TeX](formal-verification-extremal-kerr-scalar-azimuthal-summation.tex) | [Source and build instructions](extremal-kerr-scalar-azimuthal-summation/README.md) |

Both Lean projects take a smooth solution with localized initial data as given. Each project describes its hypotheses, theorem statements and verification steps in its own README.

## Building the documents

Run XeLaTeX, BibTeX and then XeLaTeX twice on `extremal-kerr-linear-1-11`. Keep the bibliography in the same directory as the manuscript source. Each verification paper has an embedded bibliography and can be built with two passes of XeLaTeX.

## Licenses

The manuscript, the two verification papers and their LaTeX and bibliography files are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The Lean projects are distributed under the MIT License. See the licenses for [uniform boundedness](extremal-kerr-scalar-uniform-boundedness/LICENSE) and [azimuthal summability](extremal-kerr-scalar-azimuthal-summation/LICENSE).
