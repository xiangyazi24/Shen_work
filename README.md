# Chemotaxis Systems with Logistic Source in Lean 4: Traveling Waves, Boundedness, Persistence and Stabilization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25396426.svg)](https://doi.org/10.5281/zenodo.25396426)

A Lean 4 formalization, built on Mathlib, of three papers on parabolic–elliptic chemotaxis systems of
Keller–Segel type with a logistic source and power-type nonlinearities: traveling fronts on the real line,
and boundedness, uniform persistence and global stabilization on bounded domains. The library has about
473,000 lines in 1,399 modules. A scan of every declaration of the library, and of every constant its types
and proofs use, meets only the axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`.

The systems are

$$u_t=u_{xx}-\chi\,(u^m v_x)_x+u(1-u^\alpha),\qquad 0=v_{xx}-v+u^\gamma\qquad (x\in\mathbb R)$$

on the whole line (Part I), and

$$u_t=\Delta u-\chi_0\nabla\cdot\Big(\frac{u^m}{(1+v)^\beta}\nabla v\Big)+au-bu^{1+\alpha},\qquad 0=\Delta v-\mu v+\nu u^\gamma$$

with homogeneous Neumann boundary conditions on a bounded domain (Parts II and III; the formalization works on
the unit interval).

## Source papers

| Part | Paper |
|---|---|
| I | Wenxian Shen, *Existence, uniqueness, stability, and monotonicity of traveling waves for repulsion/attraction chemotaxis models with logistic type source*, [arXiv:2605.04401](https://arxiv.org/abs/2605.04401) |
| II | Le Chen, Ian Ruau and Wenxian Shen, *Chemotaxis models with signal-dependent sensitivity and a logistic-type source, I: Boundedness and global existence*, [arXiv:2512.14858](https://arxiv.org/abs/2512.14858) |
| III | Le Chen, Ian Ruau and Wenxian Shen, *Chemotaxis models with signal-dependent sensitivity and a logistic-type source, II: Persistence and stabilization*, [arXiv:2604.02599](https://arxiv.org/abs/2604.02599) |

## Main results

| Area | Formalized results | Lean |
|---|---|---|
| Traveling fronts (Part I) | Existence of fronts connecting $(1,1)$ to $(0,0)$ for every admissible speed, in both sign regimes of $\chi$ (Theorem 1.1); nonlinear stability of fronts in a weighted space for $\chi\le 0$ and for $0<\chi<1/2$ at the critical exponent (Theorem 1.2, corrected); uniqueness in the regular wave class for the same ranges of $\chi$ (Theorem 1.3); global existence of the Cauchy problem for $\chi\le 0$ (Proposition 1.1) and stability of the constant state (Proposition 1.2); the estimates of Lemmas 2.2–2.5, 5.1 and 5.3 | [`Chemotaxis/Paper1`](Chemotaxis/Paper1) |
| Boundedness (Part II) | Boundedness and global existence under weak cross diffusion (Theorem 1.2, corrected) and for positive sensitivity under the four alternatives of Theorem 1.3 (corrected), local existence and the maximal-continuation alternative (Proposition 1.1, corrected), global existence for nonpositive sensitivity and $m\ge 1$ (Theorem 1.1), and the $L^p$–$L^\infty$ machinery (Propositions 2.1–2.4 and 2.5(2), Lemmas 2.5, 3.1, 4.1) | [`Chemotaxis/Paper2`](Chemotaxis/Paper2) |
| Persistence and stabilization (Part III) | Uniform persistence (Theorem 2.1, corrected); linear stability and global exponential stability of the constant solutions (Theorems 2.2–2.4); global stability in the minimal model at the printed thresholds, through the sharp Neumann Poincaré inequality on $(0,1)$ (Theorem 2.5), with its extension from $m=1$ to $1\le m<2$, to $m=2$ under an admissibility condition, and to small sensitivity for every $m>1$. The exponential $C^1$ convergence of Theorems 2.2–2.5 holds from a positive time on (erratum E8) | [`Chemotaxis/Paper3`](Chemotaxis/Paper3) |
| Beyond the papers | Finite-time loss of a positive lower bound for $0<m<1$, on the interval and on smooth bounded domains in every dimension, answering the question left open in Part II, Remark 1.1(2); for $m=3$, a nonconstant steady state below the linear stability threshold, so that global stability fails there; the far-left threshold $\chi=4$ for fronts | [`Chemotaxis/SlowChemotaxis`](Chemotaxis/SlowChemotaxis), [`Chemotaxis/HigherDim`](Chemotaxis/HigherDim), [`research_notes`](research_notes) |

Every paper item, the Lean declaration that proves it, and the exact form of each statement (domain, parameter
range, hypotheses, form of the conclusion) are listed in [`docs/STATEMENTS.md`](docs/STATEMENTS.md).

## Corrected statements

Where a printed statement needed a different formulation, the library proves the corrected form, and the
change is documented with a Lean witness. The mathematical account is
[`ERRATA_MATHEMATICAL.pdf`](ERRATA_MATHEMATICAL.pdf) ([LaTeX](ERRATA_MATHEMATICAL.tex)); the formalization
companion is [`ERRATA.pdf`](ERRATA.pdf) ([LaTeX](ERRATA.tex), [index](ERRATA.md)).

| | Paper | Correction |
|---|---|---|
| E1 | I, Theorems 1.2–1.3 | the weight window and the moving frame of the stability estimate |
| E2 | I, Lemma 4.2(2) | the constant subsolution fails on part of the printed trap set; it holds under $\lvert\chi\rvert M^\gamma\le 1/2$ |
| E3 | II, Theorem 1.2 | false for $a>0=b$; true under $a=0$ or $b>0$ |
| E4 | II, Theorem 1.3(iv) | an exponent condition is needed in alternative (iv) |
| E5 | II, Proposition 1.1 | the alternative holds on the maximal continuation |
| E6 | II, Lemma 2.7 | the hypothesis holds only for $t>0$ while the conclusion includes $t=0$; false as written ($u=t^{-1}$) |
| E7 | III, Theorem 2.1(1) | false for $a=0<b$; part (1) holds for $a,b>0$ and for $a=b=0$ |
| E8 | III, Theorems 2.2–2.5 | the $C^1$ estimate holds from a positive time on, not from $t=0$ for continuous data |

## Building

The project is pinned to Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
(see `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`).

```bash
lake exe cache get
lake build
```

With the Mathlib cache, a build from scratch takes about an hour on a four-core machine.

## Repository layout

- `Chemotaxis/Paper1`, `Chemotaxis/Paper2`, `Chemotaxis/Paper3`: the three papers.
- `Chemotaxis/PDE`, `Chemotaxis/Analysis`, `Chemotaxis/Wiener`, `Chemotaxis/PaperOne`: heat kernels, Neumann
  semigroups, elliptic resolvents, Wiener-algebra estimates and other shared analysis.
- `Chemotaxis/SlowChemotaxis`, `Chemotaxis/HigherDim`: finite-time vanishing for $0<m<1$ and local existence on
  smooth bounded domains.
- `research_notes/`: mathematical and formalization notes for the results beyond the papers.
- `docs/STATEMENTS.md`: the statement table.
- `verification/`: the whole-library axiom scan (`LibraryAxiomScan.lean`) and the derivations of the implied
  statements (`ImpliedStatements.lean`).

## Citation

```bibtex
@software{huang_chemotaxis_lean_2026,
  author    = {Huang, Xiang},
  title     = {Chemotaxis Systems with Logistic Source in Lean 4: Traveling Waves, Boundedness, Persistence and Stabilization},
  year      = {2026},
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25396426},
  url       = {https://doi.org/10.5281/zenodo.25396426}
}
```

The DOI [10.5281/zenodo.25396426](https://doi.org/10.5281/zenodo.25396426) always resolves to the latest release; each release also has its own
version DOI (version 1.0.0: [10.5281/zenodo.25396427](https://doi.org/10.5281/zenodo.25396427)). The same metadata is in [`CITATION.cff`](CITATION.cff)
(GitHub's "Cite this repository").

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
