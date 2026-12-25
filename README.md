# Finite-time blow-up for the unforced classical Kirchhoff string

Jianuo Xu

[Paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Theorem statement](Challenge.lean) · [Proof](Kirchhoff/Blowup.lean)

Consider the string on $0<x<\pi$ with zero displacement at both endpoints and no forcing. Write $A=-\partial_{xx}$ for the positive Dirichlet Laplacian and $S(t)=\int_0^\pi |u_x(t,x)|^2\,dx$. The equation is

$$
u_{tt}+(1+S(t))Au=0.
$$

Theorem 1 gives real initial data in every integer power domain of $A$ and a smooth solution on $[0,T)$ for a finite $T>0$. Its doubled energy $\|u_t\|_2^2+S+S^2/2$ is constant. Nevertheless, the pair $(u,u_t)$ has no strong limit in $D(A^{1/2})\times L^2$ at $T$. For this same solution and **every real** $\sigma>0$,

$$
\lim_{t\uparrow T}\left(\|A^{1/2+\sigma}u(t)\|_2^2+\|A^\sigma u_t(t)\|_2^2\right)=+\infty.
$$

The divergence holds along the full left limit. Continuation in weaker solution classes is a separate question.

## Reading the proof

The [definitions](Kirchhoff/Statement.lean) use Lebesgue measure and the normalized sine basis. The mode with index $n\geq 0$ has eigenvalue $(n+1)^2$. The [operator comparison](Kirchhoff/PDE/Topology.lean) identifies the spectral formulation with the Dirichlet one.

1. [Finite returns](Kirchhoff/Certificate/Certified.lean). Integer interval calculations enclose the dynamics at 91 nodes. Lean checks the Taylor steps, signed corrections and estimates for 93 transitions. The [checkpoint proofs](Kirchhoff/Certificate/Flights.lean) use 1,646 intermediate states.
2. [Connecting orbits](Kirchhoff/CertifiedConnections.lean). Two periodic motions respond differently to a small change of frequency. The block construction in Appendix A gives two transfers in three modes. Two planar connections close the four-stage pattern.
3. [Passage to the string](Kirchhoff/Analysis/GenerationBlowup.lean). The construction matches phases, signs and return times across stages, places successive transfers on the integer spectrum and passes to a limit of finite systems. Energy travels to higher frequencies in a finite time.
4. [Conclusion](Kirchhoff/Blowup.lean). The theorem `Kirchhoff.strengthened_blowup` also gives a weak trace with a positive energy deficit, a rate, Sobolev divergence and smooth uniqueness. Its projection `Kirchhoff.classical_blowup` proves Theorem 1. The [bounded-law corollary](Kirchhoff/Corollaries.lean) chooses a law using the solution. The separate prescribed-law implication in Appendix C is outside the formal claim.

## Reproducing the result

Install [Elan](https://github.com/leanprover/elan), then run these commands from the repository root. The toolchain pins Lean 4.37.1 and the manifest pins Mathlib. The first build checks the arithmetic certificates and takes considerably longer than an incremental build.

```sh
lake exe cache get
lake build
lake build Solution Challenge
```

The proof can be imported independently.

```lean
import Kirchhoff

example : Kirchhoff.ClassicalBlowup := Kirchhoff.classical_blowup
#print axioms Kirchhoff.classical_blowup
```

The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof needs no output from an external arithmetic program at build time. To regenerate the witnesses and reproduce the two independent integrations in the paper, follow the [computation guide](regression/README.md).

[Comparator](comparator.json) selects only `Kirchhoff.classical_blowup`. The Mathlib-only [Challenge](Challenge.lean) repeats the definitions and leaves that theorem as an intentional `sorry`. It builds separately and emits the corresponding warning. The [Solution](Solution.lean) imports the proof and has no dependency on the Challenge.

On a supported Linux host, start from a fresh checkout and run `lake comparator --config comparator.json` for a local comparison. The [Palomar preflight](.github/workflows/palomar.yml) runs the full pinned verification workflow on the selected GitHub revision. [Project metadata](formalization.yaml) records the sources, scope and production process.

To typeset the paper with pdfLaTeX, run `latexmk -pdf -no-shell-escape main.tex` from `paper/`. The [source archive](paper/source.zip) contains the same self-contained manuscript submitted to Hexagon as `hexagon:2612.07938`.

## License

© 2026 Jianuo Xu. The paper, Lean proof, certificates and accompanying scripts are licensed under [Creative Commons Attribution 4.0 International](LICENSE) (CC BY 4.0). Dependencies retain their own licenses.
