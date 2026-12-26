# Finite-time blow-up for the unforced classical Kirchhoff equation on smooth bounded domains

Jianuo Xu · Version 2

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Source archive](paper/source.zip) · [Independent statements](Challenge.lean) · [Lean library](Kirchhoff.lean) · [Acceptance checks](Acceptance.lean)

A vibrating string or membrane can have constant energy while energy moves to finer and finer scales. Here the wave speed depends only on the total strain. For every nonempty bounded open set $\Omega\subset\mathbb R^d$ with smooth boundary, $d\ge 1$, we construct a real solution of

$$
u_{tt}+(1+S(u))Au=0,\qquad A=-\Delta_D,\qquad
S(u)=\int_\Omega |\nabla u|^2\,dx,\qquad u|_{\partial\Omega}=0.
$$

**Theorem D.** The data belong to $D_\infty(A)^2$, where $D_\infty(A)=\bigcap_{k\ge 0}D(A^k)$ on real Lebesgue $L^2$. The unique smooth solution has a finite maximal lifespan $T>0$ and is smooth on every $[0,\tau]\times\overline\Omega$ with $\tau<T$. The doubled energy $\|u_t\|_2^2+S+S^2/2$ is constant. The state converges weakly in $H^1_0\times L^2$ to a smooth pair of strictly smaller energy. No sequence of states approaching $T$ from the left converges strongly. On this **same solution**, for every real $\sigma>0$,

$$
\|A^{1/2+\sigma}u(t)\|_2^2+\|A^\sigma u_t(t)\|_2^2
\asymp \left(\frac{\log^2(1/(T-t))}{T-t}\right)^{4\sigma}
\longrightarrow +\infty\qquad(t\uparrow T).
$$

Both bounds apply at all sufficiently late times. The data, lifespan and bounds can depend on the domain. The bounds can also depend on $\sigma$.

## What the comparison covers

[Comparator](comparator.json) checks the following declarations in the `Kirchhoff` namespace. The theorem numbers refer to the [version 2 manuscript](paper/main.tex).

| Result | Lean proof | Scope |
| --- | --- | --- |
| Theorem D | [`domain_blowup`](Kirchhoff/Domains/Blowup.lean) | The classical solution above, from geometry alone |
| Theorem 5 | [`spectral_blowup`](Kirchhoff/Spectral.lean) | Real Hilbert spaces with the frequency covering property below |
| Theorem 1 | [`classical_blowup`](Kirchhoff/Blowup.lean) | Dirichlet string on $(0,\pi)$, conserved energy, no strong terminal state and full divergence for all $\sigma>0$ |
| Theorems A and B | [`approximation_and_obstruction`](Kirchhoff/Second/Results.lean) | One string solution, its finite-mode approximations and the obstruction to weak continuation for its data |
| Theorem C and both consequences | [`two_mode_separation`](Kirchhoff/Second/Results.lean) | Two-mode solutions on one energy surface of the string |

**Spectral criterion.** Let $A$ be nonnegative and self-adjoint on a real Hilbert space. Assume there is an orthonormal family with eigenvalues $\nu_i^2$, $\nu_i>0$, and constants $C,r_0>0$ such that for every $r\ge r_0$ some $i$ satisfies $|\nu_i-r|\le C$. The same energy law, finite lifespan, rate and loss of strong compactness hold with $S=\|A^{1/2}u\|^2$. All nonnegative powers of the state are smooth paths. The family may be incomplete. The constructed orbit lies in its closed span. For this orbit Lean realizes real powers by the closed multiplier graph on the positive point spectrum. The rest of the spectrum is unrestricted. Maximality is among solutions for which $u,u',Au,Au'$ are smooth Hilbert paths and $(Au)'=Au'$, with no support restriction on competitors.

**Interval results.** Use the energy norm squared $\|u_x\|_2^2+\|v\|_2^2$.

* **A.** Take any finite sine data converging to the blow-up data in this norm. At any nonnegative times $t_j\to T$, including $t_j=T$, their global solutions converge weakly to the same terminal state. The lower limit of the squared distance to it is at least $1/(1/2000-B)\ge 2000$, with $0\le B\le1/4000$ from that state. No subsequence converges strongly. Fourier truncations and truncations rescaled to the initial energy for all large indices both qualify.
* **B.** A weak solution continuous in the energy space with these limiting data cannot stay below or at its initial energy on $[0,T]$. Any such continuation must exceed it at some $0<t<T$. In particular there is no global energy-conserving weak solution in this class. The modal and integral definitions agree by `Kirchhoff.Second.weak_iff_hilbertWeak`. This leaves other solution classes open.
* **C.** For each $T_0>0$ and integer $m\ge1$, two global smooth solutions on frequencies $5m,18m$ have doubled energy $2\,002\,000$. Their distance is at most $C\exp(-cm(T_0-t))$ for $t\le T_0$ and at least $\delta$ for $t\ge T_0$, with the same positive constants for all $m,T_0$. Uniform continuity fails at every fixed positive time on this energy surface. Even allowing any finite loss of derivatives in the output gives no uniform estimate with a positive Hölder exponent. The exact ratio $5:18$ belongs to this interval result.

The default build also proves [`strengthened_blowup`](Kirchhoff/Blowup.lean), including the rate, smooth weak trace, energy deficit, ordinary Sobolev divergence and smooth uniqueness for the string. The [bounded-law corollary](Kirchhoff/Corollaries.lean) chooses the law using the solution. These additional declarations are checked in project acceptance. The separate conditional prescribed-law result in Appendix C lies outside the formal claim.

## From finite certificates to a classical wave

1. [Integer interval arithmetic](Kirchhoff/Certificate/Certified.lean) certifies 91 return boxes and 93 transitions. The [Taylor flights](Kirchhoff/Certificate/Flights.lean) use 1,646 intermediate states. The [connection theorem](Kirchhoff/CertifiedConnections.lean) and [finite matching](Kirchhoff/Analysis/GenerationBlowup.lean) use the different responses of two periodic motions to a frequency change.
2. [Real modes](Kirchhoff/RealModes/Blowup.lean) use one frequency selection for all truncations. The chosen frequencies, divided by a common scale, approximate a half-unit grid. Counting weights control the tails. The actual frequencies drive the differential equations. Restoring time and displacement gives the law $1+S$ exactly.
3. [Dirichlet spectrum](Kirchhoff/Domains/Spectrum/Concrete.lean) starts from the closure of the compactly supported test-function gradient graph. An interior cut-off plane wave gives frequency coverage even without smooth boundary. [Boundary regularity](Kirchhoff/Domains/Embedding/Regular.lean) and [reconstruction](Kirchhoff/Domains/Reconstruction/Solution.lean) produce jointly smooth representatives on closed cylinders. [Uniqueness](Kirchhoff/Domains/Uniqueness/Maximal.lean) compares all smooth solutions. The [precise statement](Kirchhoff/Statement.lean#L641) includes existence of a Dirichlet eigenbasis and gives the real-order conclusions in every such basis.

## Mathematical sources

The transfer idea comes from [Ghisi and Gobbino's road map](https://doi.org/10.1088/1361-6544/ad0e1c). Their [subsequent paper, §8](https://arxiv.org/pdf/2609.14502v1#page=21) treats a specially chosen law, forcing and a selected geometric spectrum. Remark 8.2 specifies that scope. Remark 8.3 suggests a periodic one-dimensional extension. Here the law is fixed, the equation is unforced, and the domain proof establishes the needed additive frequency bound.

On the string we use [Ghisi and Gobbino’s definition of weak solution](https://doi.org/10.1007/s00030-024-00933-8) (Definition 2.1). Theorem A answers the general subsequence question in §4 negatively even at one fixed time. Their positive result for Galerkin limits with common spectral gap cutoffs is discussed in §5 of the paper. [Continuous dependence in a stronger topology](https://doi.org/10.1137/23M1556393) and [equicontinuity for a different tension law](https://arxiv.org/abs/2608.25047v1) concern other regimes.

[Arosio and Panizzi](https://doi.org/10.1090/S0002-9947-96-01532-2) give the local theory and study continuity with respect to the data. Ghisi and Gobbino study a single mode in a two-mode system, proving [orbital stability at small energy](https://doi.org/10.1088/0951-7715/14/5/314) and, for a different class of laws, [instability at large energy on the same energy surface](https://doi.org/10.5802/afst.1006). For the affine law, [Cazenave and Weissler](https://doi.org/10.1090/qam/1388017) obtain exponential convergence to a simple mode for certain frequency ratios at high energy. [Baldi, Giuliani, Guardia and Haus](https://doi.org/10.4171/AIHPC/110) control the timing of Sobolev norm oscillations over a finite interval for global solutions on tori. These works provide context. The proof here uses the project's certified two-mode returns to separate two smooth Dirichlet solutions at every time after a prescribed instant.

The choice of boundary data draws on [Silvestre's SQG construction, §§9–11](https://hexagonmath.org/abs/2612.02082v1) and [Xu's gSQG construction, §4](https://hexagonmath.org/abs/2612.07945v1). Silvestre matches two graph traces by choosing a missing coefficient. Xu normalizes a transported functional to select initial data for a forced mode. Here the normalized pullback of an endpoint projection selects a line for a homogeneous passive oscillator. The active equations determine its amplitude. The same trial transfer matrices select this line and propagate the oscillator. The proof imports neither formalization and uses no numerical data from either project.

The section derivative includes the return-time correction described by [Zgliczyński, §5.1](https://doi.org/10.1007/s102080010025). The background on local graphs and their parameter dependence is due to [Abbondandolo and Majer](https://doi.org/10.4064/sm177-2-2) and [Robbin](https://doi.org/10.1215/ijm/1256052514). The return boxes, enclosures and proof of the sequence estimates are specific to this construction.

Appendix D proves the fixed point principle used in the matching. Its finite incidence argument adapts [Ivanov's ordered formulation](https://arxiv.org/abs/1902.00827v2) of [Scarf's replacement rule](https://doi.org/10.2307/1909383). The [Lean proof](Kirchhoff/Cascade/Brouwer.lean) includes this argument.

The interpretation of real powers uses [Teschl, Theorems 3.2 and 3.6](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=115). [Hunter’s notes](https://math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=122) give the boundary regularity and embedding used in the short analytic proof. For a related eigenvalue gap bound see [Chen, Zheng and Yang, Theorem 1.5](https://doi.org/10.2140/pjm.2016.282.293). The Lean proof derives the frequency estimate directly and constructs the regularity bounds it needs.

## Reproduction

Use [Elan](https://github.com/leanprover/elan) with the pinned Lean 4.37.1 and [Mathlib revision](lake-manifest.json). Run from a trusted checkout. The first build verifies the arithmetic certificates and is substantially longer than an incremental build.

```sh
lake exe cache get
lake build
lake env lean -j1 Acceptance.lean
lake build Challenge Solution
```

The complete [verification script](scripts/verify.sh) includes both [independent numerical integrations](regression/README.md), witness checks, a default build, the acceptance declarations, a library-wide dependency and axiom audit and `lake check --paranoid`. Use `sh scripts/verify.sh`, or `sh scripts/verify.sh --lean-only` to omit the numerical reruns. In a trusted macOS checkout the script can retry without sandboxing after a recognized sandbox startup failure and input checks. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The Lean proof checks the integer witnesses without relying on external numerical answers.

```lean
import Kirchhoff

#check Kirchhoff.spectral_blowup
#check Kirchhoff.domain_blowup
#print Kirchhoff.Domains.Profile
#print axioms Kirchhoff.domain_blowup
```

[Challenge](Challenge.lean) imports only Mathlib. Its five named theorems have intentional `sorry` placeholders for the independent specification. [Solution](Solution.lean) imports the proved declarations from the library, which has no dependency on Challenge. The proof development has no unresolved placeholders. To compare on supported Linux, run `lake comparator --config comparator.json` in a fresh checkout. The [manual workflow](.github/workflows/palomar.yml) calls the pinned Palomar full preflight on the selected GitHub revision.

To typeset the paper, extract [source.zip](paper/source.zip) and run `latexmk -pdf -no-shell-escape main.tex`. The archive contains the same single self-contained TeX file as [paper/main.tex](paper/main.tex).

## Provenance and license

This version extends [the original string formalization](https://github.com/x-jn/kirchhoff-blowup/tree/4b330a2d82b80b1d2d35148af923ff28271aed96) of [Hexagon 2612.07938v1](https://hexagonmath.org/abs/2612.07938v1). It adds the interval results A, B and C, the spectral criterion and Theorem D. Jianuo Xu is the author and responsible maintainer. OpenAI Codex was the only AI tool used. Codex agents generated most of the text, developed arguments, wrote Lean proofs, produced certificate data, compared statements and ran checks. The author reports that no part of the contribution has been both checked and understood by a human. Automated checks establish results about the Lean declarations. The [metadata](formalization.yaml) records the sources, production process and review scope.

© 2026 Jianuo Xu. The paper, original Lean development, certificates and accompanying scripts are licensed under [Creative Commons Attribution 4.0 International](LICENSE). Third-party works and dependencies retain their respective licenses.
