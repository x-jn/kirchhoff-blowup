# Reading the formal statements

The theorem numbers and labels refer to [the version 2 paper](../paper/main.tex). The [acceptance file](../Acceptance.lean) prints the hypotheses, main predicates and axiom dependencies as seen by a client of `import Kirchhoff`. All declaration names below are relative to `Kirchhoff`. The [coverage table](coverage.tsv) points to the proof modules.

## Theorem D · `domain_blowup`

The input consists of a positive natural dimension and a nonempty bounded open subset of real Euclidean space with [regular boundary](../Kirchhoff/Domains/Cone/Regular.lean). At each boundary point the set is given locally by the positive side of a smooth defining function with nonzero differential. The proof converts this to the local graph condition. No global parametrization, connectedness, spectral datum or solution is required of the caller.

[`Domains.Blowup`](../Kirchhoff/Statement.lean#L667) first asserts that a Dirichlet eigenbasis exists. It then fixes $T,u,v,Z,p,q,z$ before quantifying over bases or real exponents. The fields of `Domains.Profile` have the following meanings.

| Fields | Interpretation |
| --- | --- |
| `pos`, `initial`, `states` | $T$ is a positive finite real. At every $0\le t<T$, the energy state $Z(t)$ represents $u(t),v(t)$ almost everywhere. Both components belong to every integer power domain, in particular at zero. |
| `solution` | $u,v$ are jointly smooth on $[0,T)\times\overline\Omega$, vanish on the boundary and satisfy $u_t=v$ and the equation for $v_t$ in the interior. Time derivatives at zero are right derivatives. [Restriction](../Kirchhoff/Domains/Equation.lean) gives every compact closed cylinder. |
| `maximal`, `unique` | The admissible smooth lifespans for these data have greatest element $T$. Every competing smooth solution agrees on the common interval, including boundary points. |
| `energy` | The pointwise representatives have constant doubled energy $\int_\Omega v^2+S+S^2/2$ with $S=\int_\Omega\|\nabla u\|^2$. |
| `smoothTrace`, `weakTrace`, `gap` | The weak limit $z$ of the whole state has smooth Dirichlet representatives $p,q$ in all integer power domains and strictly lower doubled energy. |
| `noLimit`, `noStrongSeq` | There is no strong limit and no strongly convergent sequence of states with times approaching $T$ from the left. |
| `domains`, `rate`, `blowup` | The powers exist along the path in every Dirichlet basis. For every real $\sigma>0$, the higher squared energy satisfies the two-sided bound and tends to infinity along the left neighborhood filter `𝓝[<] T`. |

### Measure, form and operator

[`Domains.Basic`](../Kirchhoff/Domains/Basic.lean) uses real $L^2$ for Lebesgue measure restricted to $\Omega$. The form space `V` is the closure of the pairs $(f,\nabla f)$ for smooth compactly supported test functions inside $\Omega$. On open sets projection onto the function is injective. The ambient product topology gives the usual $H^1_0$ topology. The weak trace is in the weak topology of this entire form space times $L^2$.

[`IsDirichletImage`](../Kirchhoff/Statement.lean#L574) tests the gradient pairing against the entire form space. `DirichletIterate` includes intermediate graph membership, starting with the identity at order zero. This defines `DInfinity` without any reference to a basis. The [positive self-adjoint operator](../Kirchhoff/Domains/Spectrum/Operator.lean) has compact resolvent. Its [real eigenbasis](../Kirchhoff/Domains/Spectrum/Concrete.lean) and the estimate $|\nu_i-r|\le C$ for every $r\ge 1$ follow from boundedness, openness, nonemptiness and positive dimension. The [residual estimate](../Kirchhoff/Domains/Quasimode/Residual.lean) uses both real components of a cut-off plane wave. Parseval locates a nearby eigenvalue even if the spectrum has multiplicities.

The [power multiplier](../Kirchhoff/Domains/Spectrum/Powers.lean) for $A^s$ is $\nu_i^{2s}$. The membership predicate checks square summability. `DirichletBasis.half_integral` identifies the half-power norm squared with the gradient integral and [`applyPower_congr`](../Kirchhoff/Domains/Spectrum/Invariant.lean) proves independence of the basis. The [energy at higher order](../Kirchhoff/Domains/Lift/Powers.lean) is the sum of the modal squared energies with weights $\nu_i^{4\sigma}$.

### Representatives and lifespan

[Regular eigenfunctions](../Kirchhoff/Domains/Embedding/Regular.lean) have polynomial bounds on every fixed derivative order. The proof obtains these bounds in local coordinates and constructs smooth representatives up to the boundary. It does not identify the higher graph domains with unrestricted Sobolev spaces. [Reconstruction](../Kirchhoff/Domains/Reconstruction/Solution.lean) differentiates the series and proves the [pointwise equation](../Kirchhoff/Statement.lean#L604) with the Euclidean gradient and negative Laplacian. [Uniqueness and maximality](../Kirchhoff/Domains/Uniqueness/Maximal.lean) start from an arbitrary smooth competitor. A longer solution would give a strong terminal state.

## Theorem 5 · `spectral_blowup`

The [abstract theorem](../Kirchhoff/Spectral.lean) takes a nonnegative self-adjoint operator on a real Hilbert space, an orthonormal family of eigenvectors with eigenvalues $\nu_i^2>0$, and a bounded absolute error in approximating every sufficiently large frequency by some $\nu_i>0$. It requires no hypothesis on the orthogonal complement.

[`RealModes.modal_blowup`](../Kirchhoff/RealModes/Blowup.lean) chooses one injective subsequence with distinct physical frequencies for all truncations. [`Grid.select`](../Kirchhoff/RealModes/Selection.lean) divides by $Q=8C+r_0$ and selects near $5/4+n/2$ with error at most $1/8$. Thus for every $r\ge1$, the index $\lfloor 2(r-1)\rfloor$ gives normalized error at most $3/8$. The matching proof uses the weaker bound $1/2$. The weight $n+1$ bounds tails by comparison. The grid frequency itself drives the modal equations. [Dilation](../Kirchhoff/RealModes/Dilation.lean) restores the original time scale with unchanged weighted displacement and velocity coordinates.

The [Hilbert profile](../Kirchhoff/Statement.lean#L377) uses the closure of the multiplier graph on positive eigenvectors for real powers of the supported vectors. On this subspace it agrees with the spectral calculus. No representation of the full continuous spectrum is needed. The graph of $A$ itself is used for every integer step and for comparisons. Competitors have smooth paths $u,u',Au,Au'$ and $(Au)'=Au'$ without a support restriction. The weak trace tests $(u,A^{1/2}u,u')$, and even $(A^{1/2}u,u')$ has no strong subsequential limit. The [operator application](../Kirchhoff/Domains/OperatorBlowup.lean) already holds without boundary smoothness. The pointwise assertion on closed cylinders is separate.

## Theorem 1 and its strengthening · the interval

The [string statement](../Kirchhoff/Statement.lean) takes real functions on $(0,\pi)$ with zero endpoint values. The index $n$ starts at zero, $m=n+1$, and $e_n(x)=\sqrt{2/\pi}\sin(mx)$. [Sine orthogonality](../Kirchhoff/PDE/Sine.lean) and [completeness](../Kirchhoff/PDE/Parseval.lean) give the real Hilbert basis. [Integration by parts](../Kirchhoff/PDE/Parts.lean) and `Dirichlet.closure_classicalGraph` identify the Dirichlet graph. [Cosine expansions](../Kirchhoff/PDE/Cosine.lean) also describe its half and first domains using primitives and absolutely continuous derivatives.

[`Dirichlet.classicalBlowup_iff_physical`](../Kirchhoff/PDE/Topology.lean) identifies the coordinate and physical formulations. The graph norm of a nonnegative power is equivalent to its image norm since $m\ge1$. The coordinate no-limit test covers every potential strong terminal pair. The [modal equivalence](../Kirchhoff/PDE/Equivalence.lean) proves rapid decay, all power memberships and reconstruction from smooth solutions. [`strengthened_blowup`](../Kirchhoff/Blowup.lean) proves the joint [quantitative statement](../Kirchhoff/Analysis/Strengthened.lean) with $\beta=1/2000$ and $E=1001/2000$. Projection gives `classical_blowup`.

## Theorems A, B and C · the interval

[`approximation_and_obstruction`](../Kirchhoff/Second/Results.lean) binds a single solution, data pair and terminal trace. The topology is that of the two square-summable sequences $(m\langle u,e_n\rangle,\langle u_t,e_n\rangle)$, with squared distance given by the sum of the two squared norms. At arbitrary nonnegative sampling times tending to $T$, exact finite-mode solutions from approximating data have a common weak limit, and the lower limit of the squared distance is at least $1/(\beta-B)\ge2000$. In particular one can sample at $T$ itself.

[`Second.weak_iff_hilbertWeak`](../Kirchhoff/Second/WeakFormHilbert.lean) relates modal and integral weak solutions with strong energy continuity. The obstruction concerns continuations remaining below or at the initial energy. [`two_mode_separation`](../Kirchhoff/Second/Results.lean) gives the estimates for $5m,18m$ on a single energy surface and their two consequences for uniform continuity and Hölder estimates. These additional interval results impose no ratio condition on the domain theorem.
