# Brownian forcing and nonfattening in crystalline mean curvature flow

**Marco Barchiesi · Theorems 1.1–1.5 · Lean 4.37.0**

[Hexagon preprint 2701.00743v1](https://hexagonmath.org/2701.00743v1) · 1 January 2027 · [PDF](https://hexagonmath.org/pdf/2701.00743v1) · [LaTeX source](https://hexagonmath.org/src/2701.00743v1)

A flat region can appear at the zero level of a deterministic curvature flow. Does the same thing happen when one Brownian path drives the entire interface? For a prescribed regular closed set satisfying the porosity condition below, almost surely the front has empty interior at **every** positive time. Its volume is zero almost surely at each **fixed** positive time. The distinction between these statements is central to the results.

All five theorems are conditional on three explicitly stated deterministic inputs. The [statement file](Challenge.lean) contains every project definition needed to read the claims. The [proof entry point](Solution.lean) imports the proofs independently.

| Result | Compared declaration | Proof module |
| --- | --- | --- |
| 1.1 · Nonfattening and convergence | `BCF.theorem11` | [Evolution](Proof/Evolution.lean) |
| 1.2 · Both phase boundaries | `BCF.theorem12Family` | [Fronts](Proof/Fronts.lean) |
| 1.3 · The entire zero set | `BCF.theorem13` | [Fronts](Proof/Fronts.lean) |
| 1.4 · Exceptional times | `BCF.theorem14` | [Times](Proof/Times.lean) |
| 1.5 · Lifetime of the negative phase | `BCF.theorem15` | [Lifetime](Proof/Lifetime.lean) |

[Repository overview](../README.md) · [Paper](../Brownian_crystalline_flow.pdf) · [Verification report](../Brownian_crystalline_flow_formal_verification.pdf)

## Setting and meaning of the flow

Take $N\ge2$ and arbitrary norms $\phi,\psi$ on $\mathbb R^N$ for surface tension and mobility. Write $\rho=\phi^\circ$, $\sigma=\psi^\circ$ for their polar norms. The signed distance $s_P$ to a nonempty proper phase is its $\sigma$-distance minus the $\sigma$-distance to its complement. Write $|F|$ for Lebesgue measure.

Fix a standard real Brownian motion $B$ on a probability space and $\beta>0$. The norms, initial data, amplitude and forcing are deterministic. The forcing $g$ is jointly Lebesgue measurable. On each finite time interval there are $G,M\ge0$ such that at almost every time, simultaneously for all $x,y$,

$$
|g(x,t)|\le G,\qquad |g(x,t)-g(y,t)|\le M\sigma(x-y).
$$

For a step $h>0$ the resolvent $J_h F=u$ solves $u-h\,\mathrm{div}\,z=F$ on the whole space. Precisely, `Resolves` requires $u$ globally Lipschitz and a measurable field $z$ with $\rho(z)\le1$ and $z\cdot\nabla u=\phi(\nabla u)$ almost everywhere, such that for every smooth compactly supported test function $\eta$,

$$
\int_{\mathbb R^N}\big((u-F)\eta+h z\cdot\nabla\eta\big)\,dx=0.
$$

For a continuous signal $w$ starting at zero and a uniformly continuous $f$, start the closed scheme at $\{f\le\ell\}$ for every level $\ell$. On step $j$ replace a proper phase $P$ by the nonpositive set of

$$
J_h\left(s_P+\int_{jh}^{(j+1)h}g(\cdot,s)\,ds\right)
+w((j+1)h)-w(jh).
$$

Empty and full phases remain unchanged. At $(x,t)$ take the infimum of levels whose discrete phase after $\lfloor t/h\rfloor$ steps contains $x$. The flow is the locally uniform limit of these functions as $h\downarrow0$. This is the pathwise interpretation used throughout. The formal stochastic differential inclusion in the paper motivates this definition. The project makes no separate claim of equivalence to another solution concept.

### The three deterministic hypotheses

The source is A. Chambolle, M. Morini, M. Novaga and M. Ponsiglione, [*Existence and uniqueness for anisotropic and crystalline mean curvature flows*](https://doi.org/10.1090/jams/919), JAMS **32** (2019), 779–824. Page references link to the authors’ version.

1. **`BCF.CMNP.existsLip`** specializes [Proposition 3.1, pp. 15–16](https://people.dm.unipi.it/novaga/papers/chambolle/cmnp16.pdf#page=15). Every positive step and globally Lipschitz datum admit a solution in the sense above.
2. **`BCF.CMNP.compare`** specializes [Proposition 3.1, p. 15](https://people.dm.unipi.it/novaga/papers/chambolle/cmnp16.pdf#page=15). For any positive step, let two measurable, locally essentially bounded data admit such solutions. Almost everywhere order of the data implies the same almost everywhere order of the solutions. Only comparison is needed on this larger data class.
3. **`BCF.CMNP.converges`** specializes [Definition 5.6 and Theorem 5.7(i), p. 36](https://people.dm.unipi.it/novaga/papers/chambolle/cmnp16.pdf#page=36). For every choice of resolvent on Lipschitz data, every uniformly continuous initial function and jointly measurable forcing with global bounds $G\ge0,M>0$ as above for almost every positive time, the closed level scheme with **zero driving signal** has a continuous locally uniform limit.

The three propositions are explicit arguments in the theorem types, grouped inside `Goal11` for Theorem 1.1. Their proofs and the mathematical identification of these specializations with CMNP, including the passage from the weak formulation to the BV pairing, are outside this formalization.

## What the five theorems establish

Write $U$ for the flow with signal $\beta B$, $E_t^-=\{U(\cdot,t)<0\}$, $E_t^+=\{U(\cdot,t)\le0\}$ and $\Gamma_t=\{U(\cdot,t)=0\}$. In Theorems 1.2–1.5 Lean constructs a strongly measurable continuous-path version $W$ with Wiener law, starting at zero on every sample and agreeing with $B$ at every time almost surely. A resolvent exists. For every admissible resolvent the proofs supply a continuous solution map $S$ on path space giving the scheme limit for every continuous signal starting at zero. Thus one may take $U=S(\beta W)$.

### Theorem 1.1 · Nonfattening

Take $f=s_{E_0}$ for a nonempty proper set $E_0=\overline{\operatorname{int} E_0}$. Assume the porosity condition (P). There are $c,d_0>0$ such that for every $x$ and every $0<d<d_0$ some $z$ satisfies

$$
\sigma(z-x)\le d,\qquad |s_{E_0}(z)|\ge c d.
$$

For every admissible resolvent, whose existence is also proved, there is a strongly measurable random continuous space-time function $U$. On one measurable event of probability one, the driving path is continuous and starts at zero, the sets of discrete levels are nonempty and bounded below at every positive step and space-time point, and the scheme converges to $U$ with initial trace $f$. On this same event the following conclusions hold.

* The interior of $\Gamma_t$ is empty for **every** $t>0$. In $\mathbb R^N\times[0,\infty)$ the closures of $\{U<0\}$ and $\{U>0\}$ are $\{U\le0\}$ and $\{U\ge0\}$ respectively.
* Along every sequence of positive steps tending to zero and every locally uniformly converging approximation to the driving signal by continuous signals starting at zero, the space-time tracks of the zero-level phase and its complement converge in the Kuratowski sense to those two closed sets, respectively. The initial phase is $\{f\le0\}$. At each subsequent step one may choose the strict update, the nonpositive update or any Lebesgue measurable phase lying between them pointwise, with the same absorbing convention.
* Both closure identities hold on spatial slices outside an at most countable random set of positive times.

In addition, for each fixed deterministic $t>0$, the same spatial identities hold almost surely.

### Theorem 1.2 · The two phase boundaries

`BCF.theorem12Family` allows any uniformly continuous initial function $f$ on $\mathbb R^N$. In each of Theorems 1.2 and 1.3 a single choice of $W$ and $S$ works for every $\beta>0$, deterministic $t>0$ and admissible pair of forcing bounds $G,M$ on $[0,t]$. The probability-one events below may depend on the parameters and time.

Let $\Phi,\varphi$ denote the standard normal distribution function and density. Write

$$
k_t=\beta\left(\int_0^t e^{-2M(t-s)}\,ds\right)^{1/2},
\qquad I(u)=\varphi(\Phi^{-1}(u))\quad(0<u<1),\qquad I(0)=I(1)=0.
$$

Almost surely both $E_t^-$ and $E_t^+$ have locally finite perimeter. For either phase $F$, its boundary is countably $(N-1)$-rectifiable and contains the reduced boundary $\partial^*F$, with $\mathcal H^{N-1}(\partial F\setminus\partial^*F)=0$.

Put $p(x)=\mathbb P(x\in F)$. On every open $O\subseteq\mathbb R^N$, the anisotropic perimeter $P_\psi(F;O)=\int_{O\cap\partial^*F}\psi(\nu_F)\,d\mathcal H^{N-1}$ is measurable up to completion and satisfies

$$
\mathbb E P_\psi(F;O)\le \frac{1}{k_t}\int_O I(p(x))\,dx
\le \frac{|O|}{\sqrt{2\pi}\,k_t}.
$$

For every $x\in\mathbb R^N$ and $r\ge0$, the event that the closed $\sigma$-ball of radius $r$ about $x$ meets $\partial F$ is measurable, with

$$
\mathbb P\bigl(\operatorname{dist}_\sigma(x,\partial F)\le r\bigr)
\le 2\Phi(r/k_t)-1.
$$

Either $p\equiv0$, $p\equiv1$, or $0<p<1$ everywhere with

$$
|\Phi^{-1}(p(x))-\Phi^{-1}(p(y))|\le \sigma(x-y)/k_t
\qquad(x,y\in\mathbb R^N).
$$

### Theorem 1.3 · The whole front

`BCF.theorem13` takes $f=s_{E_0}$ for a nonempty proper regular closed set satisfying the porosity condition (P) of Theorem 1.1. At each fixed deterministic $t>0$, almost surely

$$
\Gamma_t=\partial E_t^-=\partial E_t^+,\qquad |\Gamma_t|=0.
$$

The boundary conclusions of Theorem 1.2 hold for both phases. They agree Lebesgue almost everywhere and have equal ordinary perimeters on every open set. Their anisotropic perimeter integrals agree on every set. The occupation probabilities agree at every point. The distance estimate above holds with $\Gamma_t$ in place of $\partial F$.

Lean also gives a common random level. For each choice of parameters there are a path-valued $Z$ and a real $A$ whose joint law is a product of a path law and the standard normal law, and a jointly measurable function $q$ such that almost surely

$$
E_t^-=\{x:q(Z,x)>A\},\qquad E_t^+=\{x:q(Z,x)\ge A\},\qquad
\Gamma_t=\{x:q(Z,x)=A\}.
$$

Each $q(z,\cdot)$ is identically $+\infty$, identically $-\infty$, or finite and $1/k_t$-Lipschitz in $\sigma$. Thus $p(x)=\mathbb E[\Phi(q(Z,x))]$.

If $E_0$ is bounded, every $q(z,\cdot)$ is finite and tends to $-\infty$ at infinity. For some $R$ with $\sigma\le R$ on $E_0$, put $a(x)=(R+Gt-\sigma(x))/(\beta\sqrt t)$. Then $p$ is measurable, $0<p(x)<1$ and $p(x)\le\Phi(a(x))$ everywhere. Where $a(x)\le0$, one has $p(x)\le1/2$ and $I(p(x))\le\varphi(a(x))$. For either phase the total anisotropic perimeter is finite almost surely and

$$
\mathbb E P_\psi(F;\mathbb R^N)
\le \frac{1}{k_t}\int_{\mathbb R^N} I(p(x))\,dx<\infty .
$$

### Theorem 1.4 · Times of positive front volume

Under the hypotheses of Theorem 1.1, almost surely the set
$\{t>0\mid |\Gamma_t|>0\}$ has Hausdorff dimension at most $1/2$.
For each fixed compact $Q\subset\mathbb R^N$,
$0<a<b$ and $\eta>0$, almost surely

$$
\mathcal H^{1/2}\bigl(\{t\in[a,b]\mid |Q\cap\Gamma_t|\ge\eta\}\bigr)<\infty.
$$

This includes the bounded closed boxes in the paper. The probability-one
event in the local assertion may depend on $Q,a,b,\eta$.

### Theorem 1.5 · Lifetime of the negative phase

Take signed distance data for a bounded closed set $E_0$ with nonempty
interior. This requires neither porosity nor $E_0=\overline{\operatorname{int} E_0}$. Fix
$0<c_0\le C_0$ with $c_0\rho\le\sigma\le C_0\rho$, where
$\rho=\phi^\circ$ and $\sigma=\psi^\circ$. The lifetime

$$
T_E=\inf\{t>0\mid E_t^-=\varnothing\},\qquad \inf\varnothing=+\infty,
$$

is measurable. For the version constructed in Lean, on every sample path and
at every $t\ge0$, the negative phase is nonempty exactly when $t<T_E$.

**(i)** Almost surely $T_E>0$, and its distribution function is locally
$1/2$-Hölder on $(0,\infty)$. For every $0<s<t$, write $\Delta=t-s$.
For any nonnegative bounds $G,M$ on the magnitude and spatial
$\sigma$-Lipschitz constant of $g$ valid almost everywhere on $[0,t]$, put
$k_s=\beta(\int_0^s e^{-2M(s-u)}\,du)^{1/2}$. Then

$$
\mathbb P(s<T_E\le t)\le
\frac{C_0}{k_s\sqrt{2\pi}}
\left(8\sqrt{\Delta\left(\frac{N}{c_0}+\frac{\beta^2}{c_0^2}\right)}
+\frac{4G\Delta}{c_0}\right).
$$

**(ii)** If $g=0$, then $T_E$ is almost surely finite and for every $0<s<t$,

$$
\mathbb P(s<T_E\le t)\le
\frac{8C_0}{\sqrt{2\pi}}
\sqrt{\frac{N}{\beta^2c_0}+\frac{1}{c_0^2}}\,
\sqrt{\frac{t-s}{s}}.
$$

**(iii)** If $g=0$ and $\psi=\phi$, let $\alpha=1/2+(N-1)/\beta^2$ and let
$F_\alpha(z)=\mathbb P(\gamma_\alpha<z)$ for a gamma variable of shape
$\alpha$ and rate one. For every pair of closed $\rho$-balls satisfying
$W_{r_-}(x_-)\subseteq E_0\subseteq W_{r_+}(x_+)$ with $r_->0$, and every
$t>0$,

$$
F_\alpha\left(\frac{r_-^2}{2\beta^2t}\right)
\le\mathbb P(T_E>t)\le
F_\alpha\left(\frac{r_+^2}{2\beta^2t}\right).
$$

For every $p>0$, $\mathbb E[T_E^p]<\infty$ if and only if $p<\alpha$.

## Scope and provenance

The five declarations above correspond to Theorems 1.1–1.5 of [Hexagon 2701.00743v1](https://hexagonmath.org/2701.00743v1). The published LaTeX file matches the December 31, 2026 manuscript byte for byte. [The metadata](formalization.yaml) records the SHA-256 digests of the LaTeX file and the original Lean archive.

This repository contains the proofs themselves. It reorganizes that archive into Lean modules, supplies explicit library imports and uses public lemmas for the Brownian bridge and perimeter where the original proofs unfolded library definitions. The statements and the three deterministic premises are unchanged. The theorem on exceptional times allows arbitrary compact sets in the local bound. For Theorem 1.5(iii), the formal proof uses a direct comparison between the discrete Wulff evolution and a gamma survival profile.

The scope excludes a full verification of the paper's examples, auxiliary sections and appendices. In particular, it excludes the sharpness assertion of Proposition 4.3 and the continuous radius analysis in Lemma 7.1. No claim of priority or independent mathematical novelty is made here. Priority relative to other formalizations is unknown.

Marco Barchiesi proposed the problem, supplied the literature, directed the investigation and selected the results. As recorded in the manuscript, GPT-6.3 Astra developed the mathematical results and arguments in December 2026. Claude Fable 5.2 and Gemini 4 Carbon assisted in preparing and revising the manuscript.

For the Lean development, GPT-6.3 Astra planned the mathematics, coordinated parallel proof development, integrated the proofs and ran verification checks. Claude Fable 5.2 reconstructed the meanings of the statements from the Lean definitions and signatures in a blind review. Gemini 4 Neon performed technical Lean review and Gemini 4 Carbon performed adversarial mathematical review. The metadata records the automated methods and review scope. These reviews concern the source development. No independent human review of the entire Lean proof is claimed.

## Building and checking

Run the commands below from the `lean/` directory with elan, Git and Python 3.8 or later installed. The manifest fixes the ten dependencies, including Mathlib and Tau Ceti. Tau Ceti supplies definitions used in the statements, including Wiener measure, geometric measure theory and Kuratowski limits. Both libraries form part of the mathematical vocabulary a reader must trust or inspect.

```sh
./verify.sh
```

[The verifier](verify.sh) compares the statement definitions with the proof definitions, checks the list of declarations and scans the Lean source text for placeholders and other prohibited constructs. The scan includes comments and allows `set_option autoImplicit false`. It is a preliminary check. The script then runs `lake build Challenge Solution` and verifies the axiom lists that Lean prints for all five declarations.

For a quick check without building the proofs, run `./verify.sh --scan-only`. The [regression tests](tests/verify.sh) run in temporary copies. Run `./tests/verify.sh` to check that the verifier rejects an extra axiom, a renamed theorem, an additional placeholder, inconsistent definitions and a change to the permitted axioms.

For optional dependency caches, run `lake exe cache get` and `lake cache get --package=TauCeti` before building. The five intentional `sorry` warnings are confined to the comparison statements in `Challenge.lean`. Every definition is supplied there. The solution uses [a separate copy of the definition block](Proof/Definitions.lean) and does not import the Challenge. Its proofs contain no placeholders.

For a direct axiom check after the build, run

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms BCF.theorem11
#print axioms BCF.theorem12Family
#print axioms BCF.theorem13
#print axioms BCF.theorem14
#print axioms BCF.theorem15
LEAN
```

The [comparison configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. A local kernel replay of the project modules against their compiled imports can be run with

```sh
lake env leanchecker Proof.Definitions Proof.Evolution Proof.Fronts Proof.Times Proof.Lifetime Solution
```

For a separate comparison, use a fresh checkout on Linux with Bubblewrap installed. From its `lean/` directory, before any build has created `.lake/`, run

```sh
./scripts/verify-comparator.sh
```

[This script](scripts/verify-comparator.sh) runs `lake comparator --config comparator.json --paranoid` with the sandbox enabled. The local macOS checks and the hosted build workflow do not run this step. The mathematical identification of the statements with the paper requires separate review.

## Repository license

The Lean project is licensed under the [Apache License, Version 2.0](../LICENSE) (Apache-2.0). [Hexagon](https://hexagonmath.org/2701.00743v1) lists the preprint under CC BY 4.0. The CMNP article and library dependencies retain their own terms.
