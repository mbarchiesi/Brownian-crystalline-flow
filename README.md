# Brownian forcing and nonfattening in crystalline mean curvature flow

Lean 4 formalization of Theorems 1.1–1.5 of the paper by **Marco Barchiesi**, [Hexagon 2701.00743v1](https://hexagonmath.org/2701.00743v1), 1 January 2027. The proofs use Mathlib and Tau Ceti.

| Paper | Formal verification report | Lean package | Statements to read |
| --- | --- | --- | --- |
| [PDF](Brownian_crystalline_flow.pdf) · [TeX](Brownian_crystalline_flow.tex) | [PDF](Brownian_crystalline_flow_formal_verification.pdf) · [TeX](Brownian_crystalline_flow_formal_verification.tex) | [Sources](lean/) · [Mathematical guide](lean/README.md) | [Challenge.lean](lean/Challenge.lean) |

## What is formalized

A single Brownian path drives the whole interface. For a prescribed regular closed set satisfying the porosity condition in the paper, the front almost surely has empty interior **at every positive time**. At **each fixed positive time**, the front almost surely has zero volume. The difference in quantifiers leaves room for exceptional random times. Theorem 1.4 bounds their Hausdorff dimension.

Each theorem takes the three deterministic CMNP results below as explicit hypotheses. Follow the links in the table to compare the statement with its proof.

| Paper | Conclusion | Lean statement | Proof |
| --- | --- | --- | --- |
| 1.1 | Nonfattening, closure identities and convergence for every admissible approximation | [`BCF.theorem11`](lean/Challenge.lean#L433) | [Evolution](lean/Proof/Evolution.lean#L5213) |
| 1.2 | Phase boundaries, expected perimeter, intersection probabilities and occupation profiles for general uniformly continuous initial data | [`BCF.theorem12Family`](lean/Challenge.lean#L439) | [Fronts](lean/Proof/Fronts.lean#L3474) |
| 1.3 | Geometry of the entire zero set at fixed time and finite expected total perimeter for bounded initial sets | [`BCF.theorem13`](lean/Challenge.lean#L463) | [Fronts](lean/Proof/Fronts.lean#L4196) |
| 1.4 | Dimension at most one half for times of positive front volume and a local Hausdorff measure bound | [`BCF.theorem14`](lean/Challenge.lean#L489) | [Times](lean/Proof/Times.lean#L816) |
| 1.5 | Lifetime estimates and, for natural mobility without deterministic forcing, the exact threshold for finite positive moments | [`BCF.theorem15`](lean/Challenge.lean#L507) | [Lifetime](lean/Proof/Lifetime.lean#L2710) |

The [mathematical guide](lean/README.md) gives the assumptions, constants and quantifiers for each comparison. The flow is defined by the pathwise limit of a level set scheme. The scope is the five main theorems. Proposition 4.3 on sharpness and the continuous radius analysis in Lemma 7.1 lie outside it. The Lean proof of Theorem 1.5(iii) compares the discrete Wulff evolution directly with a gamma survival profile.

### Deterministic inputs

The three inputs specialize results of Chambolle, Morini, Novaga and Ponsiglione, [*Existence and uniqueness for anisotropic and crystalline mean curvature flows*](https://doi.org/10.1090/jams/919), JAMS **32** (2019), 779–824.

| Premise | Content | CMNP |
| --- | --- | --- |
| [`BCF.CMNP.existsLip`](lean/Challenge.lean#L126) | Resolvent existence for globally Lipschitz data | Proposition 3.1 |
| [`BCF.CMNP.compare`](lean/Challenge.lean#L130) | Almost everywhere comparison of solutions for locally essentially bounded data | Proposition 3.1 |
| [`BCF.CMNP.converges`](lean/Challenge.lean#L163) | Locally uniform convergence with zero driving signal and globally controlled deterministic forcing | Theorem 5.7(i) |

The proofs of these inputs and the mathematical identification of their [precise formulations](lean/README.md#the-three-deterministic-hypotheses) with CMNP remain external to Lean. They appear in `BCF.Goal11` for Theorem 1.1 and directly in the other four signatures.

## Checking the formalization

Install [elan](https://github.com/leanprover/elan), Git and Python 3. From the repository root, run

```sh
cd lean
lake exe cache get
lake cache get --package=TauCeti
./verify.sh
```

The two cache commands are optional. [The verifier](lean/verify.sh) checks the source files, builds the statement and proof modules and inspects the axioms of each theorem. Each list must contain exactly `propext`, `Classical.choice` and `Quot.sound`. The [GitHub Actions workflow](.github/workflows/ci.yml) runs these checks on changes to the Lean package. The [build instructions](lean/README.md#building-and-checking) include commands for kernel replay and a separate [sandboxed comparison on Linux](lean/scripts/verify-comparator.sh).

The [toolchain](lean/lean-toolchain) is Lean 4.37.0. The [manifest](lean/lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8), together with their dependencies.

### Palomar

[`Challenge.lean`](lean/Challenge.lean) gives all 65 definitions and five theorem statements, with one intentional `sorry` per theorem. [`Solution.lean`](lean/Solution.lean) imports the proofs without importing the Challenge. Its [definition block](lean/Proof/Definitions.lean) matches the Challenge verbatim. The solution contains no proof placeholders.

The five comparison targets are in [`lean/comparator.json`](lean/comparator.json). The [formalization metadata](lean/formalization.yaml) records the source version, assumptions, scope and review history.

## Authorship and AI contributions

Marco Barchiesi proposed the problem, supplied the literature and directed the investigation. The paper describes how GPT-6.3 Astra developed the mathematical results and arguments. Claude Fable 5.2 and Gemini 4 Carbon assisted in preparing and revising the manuscript.

For the Lean formalization, GPT-6.3 Astra planned the mathematics, coordinated parallel proof development, integrated the proofs and ran the checks. Claude Fable 5.2 performed independent blind semantic review, Gemini 4 Neon reviewed the Lean proofs and Gemini 4 Carbon conducted adversarial mathematical review.

## License and citation

The Lean project uses [Apache-2.0](LICENSE). The paper is reproduced unchanged from Hexagon under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE) for attribution and [CITATION.cff](CITATION.cff) for the preferred citation.

```bibtex
@misc{Barchiesi2027BrownianCrystallineFlow,
  author = {Barchiesi, Marco},
  title  = {Brownian forcing and nonfattening in crystalline mean curvature flow},
  year   = {2027},
  note   = {Hexagon preprint 2701.00743v1},
  url    = {https://hexagonmath.org/2701.00743v1}
}
```
