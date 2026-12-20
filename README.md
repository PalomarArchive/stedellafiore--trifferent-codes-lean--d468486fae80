# Trifferent codes have exponential growth strictly below 3/2

Lean 4 formalization accompanying the preprint by **Filippo Girardi,
Stefano Della Fiore, Ludovico Lami and Marco Dalai** (12 December 2026).

[arXiv:2612.20309v1](https://arxiv.org/abs/2612.20309v1) ·
[arXiv DOI](https://doi.org/10.48550/arXiv.2612.20309)

This repository is prepared for independent verification by the [Palomar
Registry](https://palomar-registry.org/). It contains the substantive Lean
proof development, not just a reference to it. The locally patched version
has passed the Lean build, axiom audit and independent Comparator verification.
Palomar also completed mechanical verification of the previous submission;
its automated review requested clarification of the licence. That clarification
is recorded below. Registration is not yet complete.

## Mathematical statements

A trifferent code is a set of ternary words in which any three pairwise
distinct words have a coordinate at which their symbols are pairwise
different. Write $T(n)$ for the maximum cardinality of such a code of length
$n$. Define the upper asymptotic rate by

$$R_3=\limsup_{n\to\infty}\frac{\log_2 T(n)}{n}.$$

**Theorem 1.** The upper exponential growth rate is strictly below $3/2$:

$$\limsup_{n\to\infty}T(n)^{1/n}<\frac32.$$

**Theorem 2.** The preprint states the bound for all sufficiently large $n$.
The formalization provides the explicit threshold: for every integer $n\ge 10^{12}$,

$$T(n)\le \left(\frac32\right)^n\exp(-10^{-10}n).$$

In particular the development proves the following rate estimate:

$$R_3\le \log_2(3/2)-\frac{10^{-10}}{\ln 2}.$$

The quantitative estimate also gives an upper exponential growth rate at most
$(3/2)\exp(-10^{-10})$ (a mathematical consequence of the finite-length
estimate, not a separately selected Lean declaration). The stronger numerical
improvement mentioned without proof in footnote 1 of the preprint is outside
the scope of this formalization.

The formal definitions `Trifferent.IsTrifferent` and `Trifferent.T` use finite
sets of words, represented as functions into `Fin 3`. The maximum is defined
by `Finset.sup` over the entire finite collection of trifferent subsets.
The original proof also establishes attainment in `Trifferent.T_spec`.

## Statements compared by Comparator

All seven statements are in the namespace `Trifferent.Palomar` and use the
original definitions and hypotheses. Their types were copied from the original
`TrifferentCodes/Main.lean`.

| Declaration | Mathematical meaning |
|---|---|
| `main` | Upper exponential growth rate strictly less than 3/2 |
| `T_le_explicit` | Explicit bound on T(n) for n ≥ 10¹² |
| `rate_le` | Upper asymptotic binary logarithmic rate with explicit gap |
| `card_lt` | For n ≥ 10¹⁶, every trifferent C satisfies the strict bound with base (3/2) exp(−10⁻¹⁶) |
| `card_lt_explicit` | For n ≥ 10¹², every trifferent C satisfies the strict version of the explicit bound |
| `T_lt` | Strict finite-length bound on T(n) for n ≥ 10¹⁶ |
| `logb_T_le` | The finite-length binary logarithmic rate estimate for n ≥ 10¹² |

## Source organization

- `Challenge.lean`: standalone mathematical statement surface, importing only
  pinned Mathlib modules. Its seven intentional `sorry` placeholders state the
  comparison task; they are not proofs.
- `TrifferentCodes/Definitions.lean`: the identical statement definitions and
  import prelude used by the proof library. Keeping the two definition preludes
  identical is intended to avoid mismatches of elaborated instances.
- `Solution.lean`: corresponding theorems proved by invoking the original
  development. It does not import `Challenge`.
- `TrifferentCodes/`: original proof modules, covering the box argument, binary
  embeddings, weighted pair and parity bounds, Fourier analysis, comparison,
  test polynomials, elementary inequalities and the final argument.
- `CheckAxioms.lean`: axiom audit of the selected statements, definitions and
  original principal/intermediate results.
- `comparator.json`, `formalization.yaml`, `.github/workflows/ci.yml`: comparison,
  provenance and automated verification.

## Reproduction

The original toolchain and dependency pins are preserved:

- Lean `leanprover/lean4:v4.37.0-rc2`.
- Mathlib commit `6b0789bdeca4439e9192d3df66ab39fc02d7494d`.
- All transitive package revisions are recorded in `lake-manifest.json`.

With Git and [elan](https://lean-lang.org/install/) installed, from the project
root run:

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Alternatively run `bash build.sh`. Do not run `lake update` or change the
pinned toolchain when reproducing this snapshot. Only the standard axioms
`propext`, `Classical.choice` and `Quot.sound` are allowed. The audit must
not contain `sorryAx` or other additional axioms.

The Linux GitHub Actions workflow runs static source checks, Lean compilation,
the axiom audit, and `lake comparator` with the bundled independent checkers.
The Linux comparator script is `bash scripts/verify-comparator.sh` (requires
bubblewrap and a compatible sandbox environment).

## Bibliographic source and credits

Filippo Girardi, Stefano Della Fiore, Ludovico Lami and Marco Dalai,
*Trifferent codes have exponential growth strictly below 3/2*,
[arXiv:2612.20309v1](https://arxiv.org/abs/2612.20309v1), 12 December 2026.
The arXiv submission includes a Lean 4 development as ancillary material.
This repository adapts that development for Palomar rather than presenting
an independently discovered proof or a thin wrapper around external code.

The four names above are the authors of the mathematical preprint.
Stefano Della Fiore is responsible for the Palomar adaptation, local
verification and repository maintenance. The original ancillary Lean archive
does not identify individual formalizers or their contribution breakdown;
those credits should be confirmed by the authors. This is not a claim of
sole authorship of the original formalization.

## AI disclosure

The preprint's AI disclosure attributes most of the mathematical proof to
GPT-6.3 Astra, while acknowledging the authors' contribution of underlying
ideas and their earlier AI-assisted work on the problem. This repository
retains that attribution; it does not credit the mathematical breakthrough
to the Palomar adaptation.

The adaptation was assisted by OpenAI ChatGPT (GPT-6.2), including migration
to Lean's module system, extraction of the statement interface, Comparator
wrappers, CI and documentation. During local compilation, the adaptation
also required an explicit Mathlib import in `TestPoly.lean` and a proof
repair in `WeightedParity.lean` for the elementary identity `chi_add` over
`ZMod 2`. The repair uses an explicit four-case proof; no mathematical
statement or permitted axiom was changed. Stefano Della Fiore applied the
patches and ran the local build and axiom audit.

The models, framework and allocation of work used for the original Lean
formalization are not specified in the supplied archive and remain to be
confirmed. The mathematical-proof model attribution above must not be read
as a verified attribution of the original Lean code to the same model.
The cost and elapsed effort of the Palomar adaptation were not tracked.

## Verification status

- Local Lean build: passed (4,933 jobs), as reported by the maintainer after
  the two compilation fixes.
- Local kernel axiom audit: passed for all 20 listed declarations, including
  the two definitions and the seven selected Comparator wrappers. Each
  depends only on `propext`, `Classical.choice` and `Quot.sound`.
- No `sorryAx` or other additional axiom appeared in the audit. The seven
  intentional placeholders in `Challenge.lean` are excluded from the proof
  audit; `Solution.lean` does not import `Challenge.lean`.
- GitHub Actions (Lean and Comparator): passed for commit
  `664fcae662a8f49807faa462b9c7949b7542d441` ([successful workflow run](https://github.com/stedellafiore/trifferent-codes-lean/actions/runs/50558563067)).
- Palomar mechanical verification: passed for the same previously submitted
  commit. Its automated review requested clarification of redistribution
  rights. The present documentation records the authors' permission; a
  corrected submission and registration are pending.
- Independent human review and a complete line-by-line alignment audit of
  the preprint: not claimed.

See `SUBMISSION.md` for reproduction and release steps. The metadata and
CI results should refer to the final immutable commit used for submission.

## License

The Lean source code in this repository is distributed under the
**Apache License, Version 2.0 (Apache-2.0)**; see [LICENSE](LICENSE).

The four authors of the preprint (Filippo Girardi, Stefano Della Fiore,
Ludovico Lami and Marco Dalai) have explicitly authorized the redistribution
of the original Lean development accompanying arXiv:2612.20309v1 and its
Palomar adaptation under Apache-2.0, as confirmed by the repository
maintainer, Stefano Della Fiore. This authorization covers the reused Lean
source code included in this repository, including its redistribution and
public archival by Palomar under that licence.

The preprint itself and external dependencies retain their respective
licences. The permission recorded here concerns the Lean development and
does not change the licence of the mathematical manuscript.
