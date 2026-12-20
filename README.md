# The rate of trifferent codes is strictly below log₂(3/2)

Lean 4 formalization accompanying the manuscript by **Filippo Girardi,
Stefano Della Fiore, Ludovico Lami and Marco Dalai**.

This repository is prepared for independent verification by the [Palomar
Registry](https://palomar-registry.org/). It contains the substantive Lean
proof development, not just a reference to it. Verification of this adapted
version is pending; no Palomar registration is claimed.

## Mathematical statements

A trifferent code is a set of ternary words in which any three pairwise
distinct words have a coordinate at which their symbols are pairwise
different. Write $T(n)$ for the maximum cardinality of such a code of length
$n$. Define the upper asymptotic rate by

$$R_3=\limsup_{n\to\infty}\frac{\log_2 T(n)}{n}.$$

**Theorem 1.** The upper exponential growth rate is strictly below $3/2$:

$$\limsup_{n\to\infty}T(n)^{1/n}<\frac32.$$

**Theorem 2.** For every integer $n\ge 10^{12}$,

$$T(n)\le \left(\frac32\right)^n\exp(-10^{-10}n).$$

In particular the development proves the following rate estimate:

$$R_3\le \log_2(3/2)-\frac{10^{-10}}{\ln 2}.$$

The quantitative estimate also gives an upper exponential growth rate at most
$(3/2)\exp(-10^{-10})$ (a mathematical consequence of the finite-length
estimate, not a separately selected Lean declaration).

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

## Source, provenance and verification

The manuscript title, authors and theorem numbering are taken from the
supplied development's original README and `Main.lean`. The manuscript was
not supplied with the archive; confirm the bibliographic reference and
publication status before public submission.

The adaptation to Palomar was carried out with ChatGPT (GPT-6.2). The original
proof bodies were preserved, apart from the module headers and relocation of
`IsTrifferent` and `T` to a separate module. The exact contribution of AI and
human authors to the original mathematical and Lean work must be supplied by
the authors. No independent human review is claimed here.

The adapted package has passed static source checks only. Successful Lean,
axiom and Comparator verification of this version must be established before
submission. See `SUBMISSION.md` for the release checklist.

The proposed repository licence is Apache-2.0; the rights holders must confirm
this before publication. This does not change the licence of dependencies or
of the accompanying manuscript.
