# Palomar submission checklist

## 1. Metadata and redistribution permission

The four preprint authors have authorized redistribution of the original Lean
development and its Palomar adaptation under Apache-2.0, as confirmed by the
responsible maintainer. See `README.md`, `LICENSE` and `formalization.yaml`
for the record. The preprint reference is arXiv:2612.20309v1. Preserve all
four manuscript authors in `sources[].authors` and the distinction between
the original formalization and the Palomar adaptation. Keep the existing
AI disclosure and update original-formalization credits if further details
become available.

## 2. Compile and audit locally

From this project's root directory:

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Seven warnings about `sorry` in Challenge are intentional. The actual proofs
must use no `sorryAx`, `Lean.ofReduceBool` or nonstandard axioms. The audit
checks 20 declarations (two definitions, 11 original selected results and
seven Comparator wrappers). Do not weaken the mathematical statements or
expand the permitted axioms to resolve failures.

## 3. Publish and run CI

Suggested repository name: `trifferent-codes-lean`.
Suggested description: `Lean 4 formalization of improved exponential bounds
for trifferent codes, with an explicit gap below log2(3/2).`

For a new repository, create an empty public GitHub repository after confirming permissions. The existing repository is already public; for a documentation-only correction, skip initialization and commit only the changed documentation.
Do not initialize it with another README, licence or gitignore. In the local
project root, run:

```sh
git init
git check-ignore -v .lake/
git add --dry-run .
git add .
git status
git commit -m "Prepare trifferent codes formalization for Palomar"
git branch -M main
git remote add origin https://github.com/stedellafiore/trifferent-codes-lean.git
git push -u origin main
```

Check that `.lake/` and compiled objects are not staged. Do not copy Mathlib
into the public repository. If using a different GitHub account or repository,
adjust the remote URL. The workflow `Lean and Comparator` should pass.

Then update `formalization.yaml` and the README with the real verification
outcomes and actual authorship/provenance, without claiming independent human
review if none has occurred. Commit and push those changes too. Use the exact
final commit that passes CI:

```sh
git rev-parse HEAD
```

## 4. Submit

Open <https://submit.palomar-registry.org/> and enter the public repository,
full 40-character commit SHA, `comparator.json`, the root project directory
(default), and `formalization.yaml` (default). Leave Existing Palomar ID blank
for this new result, including the corrected submission requested by the
automated review (the previous submission is not a public registration). State your actual authorization relationship.

Suggested notes:

> This submission formalizes the two main results of the manuscript by
> Filippo Girardi, Stefano Della Fiore, Ludovico Lami and Marco Dalai on
> trifferent codes. It proves that the upper exponential growth rate is
> strictly below 3/2, gives the explicit estimate T(n) <= (3/2)^n exp(-10^(-10)n)
> for n >= 10^12, and proves the corresponding upper bound on the asymptotic
> binary logarithmic rate. Seven statements are selected for Comparator.
> The original proof development is included in the repository.

Add the stable manuscript reference and verified CI status to the notes if
available. Save the private status link. Mechanical success is not yet a
registration: automated review and the final register action follow.
