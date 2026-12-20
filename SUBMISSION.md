# Palomar submission checklist

## 1. Confirm metadata and permission before publication

This is a four-author manuscript. Confirm that the manuscript and Lean source
may be made public, that you are a responsible author or maintainer (or have
approval), and that the proposed Apache-2.0 licence is authorized by the
rights holders. Correct the provisional `project.authors` field to credit the
actual human formalization authors. Preserve the four manuscript authors in
`sources[].authors`. Add the manuscript's public URL, DOI or arXiv identifier
if available and replace the provisional source note. Describe the AI tools
used for the original proof and formalization and the human contributions.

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

Create an empty public GitHub repository only after confirming permissions.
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
for this new result. State your actual authorization relationship.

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
