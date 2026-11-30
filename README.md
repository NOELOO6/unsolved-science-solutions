# Unsolved Science solutions

Proofs for numbered questions from [Unsolved Science](https://unsolvedscience.org/), prepared with Codex for [NOELOO6](https://github.com/NOELOO6). Each row links the argument, Lean source, and official submission. For this first set, catalog entry ARXM-30156 indexes Florentin Smarandache's *Nine Solved and Nine Open Problems in Elementary Geometry*. [Source paper](https://arxiv.org/abs/1003.2153v4) · [Catalog entry](https://unsolvedscience.org/problems/#ARXM-30156)

| Source problem | Result | Official submission |
| --- | --- | --- |
| [1.1 and 1.2 · Edge and face projections](solutions/ARXM-30156/projections/) | The squared-distance differences telescope along every polyhedron walk. The write-up also characterizes all weighted sums that vanish for every source point. | [PR #624](https://github.com/Okidoki9903/unsolved-science/pull/624) |
| [9.1 · Two intersecting ellipses](solutions/ARXM-30156/ellipses/) | A quartic with explicit exclusions decides membership away from the common base point. A cubic test handles the base point itself. | [PR #623](https://github.com/Okidoki9903/unsolved-science/pull/623) |

Both PRs use the catalog's **reduction** category. They solve the named questions by reducing them to explicit algebraic tests. The catalog gives the anthology a single solution slot, previously used for [Problem 9.2 on spheres](https://github.com/Okidoki9903/unsolved-science/pull/391). The PR pages record maintainer decisions and site checks.

## Verification

For a quick check of a tetrahedron and a circle–ellipse pair, run the following from this repository with Python 3.10 or later. It uses exact rational arithmetic and the standard library.

```sh
python3 check_examples.py
```

The general proofs run in GitHub Actions with Lean and Mathlib v4.36.0. The workflow fetches the catalog checker at a fixed revision, compiles both Lean files, and audits the axioms of each declaration. Each write-up identifies the claims established in Lean and the additional arguments given on paper. [Passing proof run](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46353172127) · [Reproduction workflow](.github/workflows/proofs.yml)
