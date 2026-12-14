# Local prediction and coexistence of Liouville sign patterns

This is a **partial Lean 4.37.0-rc2 formalization** of [Brice Pouly’s article](https://doi.org/10.5281/zenodo.25165500) for a single prospective Palomar record. No submission has been made. [Coverage and open steps](docs/findings.md) discusses every numbered result with reference to the [source concordance](docs/concordance.md).

* [The rectangle](LocalPrediction/Rectangle.lean) and [the graph lemma](LocalPrediction/Cube.lean) are proved. The latter uses a local charge count.
* [The heavy-word estimate](LocalPrediction/Thresholds.lean) uses $k-2$ rounds after a prescribed-site estimate. [The period bound](LocalPrediction/Spectrum.lean) uses the summatory totient. [The run test](LocalPrediction/Runs.lean) exploits a prescribed sign and parity.
* [The conditional tests](LocalPrediction/Conditional.lean) and [two-site estimates](LocalPrediction/Pair.lean) identify the probabilistic inputs. [The finite product estimate](LocalPrediction/LocalProduct.lean) uses the actual Liouville function with explicit endpoint and cut costs.

The [improvement note](docs/improvements.md) gives proofs and constants. The main open steps include the arithmetic transfer, the density theorem inputs, the analytic two-site comparison and the application to weak limits. The manuscript is unchanged.

## Reproduction

Run these commands from the repository root with the pinned compiler and Mathlib cache.

```sh
lake build
python3 scripts/axioms.py
lake comparator --paranoid --json
python3 scripts/check_sources.py
python3 scripts/experiments.py
```

The comparator requires Bubblewrap and external verification programs. The source verifier also accepts a directory containing the [archived files](docs/source.json). The independent [experiments](docs/experiments.json) use Python's standard library.

The [independent challenge](Challenge.lean) has 46 intentional statement holes named in [comparator.json](comparator.json). The [solutions](Solution.lean) import the [proof library](LocalPrediction). The [axiom inventory](docs/axioms.json) checks 212 named declarations. See the [local validation](docs/validation.json), [comparator report](docs/comparator-report.json) and [Verso rendering check](docs/rendering.json). Palomar runs its own checks.

The original article retains [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and [formalization metadata](formalization.yaml) for attribution and AI assistance.
