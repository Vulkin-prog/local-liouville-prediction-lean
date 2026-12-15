# Proof coverage and open steps

The [archived version](https://doi.org/10.5281/zenodo.25165500) remains the reference. The [concordance](concordance.md) gives page numbers, TeX files and line ranges for the fourteen numbered results. This is a partial formalization with an independent statement file, intended for a single future Palomar entry. The paper has not been revised or submitted.

## New route via the ordinary Chowla proof

[LocalAffine](../scripts/affine/LocalAffine.lean.in) establishes ordinary and harmonic frequencies from a pinned combination of two Lean developments, then applies the local theorems in the comparison. [Build instructions](../scripts/affine/README.md) and [axiom report](affine.json) describe the separate verification. These are consequences of an additional input. The arguments in the original edition did not require it.

Let the labels be arbitrary functions on the positive integers. It suffices that the fraction of harmonic mass at changes of label tends to zero. Endpoints outside the sampled window cost at most one in unnormalised mass. The condition in the paper implies this hypothesis. The labels need not be contiguous or independent of the signs. The proof uses a fixed but arbitrarily large list of separated translates. The list is chosen before the window tends to infinity.

In particular, the error at a hidden site tends to one half. Taking $N=2$ in Theorem 1.1 gives limiting bad mass zero, uniformly over the site choice and prediction tables for any one fixed list of forms. For Theorem 1.2 take $\delta=2^{-k-1}$. Every word is above this threshold outside a family of blocks of vanishing total weight. There is no uniform rate for the length of the window. The weak convergence assertion uses bounded real tests continuous at the fair probability vector.

## Coverage by result

| Source | Lean results | Scope and remaining work |
|---|---|---|
| Theorem 1.1 | `finite_past`, `periodic_tail`, `prediction_bound`, `prescribed_site` | Deterministic memory, periodic suffix, improved quadratic estimate on a probability space and final union bound proved. The input relating the limit-law test to the exact-table proportion needs the transfer and grid construction. The independent argument via `LocalAffine.prediction` proves the stronger zero exceptional mass directly. |
| Theorem 1.2 | `support_bound`, `coexist`, `prescribed_word` | Graph and quantitative threshold arguments proved, including the probability aggregation and a new initialization from Theorem 1.1. The separate proof gives convergence in mean total variation and tests all words simultaneously. Every projection of the limiting fair law is fair. The original grid method remains conditional. |
| Theorem 1.3 | `balanced_pair`, `mean_risk`, `small_error` | Mean and closed-threshold estimates proved under the call comparisons, plus the exact balanced two-bit formulas giving the fourth mass. The separate route gives point mass at the fair law. The limiting correlation is zero, so the convex comparison follows from Jensen’s inequality. This last interpretation is in prose. |
| Proposition 2.1 | `conditional_test` and `balance` use part of its conclusions | Open. Conditional union estimates and orthogonality are separate inputs. No proof of the existence of the jointly invariant array or its comparison with arithmetic block labels. |
| Corollary 2.2 | `balance` | Array conditional mean proved from equal conditional means at all times and orthogonality. Transfer to both distributions of word laws remains open. |
| Lemma 3.1 | `rectangle` | Complete in translated integer coordinates, after writing the sequences as $g_j$ as in the proof. Works for every alphabet. |
| Proposition 3.2 | `conditional_test`, `test_fires`, `test_mean`, `neighbour_bound` | Conditional union estimate and sharper probabilistic estimate proved. Need the dense rectangle input, the link from retained points to the family of progressions and the convex transfer. The majorant assumes centred signs on the tested progression. |
| Lemma 3.3 | `graph` | Complete. A finite set of sites is retained and words are padded by zeros elsewhere. Multiple lifts of the same word count once in each projection. |
| Lemma 4.1 | `exact_test` | Conditional union and minimization step proved for any countable table class. Grid-point averaging and the first comparison with the limiting laws require the array construction. |
| Lemma 4.2 | `signed_shift`, `finite_past` | Complete finite implication for a supplied corner guarantee at the chosen grid size. Threshold is in point counts. See the strict integer condition below for the rounding at the chosen density. The existence of a suitable size by the density theorem is external. |
| Corollary 5.1 | `match_errors` | Exact finite disjoint matching identity proved. Include the block number in the context. Orient each pair by its bit, then order its integer endpoints. The new proof gives a common fixed gap with exact oriented density by `common_gap`. The joint application proves the optimal unrestricted density via `optimal_gap` and finite maximality via `exact_matching`. |
| Corollary 5.2 | `support_pair` | Compactness step proved for any coordinate set and Hausdorff alphabet. Apply it to the two compact sign slices. Remaining steps identify the component laws and establish the finite-cylinder hypotheses almost surely. |
| Proposition 6.1 | `descendants`, `child_cost`, `local_quartic`, `five_sixths`, `product_loss` | Unconditional finite inequality for the actual Mathlib Liouville function. The limiting five-sixths bound uses the two-site estimate and negligible cuts. The matching identity is reduced to its scalar absolute-value formula. The separate theorem `matched` gives product bias tending to zero and strict matched mass tending to one, even with all three remaining signs fixed. Matching a smaller mass in each complementary pair of words realizes the strict fraction by splitting mass. |
| Lemma 6.2 | `call_bound` | Positive-part bound proved from the event integral comparison. Strong stationarity, the decomposition into totally ergodic components, spectral analysis, the connected-group rearrangement and the approximation of convex functions are open. |

## Rounding in the finite past argument

The colour-class lemma uses $4^m M < |S|+4^m$, which permits the exact rounded threshold $M=\lceil\alpha |Q|/4^m\rceil$ whenever $|S|\ge\alpha |Q|$. Indeed $M-1<\alpha |Q|/4^m$. If every class has at most $M-1$ elements, then $|S|+4^m\le4^m M$, a contradiction. This avoids increasing the requested density or changing the grid parameter. The Lean bound $h\le W$ also works with the paper's stronger $h<W$.

## What changed

The [improvement note](improvements.md) gives the full derivations and the scope of each improvement. The finite proofs remove the need for a forest decomposition and for a measurable tie-breaking rule. The recurrence reduces the prediction cost to the summatory totient, the run test uses the prescribed sign, and the heavy-word construction uses only $k-2$ rounds after its prediction seed. The quartic descent keeps its endpoint errors explicit. No error in a published main statement was established. No claim of priority for these modifications is made.

The countable simultaneous test uses almost-sure bounds for all fixed tables before selecting an optimizer pointwise. It never integrates a selected table. The optimum-attainment hypothesis in `exact_test` holds for a nonempty finite class. A countable class without an attained optimum needs an additional approximation argument.

## Difficult inputs and alternative routes

The original arithmetic transfer would require a substantial independent development. In particular it uses logarithmically averaged two-point cancellation for distinct affine forms, structure and disintegration of arithmetic systems, and a joint invariance argument from the original marked windows. Uniformly verifying these prerequisites with the stated quantifiers is expected to take more than several days. The present development keeps the extracted conditional tests general. An alternative next step is to isolate finite conditional comparisons for cylinder tests and pass through a countable dense class before constructing the full array.

The multidimensional density theorem is used twice for different configurations. Both applications involve an existence assertion for every positive density and dimension. A single computed grid size does not establish that assertion. The finite-past proof uses an explicit grid predicate and the rectangle proof is deterministic, so proofs or certified finite grids can be connected independently.

For the pair bounds, the practical alternative to the whole convex-order statement is to prove just the two families of calls. `small_error` uses the two strikes indicated by $1-4t$ and its reflection. This reduces the target for the applied estimates but still requires analytic input about the correlations. The finite quartic proof helps isolate the exact local two-site quantity needed from this comparison.

## Independent finite checks

[The script](../scripts/experiments.py) enumerates all supports on two, three and four sites and tests all their projections. At four sites, 18,365 supports meet the hypotheses of Lemma 3.3, of which 1,592 attain eight. For the weaker initial conditions of full pairs and all directions, 16 of 25,677 attain six. The seven-word and majority examples reproduce the prescribed errors. For the latter, the strict matched mass at the majority site is zero and product matching reaches one half. Additional tests cover short memories, ranks and extremal run moments. [Recorded results](experiments.json) are finite checks independent of the kernel proofs.
