# Source concordance

Brice Pouly, [Local prediction and coexistence of Liouville sign patterns](https://doi.org/10.5281/zenodo.25165500). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 14 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Local_prediction_and_coexistence_of_Liouville_sign_patterns.pdf`


### `article/introduction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 86–95 | `A prescribed site` |
| Theorem 1.2 | 2 | 105–116 | `A prescribed word` |
| Theorem 1.3 | 3 | 123–132 | `Two sites` |

### `article/transfer.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 2.1 | 5 | 21–34 | `Convex comparison` |
| Corollary 2.2 | 7 | 239–242 | `balance` |

### `article/neighbours.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 3.1 | 8 | 26–34 | `rect` |
| Proposition 3.2 | 8 | 71–80 | `Neighbour mass` |
| Lemma 3.3 | 9 | 117–121 | `graph` |

### `article/prediction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 4.1 | 11 | 46–51 | `exact` |
| Lemma 4.2 | 11 | 69–72 | `finitepast` |

### `article/consequences.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Corollary 5.1 | 12 | 6–12 | `prefix` |
| Corollary 5.2 | 13 | 35–38 | `support` |

### `article/product.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 6.1 | 14 | 8–15 | `sixth` |
| Lemma 6.2 | 14 | 26–33 | `pairlemma` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
