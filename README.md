# Volume Sampling Under Spectral Reorientation: Sharp Constants and Asymptotic Reductions

**The Blank Beyond · Research preprint · Preliminary finding · v1.0.0**

How close can the best column subset come to the mean error of ordinary volume sampling when the positive eigenvalues are fixed and the orientation is chosen adversarially? This paper gives unrestricted guarantees for that order of choices and extends [Simons Workshop Problem 4.7](https://arxiv.org/abs/2602.05394v3) and [The Price of Choosing Two](https://doi.org/10.5281/zenodo.24876046).

- For two selected columns, the sharp dimension-independent ratio is **7/9**. For two omitted columns, the sharp large-dimensional limit is **2/3**. The paper also gives exact finite-dimensional pair families and spectral rigidity results.
- General prescribed-spectrum comparisons are complemented by effective reductions for fixed selection and omission counts and sharp spectrum-dependent asymptotic laws. The reductions specify computable optimization problems for the limiting constants.
- The paper connects the unrestricted square-root tightness law to basis selection in balanced real Parseval frames through a two-way equivalence. The balanced Parseval-frame conjecture remains open.
- A refined column subset selection bound improves the classical PCA-tail guarantee through a correction involving the next-rank tail.

**Preprint DOI:** [10.5281/zenodo.24886911](https://doi.org/10.5281/zenodo.24886911) · [Zenodo record](https://zenodo.org/records/24886911) · [GitHub v1.0.0](https://github.com/TheBlankBeyond/volume-sampling-spectral-reorientation/releases/tag/v1.0.0).

The DOI was added to the default branch after the release was tagged. The tag and release downloads preserve the originally audited bytes. The manifest and checksums on this branch cover the current tree.

## Read and reproduce

- [Manuscript](manuscript/main.pdf) and [supplementary mathematical proofs](supplement/proofs.pdf)
- [Theorem register](THEOREM_REGISTER.md) and [proof map](PROOF_MAP.md)
- [Reproduction instructions](REPRODUCING.md) and [verification scope](VERIFICATION_SCOPE.md)
- [License and attribution](RIGHTS_AND_ATTRIBUTION.md), [citation](CITATION.cff), and [BibTeX](CITATION.bib)
- [File manifest](FILE_MANIFEST.tsv) and [SHA-256 checksums](SHA256SUMS.txt)

All 32 numbered results have end-to-end Lean compilations. Available independent Nanoda pass receipts cover 30 of the 32 results. The verification scope records the two outstanding independent checks and the clean-build limitation.
