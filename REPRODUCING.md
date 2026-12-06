# Reproduction

Extract the complete source archive or clone the v1.0.0 tag. In the package root, run `sha256sum -c SHA256SUMS.txt`. The checksum list covers every release source file except itself and Git metadata. The file manifest lists payload files and their lengths.

The toolchain is pinned in `lean/lean-toolchain`. With Elan and Git installed, run from `lean/`:

```sh
lake exe cache get
lake build VolumePaper
lake env lean VolumePaper/PairEndFinalAudit.lean
```

The cache command is optional. It downloads matching Mathlib build artifacts. Lake obtains source dependencies from their recorded Git revisions in `lake-manifest.json`. The tree contains the generated Lean witnesses and the supporting exact data under `checks/`. Part I of the supplement specifies the expected certificate predicates, domain covering and assembly. See the theorem register for root names. The full clean build can require substantial time and memory. See the verification scope for the build and separate checker status.

To reproduce the PDFs, use Tectonic 0.17 with a cached standard bundle. Run `tectonic --untrusted --only-cached main.tex` from `manuscript/` and `tectonic --untrusted --only-cached proofs.tex` from `supplement/`. The distributed PDFs are the finalized, sanitized versions.
