# Verification scope

All 32 numbered manuscript results have end-to-end Lean 4.30.0 compilations. The final pair roots are VolumePaper.PairEnd.final_direct_comparison and VolumePaper.PairEnd.final_exact_pair_families. The targeted audit imported the compiled assembly against pinned proof objects and printed their transitive axiom sets. Each uses only propext, Classical.choice and Quot.sound.

Independent Nanoda receipts establish coverage for 30 numbered results. At release-preparation inspection the final pair run had no pass receipt and no checker output. No independent pass is documented for Theorems 5.2 and 5.4. An earlier pair export failure reported a missing declaration in the checker environment. The successful receipt for the eventual omission root is separate.

The selected six-row forest has 764,054 leaves. All 276 Lean certificate shards and ten joins compiled, followed by the physical assembly. Exact arithmetic and independent checker receipts address distinct checks. Source reproduction uses the pinned Lean and Mathlib revisions in lean-toolchain and lake-manifest.json. The complete export has no fresh clean-build receipt. The balanced Parseval-frame conjecture remains open.
