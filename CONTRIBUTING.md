# Reproducing and contributing

Use Lean 4.24.0 and the committed `lake-manifest.json`. From the root run `sh scripts/check.sh` or `./scripts/check.ps1`. With dependencies and the Mathlib cache already present, add `--offline` or `-Offline` to skip cache retrieval.

Proof modules go in `RationalDistance/`. Import them from the main library, directly or through another module. Keep `WithExternal.lean` separate from the default import graph. For any change to the mathematical inputs, update [the source notes](docs/ASSUMPTIONS.md), both verification scripts and the explicit allowlist in [AuditExternal.lean](AuditExternal.lean).

To publish the prepared archive, use the contents of its `RationalDistance/` directory as the repository root. Include `.github/` and the two Git configuration files. The generated `.lake/` cache and compiled objects are excluded. The zip includes `SHA256SUMS` for release verification. Regenerate it when making another release.

The original paper, source and license come from [Zhang and Yang's repository](https://github.com/yutongzhang-scu/rational-distance-sets). Cite the original work as described in [CITATION.cff](CITATION.cff). The Lean proofs, alternative arguments, scripts and documentation were prepared separately with OpenAI Codex.
