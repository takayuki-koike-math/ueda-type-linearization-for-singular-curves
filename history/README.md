# Earlier published supplement

The complete supplement before the shared-module reorganization is preserved at commit:

```text
93f9337745c16a3e8a3b735a3163d0e5160443fc
```

[Browse that snapshot](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/). The commit links below identify a fixed version, regardless of subsequent changes to the default branch.

| Material | Fixed source |
| --- | --- |
| README and scope of the published supplement | [README.md](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/README.md) |
| Complete original source layout | [LeanProjects/](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects) |
| Ueda development, including the 28 modules absent from the shared ANNS copy | [UedaTypeLinearization/](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects/UedaTypeLinearization/UedaTypeLinearization) |
| Standalone Siegel majorant project | [SiegelMajorant/](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects/SiegelMajorant) |
| Four final theorem types and axiom audit | [AuditANNSFinal.lean](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects/UedaTypeLinearization/AuditANNSFinal.lean) |
| Source and publication manifests | [SOURCE_MANIFEST.json](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/SOURCE_MANIFEST.json) · [PUBLICATION_MANIFEST.json](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/PUBLICATION_MANIFEST.json) |
| Recorded final verification | [verification/round85/](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/verification/round85) |
| Reproduction instructions | [REVERIFY_JA.md](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/REVERIFY_JA.md) |
| Mathematical-input inventory | [ASSUMPTIONS2_STANDARD.json](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/ASSUMPTIONS2_STANDARD.json) · [Japanese explanation](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/ASSUMPTIONS2_STANDARD_JA.md) |
| Normalization argument and source correspondence | [NORMALIZATION_ARGUMENT_JA.md](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/NORMALIZATION_ARGUMENT_JA.md) · [NORMALIZATION_PROOF_JA.md](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/NORMALIZATION_PROOF_JA.md) |

The internal label of this historical snapshot is “Round 85.” It used the sibling `SiegelMajorant` and `UedaTypeLinearization` projects and pinned ANNS at `edf3c31f61e1a49cb22970c746db82ac55ab1f6c` (v0.57.0). Its records describe that configuration, including an incremental build and an audit of 616 project modules. They do not describe a new run of the current package.

## Reproduce the old layout separately

For example, create a separate checkout rather than placing the old package beside the current dependency:

```sh
git clone https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves.git ueda-published-snapshot
cd ueda-published-snapshot
git checkout --detach 93f9337745c16a3e8a3b735a3163d0e5160443fc
```

Then follow that checkout’s `REVERIFY_JA.md`. Its old source hashes, verifier and dependency pins belong together. The old and new copies of `UedaTypeLinearization` should not both be added to the same Lake build.

The current [architecture note](../docs/ARCHITECTURE.md) records which code is shared with ANNS and what this package now builds. The paper’s manuscript checksums, funding acknowledgement, license and description of the author’s work with ChatGPT/Codex remain in the current [README](../README.md).
