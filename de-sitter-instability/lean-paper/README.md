# de Sitter Instability from the Observer’s Perspective

This project collects the paper’s Lean results in a single library. Use `import DeSitter` to load the full development. More selective imports are available under `DeSitter`, for example `import DeSitter.D08.Main` for the damping index.

## Build and audit

Install Elan and run these commands from the directory containing `lean-toolchain` and `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

Elan selects Lean 4.34.0. Lake fetches Mathlib at `5ed2965256430c3649e86755f9576b54eca72435` and the dependencies pinned in `lake-manifest.json`. The first command downloads precompiled artifacts for Mathlib and its dependencies. The default build compiles the paper modules and their vendored imports.

`Axioms.lean` checks each distinct declaration audited by the original projects. Each output should contain only members of the set `propext`, `Classical.choice`, and `Quot.sound`. Some proofs use a smaller subset.

## Source provenance

The files under `Vendor/QFTStrings/ClassicalMechanics` come from Xingyang Yu’s QFTStrings library. Each header identifies the original source. The Physlib ports retain their source and copyright notices. Their Apache 2.0 license is included in [Vendor/Physlib/LICENSE](Vendor/Physlib/LICENSE).
