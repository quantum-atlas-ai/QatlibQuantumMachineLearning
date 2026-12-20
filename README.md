<div align="center">

# Qatlib · Quantum machine learning

[简体中文](README.zh.md) · [Papers](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumMachineLearning) · [Findings](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumMachineLearning&tab=errata) · [Dependencies & builds](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

</div>

> [!WARNING]
> **Rapid development · Unstable.** Changes land on `main` after local checks and claim review. Repository-wide checks may still be running. Module paths, theorem statements and coverage can change. Pin a verified commit for reproducible work.

How many measurements does a learning task require? This library studies sample complexity, Pauli prediction, quantum kernels and the trainability of parameterized circuits.

The [paper index](metadata/papers.json) links each record to its source edition, Lean declarations and proof coverage. Check the hypotheses and remaining gaps before reusing a result.

## Using this library

Install [elan](https://github.com/leanprover/elan), then clone the repository and enter its root directory.

```sh
git clone https://github.com/quantum-atlas-ai/QatlibQuantumMachineLearning.git
cd QatlibQuantumMachineLearning
```

The [toolchain](lean-toolchain) selects Lean 4.35.0. [Qatlib v2026.12.12](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.12) is the only direct [Lake dependency](lakefile.toml). You can build this library without cloning other domain repositories.

Under the specified accuracy guarantee, a conventional Pauli measurement strategy needs a minimum number of samples. The example also checks an identity for squared Pauli overlaps.

```lean
import QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound

#check QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.conventional_signed_pauli_sample_bound
```

[Theorem source](QatlibQuantumMachineLearning/Papers/InfoLearnHKP21/WorstCasePauliLowerBound.lean)

To build just this module, inspect its dependencies, fetch the required cache entries and then run Lake.

```sh
python3 -B scripts/check.py plan --target QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound
python3 -B scripts/check.py cache --target QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound
lake build +QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound
```

## Papers and findings

We select mathematical results that the authors explicitly present as their own in the fixed edition, including clear unnumbered results. Each claim and each applicable dimension must be traceable to that text. We exclude background citations, passing references to applications, numerical trends and conclusions inferred by readers. Reviews, tutorials and textbooks help us locate primary sources.

**Checking the paper itself is a core task.** We test assumptions, proof steps and boundary cases. When a claim fails, we record the source location, affected claims, counterexample or derivation and any verified correction in the paper’s `errata`. A proof gap alone does not refute a claim.

We grade each claim and the paper before integration. We aim for A (full coverage). B and C identify partial results and their limits. D marks an unproved target and cannot count as a delivered proof. We check historical D grades against the source first. We report scope corrections, new proofs, counterexamples and corrected theorems separately.

Each [paper record](metadata/papers) stores findings in `errata`. The record distinguishes confirmed defects, documented observations and cases where review found no defect. [Open an issue](https://github.com/quantum-atlas-ai/QatlibQuantumMachineLearning/issues/new) with the source edition, page or equation, and supporting evidence.

### Source editions

With Python 3.11 or later, list the default selection from the [source list](workflow/batch-sources.json) before downloading. The downloader verifies each file against its recorded SHA-256 digest.

```sh
python3 -m venv ../QatlibQuantumMachineLearning-paper-tools
. ../QatlibQuantumMachineLearning-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumMachineLearning-papers
```

## Versions and paper browser

The [paper browser](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumMachineLearning) indexes papers, theorems and findings from this repository’s latest [`vYYYY.M.N` tag](https://github.com/quantum-atlas-ai/QatlibQuantumMachineLearning/tags). Each repository increments `N` independently within a UTC month. Pin a tag or commit for reuse. The `main` branch may contain newer work.

Paper-specific theorems live under `QatlibQuantumMachineLearning/Papers/<PaperId>/`. Shared interfaces belong in `Concepts/` or `Foundations/` as needed. Each [Metadata v4 paper record](metadata/papers) links the original claims, Lean declarations and findings. See the [maintenance guide](.agents/skills/qatlib-paper-library/SKILL.md).

Transferred modules preserve existing declaration names where possible. Import the local module path and use the exact theorem name shown in the paper browser. Some declarations retain the `Qatlib.Papers.` prefix.

## Verification

The [version record](workflow/baseline.json) pairs [Qatlib v2026.12.12](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.12) with [Metadata v2026.12.12](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.12). The [Lake manifest](lake-manifest.json) fixes transitive dependencies.

Two independent workflows run on relevant changes to `main` or on manual dispatch. [Metadata validation](.github/workflows/verify.yml) checks records against the pinned schemas and verifies indexes and browser data. Metadata-only changes require no compilation. [Lean verification](.github/workflows/lean.yml) builds the theorem library once and reuses its artifacts to audit transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

With the same toolchain and dependency lock, main builds can reuse a prior successful library build. Lake checks the traces and rebuilds stale modules. Run the Lean workflow manually to rebuild this library from the pinned upstream caches.

Use Python 3.11 or later with `jsonschema>=4.18,<5` and set `METADATA_CHECKOUT` to a local checkout of the Metadata version above. Run the checks you need.

```sh
python3 -B scripts/check_metadata.py --reference "$METADATA_CHECKOUT"
```

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates)
