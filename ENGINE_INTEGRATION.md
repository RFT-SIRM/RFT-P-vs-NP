# ARITHION integration and version boundary

## Intended role

ARITHION is an exact-computation support layer. It may construct and replay finite exact calculations, validate typed finite data, and check supported proof artifacts. It is not a generic theorem prover, SAT solver, Turing-machine complexity library, or mechanism for inferring asymptotic results from finite searches.

Universal P/NP definitions and theorems belong in this repository’s Lean development and classical proof.

## Initial pinned release

- Project: RFT-SIRM/ARITHION
- Release: v0.2.1
- Commit: 57f6454d4caecd32f795beae703561c881d8bdf8
- Release date: 2026-12-23
- Python package: arithion-core
- Requirements pin: requirements/arithion.txt

The release documents exact arithmetic over Q and Q(i), typed finite vectors and matrices, a bounded source language, rational-equality proof objects, independent verification paths, and selected Lean formalizations. Its proof kernels check their defined rational-equality calculi; they are not general-purpose proof checkers.

## Why this pin is fixed

At repository inspection, ARITHION main was commit 2556734418c89ef4fdefa5d5bf827b33a12f48fc, 15 commits ahead of v0.2.1. Its package metadata declares version 0.3.0, and the comparison includes changes to scalar terms, checking, evaluation, and serialization. This branch is not silently substituted for the published release.

An upgrade requires an API, serialization, proof-kernel, test, and release-metadata comparison, followed by a coordinated pin update.

## Lean toolchain separation

ARITHION v0.2.1 uses Lean 4.33.1. This repository uses Lean 4.37.1, matching the inspected Riemann and Fermat formalization environments. Keep the Lean package trees separate; ARITHION Lean sources are not imported directly.

Install the optional Python package with:

    python -m pip install -r requirements/arithion.txt

## Integration acceptance criteria

Add a direct adapter only when there is a concrete P/NP research object to compute. Specify its mathematical object and canonical encoding; map inputs to documented ARITHION operations; reject unsupported inputs; return exact results and replayable certificates where supported; add independent tests; and state that finite verification does not prove an asymptotic theorem.

If Boolean-circuit or SAT-specific operations are absent from the pinned API, specify the smallest extension or use a separate verified component. Do not claim an unimplemented feature exists.
