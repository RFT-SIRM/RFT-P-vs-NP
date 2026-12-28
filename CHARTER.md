# Research charter

## Purpose

Build a rigorous, reproducible research programme around P versus NP. This repository investigates the standard question whether every decision problem with polynomially checkable positive certificates has a deterministic polynomial-time decision algorithm.

This is a research programme, not a claim of a solution. It must distinguish formal definitions, finite experiments, classical proofs, kernel-checked Lean theorems, and independently reviewed resolutions.

## Scope

- Precise machine-based definitions of P and NP over finite binary strings.
- The certificate/verifier characterization of NP.
- Polynomial-time many-one reductions and the SAT / Cook–Levin baseline.
- Circuit complexity, proof complexity, communication complexity, and lower-bound methods.
- Source-pinned analysis of known barriers.
- Exact bounded computation and replayable finite certificates where relevant.
- Lean formalization of definitions, lemmas, reductions, and any eventual main theorem.
- Independent reproduction and proof-dependency auditing.

## Out of scope without a proved bridge

- Treating ARITHION as an automatic P-versus-NP solver.
- Inferring a complexity theorem from finite graphs, SU(2) operators, spectral identities, or unrelated mathematics.
- Presenting finite exhaustive tests as an asymptotic lower bound.
- Claiming that a faster practical SAT implementation proves SAT is in P.
- Repackaging an external proof as an original result.
- Using a restricted circuit lower bound as if it covered unrestricted Boolean circuits.

## Research rules

1. **Definitions first.** Fix input encodings, machine models, acceptance conventions, and polynomial resource bounds before proving class relationships.
2. **Equivalence must be proved.** Nondeterministic-machine and verifier definitions of NP are separate obligations until their equivalence is established.
3. **Reductions carry costs.** Record the mapping, two-way correctness, output-size bound, and runtime bound.
4. **Barriers are checked explicitly.** A proposed lower-bound argument must state whether it relativizes, is natural, or algebrizes.
5. **Finite evidence stays finite.** Exact computation can refute a conjecture or verify a bounded certificate; it cannot establish a universal result by extrapolation.
6. **Imports are pinned.** Record repository, full commit, declaration, theorem statement, assumptions, and local use for every imported result.
7. **No hidden proof gaps.** No admitted theorem, unreviewed axiom, unproved equivalence, or omitted quantifier may support a conclusion.
8. **Negative results remain visible.** Failed approaches and counterexamples are documented.
9. **Independent reproduction is required.** Record exact commands, toolchains, manifests, and outputs.

## What counts as a result

A result needs a precise statement, complete assumptions and quantifiers, a human-readable proof or reproducible finite certificate appropriate to the claim, explicit source pins, an independent check, and an evidence status that does not overstate what has been shown.

A P-versus-NP resolution requires a complete proof of one side under the definitions in the formal model. Supporting lemmas, experiments, and restricted lower bounds are not a resolution.
