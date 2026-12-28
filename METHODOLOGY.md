# Methodology and evidence policy

## Source-first research

Read the exact primary source and local declaration before making a theorem claim. Record author, title, venue, date, DOI/stable URL, page/theorem/definition, hypotheses, source revision, and the exact local statement. A paper title or search excerpt is not a theorem-level comparison.

## Definitions and reductions

- State input alphabet and binary encoding.
- Define configurations, transitions, halting, and acceptance.
- State whether time bounds apply to all paths or accepting paths.
- Define polynomial bounds with explicit constants and exponents.
- Include malformed encodings in decision-problem definitions.
- For reductions, prove two-way correctness and bound output length and construction time.
- State whether circuit models are uniform or non-uniform and specify basis and size measure.

## Finite computation

ARITHION may be used for exact finite arithmetic, matrices, typed data, and certificates within its published API. Each run records source and engine revision; encoding and finite range; algorithm and limits; certificate and replay command; exhaustiveness for the finite range; and the universal claim it does not establish.

A finite truth table, small-circuit search, SAT benchmark, matrix rank, or bounded enumeration is not an asymptotic theorem.

## Formal proof audit

For each important Lean theorem record exact declaration and proposition; hypotheses and typeclass assumptions; imported source and pins; theorem-axiom audit; classical-choice or quotient dependencies; and independent build command/toolchain manifest.

No admitted proof, unreviewed axiom, or undocumented assumption may support a result. The actual proposition must imply the claimed mathematical statement.

## Known-barrier audit

A lower-bound candidate is checked against relativization, naturalness conditions and their hardness assumptions, and algebrization. These are limits on classes of techniques, not proofs that P versus NP is unsolvable.

## Claim promotion

Claims move through statuses only when new evidence is committed. A conjecture becomes a classical proof only after a complete written proof; a formal claim only after Lean checks the exact proposition and its assumptions are audited. Finite results remain finite.
