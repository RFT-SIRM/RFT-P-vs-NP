# Formal problem model

## Binary inputs

Inputs are finite binary strings. Lean represents an input as a list of Booleans and a decision language as a predicate on inputs.

## Deterministic machine model

RFTPvsNP/Machine.lean defines a deterministic one-tape Turing machine with finitely many states, a finite alphabet of at least three symbols, distinguished blank/zero/one symbols, a two-sided tape indexed by integers, a head position, a partial deterministic transition function, and left/stay/right moves. Accept and reject states are distinct and terminal.

The input is written from tape position zero; all other cells are blank. A transition writes the scanned cell and then moves the head. A nonterminal state with no transition is stuck and does not count as a successful decision.

Lean proves the local tape-update laws and that bounded execution leaves a terminal configuration unchanged. This is an explicit one-tape model. Polynomial-time equivalence with alternative machine conventions, including multi-tape machines, is not yet formalized.

## Bounded execution and P

The bounded execution function performs at most t transitions. Once a terminal state or undefined transition is reached, the configuration is frozen for the rest of the budget.

A function T is a polynomial time bound when fixed natural constants c and k exist, c > 0, such that T(n) <= c(n+1)^k for every n.

The decider contract requires every input to reach accept or reject within T(|x|), with acceptance exactly matching language membership. P is defined by existentially quantifying a finite machine and a polynomial time bound satisfying this contract.

This defines P relative to the selected one-tape model. It is not a proof that P differs from NP.

## Complement closure

The theorem P_complement_closed is kernel-checked. Given a machine deciding a language, swapHaltingStates exchanges accepting and rejecting states while preserving the initial state, alphabet, and transition function. The bounded run is unchanged. In a terminal configuration, rejection is equivalent to non-acceptance because the two terminal states are distinct.

Therefore the swapped machine decides the complement with the same time bound. This proves closure of P under language complement for the selected machine model.

## Nondeterministic polynomial time

The next formal stage will define nondeterministic transitions and finite computation paths. Acceptance is intended to be existential over paths, while the polynomial time bound applies to every path. The equivalence with polynomial-time certificate verification will be proved in both directions.

## Reductions and SAT

A polynomial-time many-one reduction from A to B is a polynomial-time computable mapping f with x in A iff f(x) is in B. Output-size and construction-time bounds are part of the statement.

SAT will use a canonical Boolean-formula encoding and explicit malformed-input rejection. Cook-Levin requires two-way correctness and polynomial resource bounds. The equivalence P = NP iff SAT is in P will be proved locally after those foundations exist.

## Circuit complexity

A Boolean circuit family is non-uniform; P/poly is distinct from uniform P. A proof that NP is not contained in P/poly would imply P != NP because P is contained in P/poly. This is stronger than P != NP, not equivalent to it. Every lower bound must state its basis, size/depth measure, uniformity, and encoding.

## Formalization order

1. Binary inputs and languages.
2. Deterministic machine configurations and transitions.
3. Bounded execution, deciders, polynomial bounds, P, and complement closure.
4. Nondeterministic acceptance and verifier characterization.
5. Polynomial-time reductions.
6. SAT encoding and Cook-Levin.
7. One proof-critical lower-bound or algorithmic route.

Items 1-3 are currently represented in Lean. Nondeterministic computation and verifier equivalence remain open.
