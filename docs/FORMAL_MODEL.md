# Formal problem model

## 1. Universe and binary input

The input universe is the set of finite binary strings:
\[
\Sigma^*=\{0,1\}^*.
\]
Lean represents an input as a list of Booleans and a decision language as a predicate on inputs.

## 2. Deterministic machine model now formalized

The module RFTPvsNP/Machine.lean defines a deterministic one-tape Turing machine with:

- finitely many states, represented by Fin q;
- a finite tape alphabet Fin g, with g >= 3;
- three distinguished tape symbols: blank, input zero, and input one;
- a two-sided infinite tape indexed by the integers;
- a head position in the integers;
- a partial deterministic transition function;
- left, stay, and right head movements;
- distinct accepting and rejecting states.

The input is written starting at tape position zero, and all other cells are blank. A transition writes the scanned cell and then moves the head. Accepting and rejecting states are terminal. A nonterminal state with no defined transition is stuck and does not count as a successful decision.

The Lean development proves the local tape-update laws: an action writes the scanned cell, preserves every other cell, and updates the head according to its movement. It also proves that bounded execution leaves a terminal configuration unchanged.

This is an explicit one-tape deterministic model. Polynomial-time equivalence with alternative machine conventions, including multi-tape machines, is not yet formalized here.

## 3. Bounded execution and P

The bounded execution function performs at most t transitions. Once a terminal state or an undefined transition is reached, the configuration is frozen for the remainder of the budget.

A function T : N -> N is a polynomial time bound when there are fixed natural constants c and k, with c > 0, such that
\[
T(n)\le c(n+1)^k
\]
for every n.

The decider contract requires that for every input, the final configuration after T(|x|) transitions is accepting or rejecting, and that it is accepting exactly when x belongs to the language. The class P is defined by existentially quantifying a finite machine and a polynomial time bound satisfying this contract.

This defines P relative to the fixed one-tape model above. It is a formal definition, not a proof that any particular language lies outside P or that P differs from NP.

## 4. Nondeterministic polynomial time

The next formal stage will define nondeterministic transitions and finite computation paths. The intended convention is existential acceptance over paths together with a polynomial bound applying to every path. The equivalence with polynomial-time certificate verification will be proved in both directions; it is not assumed.

## 5. Polynomial-time reductions and SAT

A polynomial-time many-one reduction from language A to language B is a polynomial-time computable mapping f satisfying
\[
x\in A\iff f(x)\in B.
\]
Its output-size and construction-time bounds are part of the statement.

SAT will be defined on a canonical Boolean-formula encoding with an explicit malformed-input rejection convention. Cook–Levin will require proof of correctness in both directions and polynomial resource bounds. The equivalence
\[
\mathbf P=\mathbf{NP}\iff\mathrm{SAT}\in\mathbf P
\]
will be proved locally after the reduction and class-closure foundations exist.

## 6. Circuit complexity

A Boolean circuit family is non-uniform: each input length may have its own circuit, with size bounded polynomially. P/poly is distinct from uniform P.

A proof that NP is not contained in P/poly would imply P != NP because P is contained in P/poly. This is stronger than P != NP, not an equivalent reformulation. Any circuit lower bound must specify its basis, size/depth measure, uniformity, and input encoding.

## 7. Formalization order

1. Binary inputs and languages.
2. Deterministic one-tape machine configurations and transitions.
3. Bounded execution, deciders, polynomial bounds, and P.
4. Nondeterministic acceptance and the verifier characterization.
5. Many-one reductions and their resource bounds.
6. SAT encoding and Cook–Levin.
7. One proof-critical lower-bound or algorithmic route.

Only items 1–3 are currently represented in Lean.
