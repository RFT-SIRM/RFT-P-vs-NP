# Formal problem model

## Universe and encoding

The input universe is the set of finite binary strings:
\[
\Sigma^*=\{0,1\}^*.
\]
A decision language is a subset of this universe. The initial Lean foundation introduces only the input and language types. It does not yet define P, NP, machine semantics, or polynomial time.

All size bounds refer to encoded bit length unless a theorem explicitly states another measure. Formula, circuit, machine, and certificate encodings must be fixed before asymptotic claims are made.

## Deterministic polynomial time

The intended P definition uses a deterministic multi-tape Turing machine that halts on every input within
\[
c(n+1)^k
\]
steps for fixed natural numbers \(c,k\), and returns the correct membership bit. If another standard machine convention is used, its polynomial equivalence must be proved or cited and pinned.

## Nondeterministic polynomial time

The intended machine definition of NP uses a nondeterministic Turing machine. An input is accepted if at least one computation path reaches an accepting halt state. Every computation path must halt within a polynomial bound. Both the existential acceptance convention and all-path time bound must appear in Lean definitions.

## Certificate / verifier characterization

The intended verifier statement is
\[
x\in L\iff \exists y,\ |y|\le p(|x|)\land V(x,y)=1,
\]
where V is a deterministic polynomial-time verifier and p bounds certificate length. Verifier runtime is polynomial in the combined encoded input length and therefore polynomial in |x| after the certificate bound is fixed.

Both directions between this verifier characterization and the selected nondeterministic-machine definition must be proved. Witness padding, malformed certificates, and encoding delimiters must be handled explicitly.

## Reductions and SAT

A polynomial-time many-one reduction from A to B is a polynomial-time computable mapping f satisfying
\[
x\in A\iff f(x)\in B.
\]
Output encoding size and construction runtime are part of the statement.

SAT is the language of well-formed Boolean-formula encodings with a satisfying assignment. Malformed encodings have an explicit rejection convention. Cook–Levin establishes NP-completeness under polynomial-time many-one reductions.

After SAT completeness and polynomial-time composition have been formalized, prove
\[
\mathbf P=\mathbf{NP}\iff\mathrm{SAT}\in\mathbf P.
\]
This equivalence is a theorem to prove locally, not an assumption.

## Circuit complexity

A Boolean circuit family is non-uniform: each input length may have its own circuit, with size bounded polynomially. P/poly is distinct from uniform P.

A proof that NP is not contained in P/poly would imply P != NP because P is contained in P/poly. This is stronger than P != NP, not equivalent to it. Any circuit lower bound must specify its basis, size/depth measure, uniformity, and encoding. A lower bound for a restricted class is not automatically a general circuit lower bound.

## Formalization order

1. Binary inputs and languages.
2. Machine configurations, transitions, bounded executions.
3. Polynomial bounds and deterministic deciders.
4. Nondeterministic acceptance.
5. Verifiers and the NP characterization.
6. Many-one reductions and resource bounds.
7. SAT encoding and Cook–Levin.
8. A candidate lower-bound or algorithmic route.

The initial Lean code implements only item 1.
