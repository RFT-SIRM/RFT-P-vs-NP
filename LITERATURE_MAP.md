# Literature map

This is the initial bibliography and source-audit queue. A theorem-level audit must add exact pages, theorem/definition, hypotheses, and local correspondence before relying on a source.

## Problem status

- **Clay Mathematics Institute**, [P vs NP](https://www.claymath.org/millennium/p-vs-np/). The official Millennium Problems page lists the problem as unsolved and links Stephen Cook’s problem description. Checked 28 December 2026.
- **Stephen A. Cook**, “The complexity of theorem-proving procedures” (1971). Foundational source for NP-completeness and the SAT baseline.
- **Leonid Levin**, independent 1971 formulation of NP-completeness; the Clay page notes the independent formulations by Cook and Levin.
- **Richard M. Karp**, “Reducibility among combinatorial problems” (1972). Foundational collection of polynomial-time reductions and NP-complete problems.

## Known barriers

### Relativization

- **Theodore Baker, John Gill, and Robert Solovay**, “Relativizations of the P =? NP Question,” SIAM Journal on Computing 4(4), 431–442 (1975). DOI: [10.1137/0204037](https://doi.org/10.1137/0204037).
- Oracle settings with different relativized P/NP relationships rule out proof methods that relativize in the relevant way; they do not rule out non-relativizing proofs.

### Natural proofs

- **Alexander A. Razborov and Steven Rudich**, “Natural Proofs,” Journal of Computer and System Sciences 55(1), 24–35 (1997). DOI: [10.1006/jcss.1997.1494](https://doi.org/10.1006/jcss.1997.1494).
- The barrier is conditional on suitable pseudorandom-function/hardness assumptions and applies to methods satisfying formal naturalness conditions.

### Algebrization

- **Scott Aaronson and Avi Wigderson**, “Algebrization: A New Barrier in Complexity Theory,” ACM Transactions on Computation Theory 1(1), Article 2 (2009). DOI: [10.1145/1490270.1490272](https://doi.org/10.1145/1490270.1490272).
- This is a methodological barrier for algebraic-oracle techniques, not an impossibility theorem for all approaches.

## Related developments

- **Lance Fortnow**, “2026 Complexity Year in Review,” 16 December 2026, [Computational Complexity](https://blog.computationalcomplexity.org/2026/). It distinguishes algebraic VP versus VNP progress from the ordinary Boolean P versus NP question. Algebraic complexity progress must not be presented as a resolution of P versus NP.

## Audit rules

For each source used in a proof add exact bibliographic record; relevant page/theorem/definition and hypotheses; precise imported local claim; whether it is comparator, proved lemma, or external assumption; and source revision/reproduction record for code.
