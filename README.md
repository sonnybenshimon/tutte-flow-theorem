# Tutte's Flow Polynomial and Group-Invariance Theorem in Lean 4

A standalone Lean 4 formalization of **W. T. Tutte's (1950, 1954) theorems on nowhere-zero flows** of finite simple graphs, packaged for the [Palomar Registry](https://palomar-registry.org/).

## Main Results (in `Challenge.lean` / `Solution.lean`)

For any finite simple graph $G = (V, E)$ and finite abelian group $H$:

1. **Flow-space dimension (`TutteFlowTheorem.card_groupFlow_eq_pow_cycleRank`):**
   The space of all $H$-flows on $G$ has cardinality $|H|^{\nu(G)}$, where $\nu(G) = |E(G)| + c(G) - |V(G)|$ is the cycle rank.
2. **Flow polynomial (`TutteFlowTheorem.eval_flowPolynomial_card`):**
   Evaluating the flow polynomial
   $$P_G(X) = \sum_{A \subseteq E(G)} (-1)^{|A|} \, X^{\nu(G \setminus A)} \in \mathbb{Z}[X]$$
   at $X = |H|$ equals the exact number of nowhere-zero $H$-flows on $G$.
3. **Cardinality invariance (`TutteFlowTheorem.card_nowhereZeroGroupFlow_eq`):**
   If $|H_1| = |H_2|$, then $G$ has the exact same number of nowhere-zero $H_1$-flows and nowhere-zero $H_2$-flows.
4. **Integer lifting (`TutteFlowTheorem.hasNowhereZeroGroupFlow_zmod_iff_hasNowhereZeroFlow`):**
   For every $k \ge 1$, $G$ admits a nowhere-zero $\mathbb{Z}/k\mathbb{Z}$-flow iff $G$ admits an integer nowhere-zero $k$-flow.
5. **Tutte's equivalence (`TutteFlowTheorem.hasNowhereZeroGroupFlow_iff_hasNowhereZeroFlow`):**
   For every finite abelian group $H$, $G$ admits a nowhere-zero $H$-flow iff $G$ admits an integer nowhere-zero $|H|$-flow.

## Proof Overview

- **Part 1 (`TutteFlowTheorem/Proofs.lean`, `FlowPolynomial` section):**
  Strong induction on $|E(G)|$: deleting a bridge increases the number of connected components by $1$ (leaving $\nu(G)$ unchanged) and forces every flow to vanish on the bridge, whereas deleting a non-bridge preserves connected components (decreasing $\nu(G)$ by $1$) and splits off an independent fundamental cycle flow yielding a bijection $\mathrm{Flow}(G, H) \simeq \mathrm{Flow}(G \setminus \{e\}, H) \times H$. Inclusion–exclusion over edge subsets $A \subseteq E(G)$ then identifies $|\mathrm{NZFlow}(G, H)|$ with $P_G(|H|)$.
- **Part 2 (`TutteFlowTheorem/Proofs.lean`, `LiftingTheorem` section):**
  Forward direction reduces an integer $k$-flow modulo $k$. For the lifting direction, take a bounded skew-symmetric integer lift $f$ of a $\mathbb{Z}/k\mathbb{Z}$-flow $g$ minimizing total vertex imbalance $\sum_v |\sum_u f(v, u)|$. If the imbalance is nonzero, reachability along positive-flow edges from a positive-divergence vertex $s$ must reach a negative-divergence vertex $t$; subtracting $k$ along a simple directed path from $s$ to $t$ preserves boundedness and congruence mod $k$ while strictly decreasing the imbalance.

## Building and Checking

```bash
lake exe cache get
lake build
```

## License

Apache-2.0 (see `LICENSE`).
