/-
Copyright 2026 Sonny Ben-Shimon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Tutte's Flow Polynomial and Group-Invariance Theorem (1950)

This file states the definitions and headline theorems of **Tutte's Theorem** on nowhere-zero
flows of finite simple graphs:

1. **Flow-space dimension (`TutteFlowTheorem.card_groupFlow_eq_pow_cycleRank`):**
   For every finite simple graph $G$ and finite abelian group $H$, the number of all $H$-flows
   on $G$ is $|H|^{\nu(G)}$, where $\nu(G) = |E(G)| + c(G) - |V(G)|$ is the cycle rank.
2. **Flow polynomial (`TutteFlowTheorem.eval_flowPolynomial_card`):**
   Evaluating the flow polynomial
   $$P_G(X) = \sum_{A \subseteq E(G)} (-1)^{|A|} \, X^{\nu(G \setminus A)} \in \mathbb{Z}[X]$$
   at $X = |H|$ counts the exact number of nowhere-zero $H$-flows on $G$.
3. **Cardinality invariance (`TutteFlowTheorem.card_nowhereZeroGroupFlow_eq`):**
   Any two finite abelian groups of the same cardinality admit the exact same number of
   nowhere-zero flows on $G$.
4. **Integer lifting (`TutteFlowTheorem.hasNowhereZeroGroupFlow_zmod_iff_hasNowhereZeroFlow`):**
   For every $k \ge 1$, $G$ admits a nowhere-zero $\mathbb{Z}/k\mathbb{Z}$-flow if and only if
   $G$ admits an integer nowhere-zero $k$-flow.
5. **Tutte's equivalence (`TutteFlowTheorem.hasNowhereZeroGroupFlow_iff_hasNowhereZeroFlow`):**
   For every finite abelian group $H$, $G$ admits a nowhere-zero $H$-flow if and only if $G$
   admits an integer nowhere-zero $|H|$-flow.

## Mathematical conventions

We represent a flow on an undirected simple graph $G = (V, E)$ in the orientation-free
skew-symmetric form: a function $f : V \to V \to H$ (or $\mathbb{Z}$) satisfying
$f(u, v) = -f(v, u)$, $f(u, v) = 0$ on non-edges, and Kirchhoff's conservation law
$\sum_{u \in V} f(v, u) = 0$ at every vertex $v$. For integer $k$-flows, orienting each edge
according to the sign of $f(u, v)$ yields an equivalent directed assignment in $\{1, \dots, k - 1\}$.
-/

namespace TutteFlowTheorem

variable {V : Type*} [Fintype V]

/-- A skew-symmetric integer function `f : V → V → ℤ` is a **nowhere-zero `k`-flow** on a finite
simple graph `G` if it vanishes on non-edges, takes nonzero values strictly bounded in absolute
value by `k` on every edge, and satisfies Kirchhoff's flow conservation law at every vertex. -/
structure IsNowhereZeroFlow (G : SimpleGraph V) (k : ℕ) (f : V → V → ℤ) : Prop where
  /-- Flow values are antisymmetric: reversing an edge negates the flow. -/
  skew : ∀ u v, f u v = -f v u
  /-- Flow is supported on the edges of `G`. -/
  support : ∀ u v, ¬ G.Adj u v → f u v = 0
  /-- Flow is nonzero on every edge of `G`. -/
  ne_zero : ∀ u v, G.Adj u v → f u v ≠ 0
  /-- On every edge of `G`, the flow magnitude is strictly less than `k`. -/
  abs_lt : ∀ u v, G.Adj u v → |f u v| < k
  /-- Kirchhoff's conservation law: net flow out of every vertex is zero. -/
  conservation : ∀ v, ∑ u : V, f v u = 0

/-- A finite simple graph `G` **has a nowhere-zero `k`-flow** if there exists a function
`f : V → V → ℤ` satisfying `IsNowhereZeroFlow G k f`. -/
def HasNowhereZeroFlow (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → V → ℤ, IsNowhereZeroFlow G k f

/-- A skew-symmetric `H`-valued function `f : V → V → H` is an **`H`-flow** on a finite simple
graph `G` (possibly taking the value `0` on some edges) if it vanishes off `G` and obeys
Kirchhoff's conservation law at every vertex. -/
structure IsGroupFlow (G : SimpleGraph V) (H : Type*) [AddCommGroup H]
    (f : V → V → H) : Prop where
  /-- Flow values are antisymmetric: reversing an edge negates the flow. -/
  skew : ∀ u v, f u v = -f v u
  /-- Flow is supported on the edges of `G`. -/
  support : ∀ u v, ¬ G.Adj u v → f u v = 0
  /-- Kirchhoff's conservation law: net flow out of every vertex is zero. -/
  conservation : ∀ v, ∑ u : V, f v u = 0

/-- A **nowhere-zero `H`-flow** on a finite simple graph `G` is an `H`-flow that is nonzero on
every edge of `G`. -/
structure IsNowhereZeroGroupFlow (G : SimpleGraph V) (H : Type*) [AddCommGroup H]
    (f : V → V → H) : Prop extends IsGroupFlow G H f where
  /-- Flow is nonzero on every edge of `G`. -/
  ne_zero : ∀ u v, G.Adj u v → f u v ≠ 0

/-- A finite simple graph `G` **has a nowhere-zero `H`-flow** if there exists a function
`f : V → V → H` satisfying `IsNowhereZeroGroupFlow G H f`. -/
def HasNowhereZeroGroupFlow (G : SimpleGraph V) (H : Type*) [AddCommGroup H] : Prop :=
  ∃ f : V → V → H, IsNowhereZeroGroupFlow G H f

/-- The type of all `H`-flows on `G`. -/
abbrev GroupFlow (G : SimpleGraph V) (H : Type*) [AddCommGroup H] : Type _ :=
  {f : V → V → H // IsGroupFlow G H f}

/-- The type of all nowhere-zero `H`-flows on `G`. -/
abbrev NowhereZeroGroupFlow (G : SimpleGraph V) (H : Type*) [AddCommGroup H] : Type _ :=
  {f : V → V → H // IsNowhereZeroGroupFlow G H f}

/-- The **cycle rank** (cyclomatic number) of a finite simple graph `G`:
$\nu(G) = |E(G)| + c(G) - |V(G)|$, where $c(G)$ is the number of connected components. -/
noncomputable def cycleRank [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card + Fintype.card G.ConnectedComponent - Fintype.card V

/-- The **flow polynomial** of a finite simple graph `G`:
$$P_G(X) = \sum_{A \subseteq E(G)} (-1)^{|A|} \, X^{\nu(G \setminus A)} \in \mathbb{Z}[X].$$ -/
noncomputable def flowPolynomial [DecidableEq V] (G : SimpleGraph V) : Polynomial ℤ :=
  open scoped Classical in
  ∑ A ∈ G.edgeFinset.powerset,
    (-1 : Polynomial ℤ) ^ A.card *
      (Polynomial.X : Polynomial ℤ) ^ cycleRank (G.deleteEdges (A : Set (Sym2 V)))

/-- **Flow-space dimension:** for every finite simple graph `G` and finite abelian group `H`,
the number of all `H`-flows on `G` equals `|H| ^ cycleRank G`. -/
theorem card_groupFlow_eq_pow_cycleRank [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Type) [AddCommGroup H] [Fintype H] :
    Nat.card (GroupFlow G H) = (Fintype.card H) ^ cycleRank G := by
  sorry

/-- **Tutte's Flow Polynomial Theorem:**
Evaluating `flowPolynomial G` at `|H|` counts the exact number of nowhere-zero `H`-flows on `G`
for every finite abelian group `H`. -/
theorem eval_flowPolynomial_card [DecidableEq V] (G : SimpleGraph V) (H : Type)
    [AddCommGroup H] [Fintype H] :
    (flowPolynomial G).eval (Fintype.card H : ℤ) =
      (Nat.card (NowhereZeroGroupFlow G H) : ℤ) := by
  sorry

/-- **Tutte's Cardinality-Invariance Theorem:**
For any two finite abelian groups `H₁` and `H₂` of the same cardinality, `G` has the exact same
number of nowhere-zero `H₁`-flows and nowhere-zero `H₂`-flows. -/
theorem card_nowhereZeroGroupFlow_eq (G : SimpleGraph V) {H₁ H₂ : Type}
    [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (hcard : Fintype.card H₁ = Fintype.card H₂) :
    Nat.card (NowhereZeroGroupFlow G H₁) = Nat.card (NowhereZeroGroupFlow G H₂) := by
  sorry

/-- **Tutte's Integer Lifting Theorem:**
For every `k ≥ 1`, a finite simple graph `G` admits a nowhere-zero `ZMod k`-flow if and only if
it admits an integer nowhere-zero `k`-flow. -/
theorem hasNowhereZeroGroupFlow_zmod_iff_hasNowhereZeroFlow (G : SimpleGraph V) (k : ℕ)
    [NeZero k] :
    HasNowhereZeroGroupFlow G (ZMod k) ↔ HasNowhereZeroFlow G k := by
  sorry

/-- **Tutte's Theorem (1950):**
For any finite simple graph `G` and any finite abelian group `H`, `G` admits a nowhere-zero
`H`-flow if and only if `G` admits an integer nowhere-zero `|H|`-flow. -/
theorem hasNowhereZeroGroupFlow_iff_hasNowhereZeroFlow (G : SimpleGraph V) (H : Type)
    [AddCommGroup H] [Fintype H] :
    HasNowhereZeroGroupFlow G H ↔ HasNowhereZeroFlow G (Fintype.card H) := by
  sorry

end TutteFlowTheorem
