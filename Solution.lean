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

public import TutteFlowTheorem

@[expose] public section

/-!
# Proved Solution for Tutte's Flow Polynomial and Group-Invariance Theorem

This module provides complete, `sorry`-free proofs for all five declarations advertised in
`Challenge.lean`.
-/

namespace TutteFlowTheorem

variable {V : Type*} [Fintype V]

theorem card_groupFlow_eq_pow_cycleRank [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Type) [AddCommGroup H] [Fintype H] :
    Nat.card (GroupFlow G H) = (Fintype.card H) ^ cycleRank G :=
  card_groupFlow_eq_pow_cycleRank_proof G H

theorem eval_flowPolynomial_card [DecidableEq V] (G : SimpleGraph V) (H : Type)
    [AddCommGroup H] [Fintype H] :
    (flowPolynomial G).eval (Fintype.card H : ℤ) =
      (Nat.card (NowhereZeroGroupFlow G H) : ℤ) :=
  eval_flowPolynomial_card_proof G H

theorem card_nowhereZeroGroupFlow_eq (G : SimpleGraph V) {H₁ H₂ : Type}
    [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (hcard : Fintype.card H₁ = Fintype.card H₂) :
    Nat.card (NowhereZeroGroupFlow G H₁) = Nat.card (NowhereZeroGroupFlow G H₂) :=
  card_nowhereZeroGroupFlow_eq_proof G hcard

theorem hasNowhereZeroGroupFlow_zmod_iff_hasNowhereZeroFlow (G : SimpleGraph V) (k : ℕ)
    [NeZero k] :
    HasNowhereZeroGroupFlow G (ZMod k) ↔ HasNowhereZeroFlow G k :=
  hasNowhereZeroGroupFlow_zmod_iff_hasNowhereZeroFlow_proof G k

theorem hasNowhereZeroGroupFlow_iff_hasNowhereZeroFlow (G : SimpleGraph V) (H : Type)
    [AddCommGroup H] [Fintype H] :
    HasNowhereZeroGroupFlow G H ↔ HasNowhereZeroFlow G (Fintype.card H) :=
  hasNowhereZeroGroupFlow_iff_hasNowhereZeroFlow_proof G H

end TutteFlowTheorem
