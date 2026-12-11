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

public import TutteFlowTheorem.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Proofs of Tutte's Flow Polynomial and Group-Invariance Theorem

This file proves all five headline results advertised in `Challenge.lean`:
1. `card_groupFlow_eq_pow_cycleRank_proof`: `|Flow(G, H)| = |H| ^ cycleRank G`.
2. `eval_flowPolynomial_card_proof`: `(flowPolynomial G).eval |H| = |NZFlow(G, H)|`.
3. `card_nowhereZeroGroupFlow_eq_proof`: cardinality invariance of `|NZFlow(G, H)|`.
4. `hasNowhereZeroGroupFlow_zmod_iff_hasNowhereZeroFlow_proof`: `ZMod k`-NZF ↔ integer `k`-NZF.
5. `hasNowhereZeroGroupFlow_iff_hasNowhereZeroFlow_proof`: `H`-NZF ↔ integer `|H|`-NZF.
-/

open SimpleGraph

namespace TutteFlowTheorem

variable {V : Type*} [Fintype V]

/-! ### Basic skew-symmetric and edge-unit helpers -/

section Helpers

/-- Any skew-symmetric function vanishing on the diagonal has zero double sum over any `Finset`
(valid in every abelian group, including characteristic `2`). -/
lemma sum_skew_eq_zero {α H : Type*} [DecidableEq α] [AddCommGroup H] (S : Finset α)
    (f : α → α → H) (hskew : ∀ u v, f u v = -f v u) (hdiag : ∀ v, f v v = 0) :
    ∑ v ∈ S, ∑ u ∈ S, f v u = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [hdiag a, zero_add, Finset.sum_add_distrib, ih, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hskew x a, add_neg_cancel]

/-- An `H`-flow vanishes on the diagonal. -/
lemma IsGroupFlow.diag {G : SimpleGraph V} {H : Type*} [AddCommGroup H] {f : V → V → H}
    (hf : IsGroupFlow G H f) (v : V) : f v v = 0 :=
  hf.support v v (G.loopless.irrefl v)

/-- The zero function is an `H`-flow on any graph. -/
lemma isGroupFlow_zero (G : SimpleGraph V) (H : Type*) [AddCommGroup H] :
    IsGroupFlow G H (fun _ _ => 0) where
  skew _ _ := by simp
  support _ _ _ := rfl
  conservation _ := by simp

/-- The sum of two `H`-flows is an `H`-flow. -/
lemma IsGroupFlow.add {G : SimpleGraph V} {H : Type*} [AddCommGroup H] {f₁ f₂ : V → V → H}
    (h₁ : IsGroupFlow G H f₁) (h₂ : IsGroupFlow G H f₂) :
    IsGroupFlow G H (fun u v => f₁ u v + f₂ u v) where
  skew u v := by rw [h₁.skew u v, h₂.skew u v, neg_add]
  support u v huv := by rw [h₁.support u v huv, h₂.support u v huv, add_zero]
  conservation v := by rw [Finset.sum_add_distrib, h₁.conservation v, h₂.conservation v, add_zero]

/-- The difference of two `H`-flows is an `H`-flow. -/
lemma IsGroupFlow.sub {G : SimpleGraph V} {H : Type*} [AddCommGroup H] {f₁ f₂ : V → V → H}
    (h₁ : IsGroupFlow G H f₁) (h₂ : IsGroupFlow G H f₂) :
    IsGroupFlow G H (fun u v => f₁ u v - f₂ u v) where
  skew u v := by rw [h₁.skew u v, h₂.skew u v]; abel
  support u v huv := by rw [h₁.support u v huv, h₂.support u v huv, sub_zero]
  conservation v := by rw [Finset.sum_sub_distrib, h₁.conservation v, h₂.conservation v, sub_zero]

/-- An `H`-flow on a subgraph `G₁ ≤ G₂` is also an `H`-flow on `G₂`. -/
lemma IsGroupFlow.mono_graph {G₁ G₂ : SimpleGraph V} {H : Type*} [AddCommGroup H]
    {f : V → V → H} (hle : G₁ ≤ G₂) (hf : IsGroupFlow G₁ H f) : IsGroupFlow G₂ H f where
  skew := hf.skew
  support u v huv := hf.support u v fun h => huv (hle h)
  conservation := hf.conservation

/-- Unit flow sending `h` from `a` to `b` (and `-h` from `b` to `a`), assuming `a ≠ b`. -/
private def edgeUnit [DecidableEq V] {H : Type*} [AddCommGroup H]
    (a b : V) (h : H) (u v : V) : H :=
  if u = a ∧ v = b then h else if u = b ∧ v = a then -h else 0

omit [Fintype V] in
private lemma edgeUnit_skew [DecidableEq V] {H : Type*} [AddCommGroup H]
    {a b : V} (hab : a ≠ b) (h : H) (u v : V) :
    edgeUnit a b h u v = -edgeUnit a b h v u := by
  unfold edgeUnit
  by_cases h1 : u = a ∧ v = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp [hab, hab.symm]
  · by_cases h2 : u = b ∧ v = a
    · rcases h2 with ⟨rfl, rfl⟩
      simp [hab, hab.symm]
    · have h3 : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
      have h4 : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
      simp [h1, h2, h3, h4]

omit [Fintype V] in
private lemma edgeUnit_self [DecidableEq V] {H : Type*} [AddCommGroup H]
    (a b : V) (h : H) : edgeUnit a b h a b = h := by
  simp [edgeUnit]

omit [Fintype V] in
private lemma edgeUnit_eq_zero_of_sym2_ne [DecidableEq V] {H : Type*} [AddCommGroup H]
    {a b u v : V} (h : H) (hne : s(u, v) ≠ s(a, b)) :
    edgeUnit a b h u v = 0 := by
  unfold edgeUnit
  split_ifs with h1 h2
  · exfalso; exact hne (by rw [h1.1, h1.2])
  · exfalso; exact hne (by rw [h2.1, h2.2, Sym2.eq_swap])
  · rfl

private lemma sum_edgeUnit [DecidableEq V] {H : Type*} [AddCommGroup H]
    {a b : V} (hab : a ≠ b) (h : H) (v : V) :
    ∑ u : V, edgeUnit a b h v u = (if v = a then h else 0) - (if v = b then h else 0) := by
  by_cases hva : v = a
  · subst hva
    have h1 : ∀ u : V, edgeUnit v b h v u = if u = b then h else 0 := by
      intro u
      unfold edgeUnit
      by_cases hub : u = b
      · subst hub; simp
      · simp [hub, hab]
    simp [h1, hab]
  · by_cases hvb : v = b
    · subst hvb
      have h1 : ∀ u : V, edgeUnit a v h v u = if u = a then -h else 0 := by
        intro u
        unfold edgeUnit
        by_cases hua : u = a
        · subst hua; simp [hva]
        · simp [hua, hva]
      simp [h1, hva]
    · have h1 : ∀ u : V, edgeUnit a b h v u = 0 := by
        intro u
        unfold edgeUnit
        simp [hva, hvb]
      simp [h1, hva, hvb]

/-- Push `h` along every step of a walk `p` in `S`. -/
private def walkFlow [DecidableEq V] {S : SimpleGraph V} {H : Type*} [AddCommGroup H] :
    ∀ {a b : V}, S.Walk a b → H → (V → V → H)
  | _, _, .nil, _ => fun _ _ => 0
  | _, _, @Walk.cons _ _ x y _ _ q, h => fun u v => edgeUnit x y h u v + walkFlow q h u v

omit [Fintype V] in
private lemma walkFlow_skew [DecidableEq V] {S : SimpleGraph V} {H : Type*} [AddCommGroup H]
    {a b : V} (p : S.Walk a b) (h : H) (u v : V) :
    walkFlow p h u v = -walkFlow p h v u := by
  induction p with
  | nil => simp [walkFlow]
  | @cons x y z hadj q ih =>
    simp only [walkFlow]
    rw [edgeUnit_skew hadj.ne h u v, ih, neg_add]

omit [Fintype V] in
private lemma walkFlow_support [DecidableEq V] {S : SimpleGraph V} {H : Type*} [AddCommGroup H]
    {a b : V} (p : S.Walk a b) (h : H) {u v : V} (huv : ¬ S.Adj u v) :
    walkFlow p h u v = 0 := by
  induction p with
  | nil => rfl
  | @cons x y z hadj q ih =>
    simp only [walkFlow]
    have hne : s(u, v) ≠ s(x, y) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv hadj
      · exact huv hadj.symm
    rw [edgeUnit_eq_zero_of_sym2_ne h hne, ih, zero_add]

private lemma sum_walkFlow [DecidableEq V] {S : SimpleGraph V} {H : Type*} [AddCommGroup H]
    {a b : V} (p : S.Walk a b) (h : H) (v : V) :
    ∑ u : V, walkFlow p h v u = (if v = a then h else 0) - (if v = b then h else 0) := by
  induction p with
  | nil => simp [walkFlow]
  | @cons x y z hadj q ih =>
    simp only [walkFlow]
    rw [Finset.sum_add_distrib, sum_edgeUnit hadj.ne h v, ih]
    abel

end Helpers

/-! ### Cycle rank under edge deletion -/

section CycleRankDeletion

omit [Fintype V] in
private lemma reachable_deleteEdge_or_via {G : SimpleGraph V} {a b u v : V}
    (w : G.Walk u v) :
    (G.deleteEdges {s(a, b)}).Reachable u v ∨
    ((G.deleteEdges {s(a, b)}).Reachable u a ∧ (G.deleteEdges {s(a, b)}).Reachable b v) ∨
    ((G.deleteEdges {s(a, b)}).Reachable u b ∧ (G.deleteEdges {s(a, b)}).Reachable a v) := by
  let G' := G.deleteEdges {s(a, b)}
  induction w with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons x y z hadj q ih =>
    by_cases heq : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨Reachable.refl _, h⟩)
        · exact Or.inr (Or.inl ⟨Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨Reachable.refl _, h⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨Reachable.refl _, h2⟩)
    · have hxy : G'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using heq⟩
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hxy.reachable.trans h)
      · exact Or.inr (Or.inl ⟨hxy.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hxy.reachable.trans h1, h2⟩)

omit [Fintype V] in
private lemma card_connectedComponent_deleteEdge_of_reachable {G : SimpleGraph V} {a b : V}
    (hreach : (G.deleteEdges {s(a, b)}).Reachable a b) :
    Nat.card (G.deleteEdges {s(a, b)}).ConnectedComponent = Nat.card G.ConnectedComponent := by
  let G' := G.deleteEdges {s(a, b)}
  have hle : G' ≤ G := deleteEdges_le {s(a, b)}
  have hiff : ∀ u v : V, G'.Reachable u v ↔ G.Reachable u v := by
    intro u v
    constructor
    · exact fun h => h.mono hle
    · rintro ⟨w⟩
      rcases reachable_deleteEdge_or_via (a := a) (b := b) w with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact (h1.trans hreach).trans h2
      · exact (h1.trans hreach.symm).trans h2
  let e : G'.ConnectedComponent ≃ G.ConnectedComponent :=
    { toFun := ConnectedComponent.map (Hom.ofLE hle)
      invFun := ConnectedComponent.lift (fun v => G'.connectedComponentMk v) fun u v w _ =>
        ConnectedComponent.sound ((hiff u v).mpr w.reachable)
      left_inv := fun c => by
        induction c using ConnectedComponent.ind with
        | h v => rfl
      right_inv := fun c => by
        induction c using ConnectedComponent.ind with
        | h v => rfl }
  exact Nat.card_congr e

private lemma card_connectedComponent_deleteEdge_of_not_reachable {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hbr : ¬ (G.deleteEdges {s(a, b)}).Reachable a b) :
    Nat.card (G.deleteEdges {s(a, b)}).ConnectedComponent = Nat.card G.ConnectedComponent + 1 := by
  classical
  let G' := G.deleteEdges {s(a, b)}
  have hle : G' ≤ G := deleteEdges_le {s(a, b)}
  let φ : G'.ConnectedComponent → G.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hle)
  let ca : G'.ConnectedComponent := G'.connectedComponentMk a
  let cb : G'.ConnectedComponent := G'.connectedComponentMk b
  have hcab : ca ≠ cb := fun h => hbr (ConnectedComponent.exact h)
  have hφab : φ ca = φ cb := ConnectedComponent.sound hab.reachable
  have hbij : Function.Bijective fun x : {c : G'.ConnectedComponent // c ≠ cb} => φ x.1 := by
    constructor
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
      apply Subtype.ext
      induction c₁ using ConnectedComponent.ind with
      | h u =>
        induction c₂ using ConnectedComponent.ind with
        | h v =>
          have hG : G.Reachable u v := ConnectedComponent.exact heq
          obtain ⟨w⟩ := hG
          rcases reachable_deleteEdge_or_via (a := a) (b := b) w with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ConnectedComponent.sound h
          · exfalso; exact hc₂ (ConnectedComponent.sound h2.symm)
          · exfalso; exact hc₁ (ConnectedComponent.sound h1)
    · intro y
      induction y using ConnectedComponent.ind with
      | h v =>
        by_cases hcb : G'.connectedComponentMk v = cb
        · refine ⟨⟨ca, hcab⟩, ?_⟩
          dsimp only
          rw [hφab, ← hcb]
          rfl
        · exact ⟨⟨G'.connectedComponentMk v, hcb⟩, rfl⟩
  let e : {c : G'.ConnectedComponent // c ≠ cb} ≃ G.ConnectedComponent := Equiv.ofBijective _ hbij
  have hcard1 : Fintype.card {c : G'.ConnectedComponent // c ≠ cb} = Fintype.card G.ConnectedComponent :=
    Fintype.card_congr e
  have hcard2 : Fintype.card {c : G'.ConnectedComponent // c ≠ cb} + 1 =
      Fintype.card G'.ConnectedComponent := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card G'.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cb⟩
    omega
  change Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent + 1
  simp only [Nat.card_eq_fintype_card]
  omega

private lemma card_edgeFinset_deleteEdge [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    (G.deleteEdges {s(a, b)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  have heq : (G.deleteEdges {s(a, b)}).edgeFinset = G.edgeFinset.erase s(a, b) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, ne_eq]
      tauto
  rw [heq]
  exact Finset.card_erase_add_one (G.mem_edgeFinset.mpr hab)

end CycleRankDeletion

/-! ### Part 1: Flow-space dimension and Tutte's flow polynomial -/

section FlowPolynomial

private lemma isGroupFlow_eq_zero_on_bridge {G : SimpleGraph V} {H : Type*} [AddCommGroup H]
    {f : V → V → H} (hf : IsGroupFlow G H f) {a b : V}
    (hbr : ¬ (G.deleteEdges {s(a, b)}).Reachable a b) : f a b = 0 := by
  classical
  let G' := G.deleteEdges {s(a, b)}
  let C : Finset V := Finset.univ.filter fun v => G'.Reachable a v
  have haC : a ∈ C := by simp [C]
  have hbC : b ∉ C := by simp [C, G', hbr]
  have hsum_zero : ∑ v ∈ C, ∑ u : V, f v u = 0 :=
    Finset.sum_eq_zero fun v _ => hf.conservation v
  have hsplit : ∑ v ∈ C, ∑ u : V, f v u =
      (∑ v ∈ C, ∑ u ∈ C, f v u) + ∑ v ∈ C, ∑ u ∈ Cᶜ, f v u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact (Finset.sum_add_sum_compl C (f v)).symm
  have hinner : ∑ v ∈ C, ∑ u ∈ C, f v u = 0 :=
    sum_skew_eq_zero C f hf.skew hf.diag
  have hcross : ∀ v ∈ C, ∀ u ∈ Cᶜ, (v = a ∧ u = b) ∨ f v u = 0 := by
    intro v hv u hu
    by_cases hadj : G.Adj v u
    · by_cases heq : s(v, u) = s(a, b)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exfalso; exact hbC hv
      · exfalso
        have hv' : G'.Reachable a v := (Finset.mem_filter.mp hv).2
        have hvu : G'.Adj v u := SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using heq⟩
        have hu' : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hv'.trans hvu.reachable⟩
        exact (Finset.mem_compl.mp hu) hu'
    · exact Or.inr (hf.support v u hadj)
  have houter : ∑ v ∈ C, ∑ u ∈ Cᶜ, f v u = f a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · intro u hu hub
        rcases hcross a haC u hu with ⟨_, rfl⟩ | h0
        · exact (hub rfl).elim
        · exact h0
      · intro hb; exact (hb (Finset.mem_compl.mpr hbC)).elim
    · intro v hv hva
      refine Finset.sum_eq_zero fun u hu => ?_
      rcases hcross v hv u hu with ⟨rfl, _⟩ | h0
      · exact (hva rfl).elim
      · exact h0
    · intro ha; exact (ha haC).elim
  rw [hinner, zero_add, houter] at hsplit
  exact hsplit.symm.trans hsum_zero

private lemma le_edgeCard_add_comp_and_card_groupFlow [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V ≤ G.edgeFinset.card + Nat.card G.ConnectedComponent ∧
    ∀ (H : Type) [AddCommGroup H] [Fintype H],
      Nat.card (GroupFlow G H) = (Fintype.card H) ^ cycleRank G := by
  classical
  suffices h : ∀ n : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = n →
      Fintype.card V ≤ G.edgeFinset.card + Nat.card G.ConnectedComponent ∧
      ∀ (H : Type) [AddCommGroup H] [Fintype H],
        Nat.card (GroupFlow G H) = (Fintype.card H) ^ cycleRank G from
    h G.edgeFinset.card G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hcard
    by_cases hemp : G.edgeFinset = ∅
    · have hna : ∀ u v : V, ¬ G.Adj u v := by
        intro u v hadj
        have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      have hreach_iff : ∀ u v : V, G.Reachable u v ↔ u = v := by
        intro u v
        refine ⟨fun ⟨w⟩ => ?_, fun h => h ▸ Reachable.refl _⟩
        cases w with
        | nil => rfl
        | cons hadj _ => exact (hna _ _ hadj).elim
      let eComp : V ≃ G.ConnectedComponent :=
        { toFun := G.connectedComponentMk
          invFun := ConnectedComponent.lift id fun u v w _ => (hreach_iff u v).mp w.reachable
          left_inv := fun _ => rfl
          right_inv := fun c => by
            induction c using ConnectedComponent.ind with
            | h v => rfl }
      have hcomp_card : Nat.card G.ConnectedComponent = Fintype.card V := by
        rw [← Nat.card_congr eComp, Nat.card_eq_fintype_card]
      have hrank : cycleRank G = 0 := by
        unfold cycleRank
        rw [hemp, Finset.card_empty, ← Nat.card_eq_fintype_card, hcomp_card]
        omega
      refine ⟨by rw [hemp, Finset.card_empty, hcomp_card]; omega, fun H _ _ => ?_⟩
      rw [hrank, pow_zero]
      have hsub : Subsingleton (GroupFlow G H) := by
        refine ⟨fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => Subtype.ext ?_⟩
        funext u v
        change f₁ u v = f₂ u v
        rw [hf₁.support u v (hna u v), hf₂.support u v (hna u v)]
      have hne : Nonempty (GroupFlow G H) := ⟨⟨fun _ _ => 0, isGroupFlow_zero G H⟩⟩
      exact Nat.card_unique
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he
        let G' := G.deleteEdges {s(a, b)}
        have hle : G' ≤ G := deleteEdges_le {s(a, b)}
        have hedge : G'.edgeFinset.card + 1 = G.edgeFinset.card :=
          card_edgeFinset_deleteEdge hab
        have hlt : G'.edgeFinset.card < n := by omega
        obtain ⟨hV_le', hcard'⟩ := ih G'.edgeFinset.card hlt G' rfl
        by_cases hreach : G'.Reachable a b
        · have hcomp : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent :=
            card_connectedComponent_deleteEdge_of_reachable hreach
          have hrank : cycleRank G = cycleRank G' + 1 := by
            unfold cycleRank
            simp only [← Nat.card_eq_fintype_card] at hV_le' ⊢
            omega
          refine ⟨by omega, fun H _ _ => ?_⟩
          obtain ⟨p⟩ := hreach
          let cyc (h : H) : V → V → H := fun u v => edgeUnit a b h u v + walkFlow p (-h) u v
          have hcyc_flow : ∀ h : H, IsGroupFlow G H (cyc h) := by
            intro h
            refine ⟨?_, ?_, ?_⟩
            · intro u v
              simp only [cyc]
              rw [edgeUnit_skew hab.ne h u v, walkFlow_skew p (-h) u v, neg_add]
            · intro u v huv
              simp only [cyc]
              have hne : s(u, v) ≠ s(a, b) := by
                intro heq
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv hab
                · exact huv hab.symm
              have huv' : ¬ G'.Adj u v := fun h' => huv (hle h')
              rw [edgeUnit_eq_zero_of_sym2_ne h hne, walkFlow_support p (-h) huv', add_zero]
            · intro v
              simp only [cyc]
              rw [Finset.sum_add_distrib, sum_edgeUnit hab.ne h v, sum_walkFlow p (-h) v]
              split_ifs <;> abel
          have hna' : ¬ G'.Adj a b := fun h' =>
            (SimpleGraph.deleteEdges_adj.mp h').2 (Set.mem_singleton _)
          have hcyc_ab : ∀ h : H, cyc h a b = h := by
            intro h
            simp only [cyc]
            rw [edgeUnit_self a b h, walkFlow_support p (-h) hna', add_zero]
          let eEquiv : GroupFlow G' H × H ≃ GroupFlow G H :=
            { toFun := fun ⟨⟨g, hg⟩, h⟩ =>
                ⟨fun u v => g u v + cyc h u v, (hg.mono_graph hle).add (hcyc_flow h)⟩
              invFun := fun ⟨f, hf⟩ =>
                ⟨⟨fun u v => f u v - cyc (f a b) u v, by
                  refine ⟨?_, ?_, ?_⟩
                  · intro u v
                    exact (hf.sub (hcyc_flow (f a b))).skew u v
                  · intro u v huv'
                    by_cases heq : s(u, v) = s(a, b)
                    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · rw [hcyc_ab, sub_self]
                      · rw [hf.skew u v, (hcyc_flow (f v u)).skew u v, hcyc_ab, sub_self]
                    · have huv : ¬ G.Adj u v := fun hadj =>
                        huv' (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using heq⟩)
                      exact (hf.sub (hcyc_flow (f a b))).support u v huv
                  · exact (hf.sub (hcyc_flow (f a b))).conservation⟩, f a b⟩
              left_inv := fun ⟨⟨g, hg⟩, h⟩ => by
                have hgab : g a b = 0 := hg.support a b hna'
                have hval : g a b + cyc h a b = h := by rw [hgab, hcyc_ab, zero_add]
                apply Prod.ext
                · apply Subtype.ext
                  funext u v
                  simp [hval]
                · exact hval
              right_inv := fun ⟨f, hf⟩ => by
                apply Subtype.ext
                funext u v
                simp }
          rw [hrank, ← Nat.card_congr eEquiv, Nat.card_prod, hcard' H,
            Nat.card_eq_fintype_card, pow_succ]
        · have hcomp : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent + 1 :=
            card_connectedComponent_deleteEdge_of_not_reachable hab hreach
          have hrank : cycleRank G = cycleRank G' := by
            unfold cycleRank
            simp only [← Nat.card_eq_fintype_card]
            omega
          refine ⟨by omega, fun H _ _ => ?_⟩
          let eEquiv : GroupFlow G' H ≃ GroupFlow G H :=
            { toFun := fun ⟨g, hg⟩ => ⟨g, hg.mono_graph hle⟩
              invFun := fun ⟨f, hf⟩ =>
                ⟨f, ⟨hf.skew, fun u v huv' => by
                  by_cases heq : s(u, v) = s(a, b)
                  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact isGroupFlow_eq_zero_on_bridge hf hreach
                    · rw [hf.skew u v, isGroupFlow_eq_zero_on_bridge hf hreach, neg_zero]
                  · exact hf.support u v fun hadj =>
                      huv' (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using heq⟩),
                  hf.conservation⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [hrank, ← Nat.card_congr eEquiv, hcard' H]

theorem card_groupFlow_eq_pow_cycleRank_proof [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Type) [AddCommGroup H] [Fintype H] :
    Nat.card (GroupFlow G H) = (Fintype.card H) ^ cycleRank G :=
  (le_edgeCard_add_comp_and_card_groupFlow G).2 H

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ t ∈ s.powerset.image (insert a), (-1 : ℤ) ^ t.card =
          -∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hat, pow_succ]
          ring
        · intro t₁ ht₁ t₂ ht₂ heq
          have ha₁ : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
          have ha₂ : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
          have := congrArg (fun s' => s'.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [himg, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a t'))

omit [Fintype V] in
private def flowZeroOnEdge {H : Type*} [AddCommGroup H] (f : V → V → H)
    (hskew : ∀ u v, f u v = -f v u) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => f u v = 0, fun u v => propext <| by
    dsimp only
    constructor <;> intro h
    · rw [hskew v u, h, neg_zero]
    · rw [hskew u v, h, neg_zero]⟩

theorem eval_flowPolynomial_card_proof [DecidableEq V] (G : SimpleGraph V) (H : Type)
    [AddCommGroup H] [Fintype H] :
    (flowPolynomial G).eval (Fintype.card H : ℤ) =
      (Nat.card (NowhereZeroGroupFlow G H) : ℤ) := by
  classical
  let E : Finset (Sym2 V) := G.edgeFinset
  let zeroEdges (f : GroupFlow G H) : Finset (Sym2 V) :=
    E.filter fun e => flowZeroOnEdge f.1 f.2.skew e
  have hcard_del : ∀ A ∈ E.powerset,
      Nat.card (GroupFlow (G.deleteEdges (A : Set (Sym2 V))) H) =
        (Finset.univ.filter fun f : GroupFlow G H => A ⊆ zeroEdges f).card := by
    intro A hA
    have hAE : A ⊆ E := Finset.mem_powerset.mp hA
    let eEquiv : GroupFlow (G.deleteEdges (A : Set (Sym2 V))) H ≃
        {f : GroupFlow G H // A ⊆ zeroEdges f} :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨⟨f, hf.mono_graph (deleteEdges_le _)⟩, by
            intro e heA
            refine Finset.mem_filter.mpr ⟨hAE heA, ?_⟩
            induction e using Sym2.ind with
            | _ u v =>
              change f u v = 0
              exact hf.support u v fun h' => (SimpleGraph.deleteEdges_adj.mp h').2 heA⟩
        invFun := fun ⟨⟨f, hf⟩, hsub⟩ =>
          ⟨f, ⟨hf.skew, fun u v huv' => by
            by_cases hmem : s(u, v) ∈ A
            · exact (Finset.mem_filter.mp (hsub hmem)).2
            · exact hf.support u v fun hadj =>
                huv' (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hmem⟩),
            hf.conservation⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Nat.card_congr eEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heval : (flowPolynomial G).eval (Fintype.card H : ℤ) =
      ∑ A ∈ E.powerset,
        (-1 : ℤ) ^ A.card * (Nat.card (GroupFlow (G.deleteEdges (A : Set (Sym2 V))) H) : ℤ) := by
    unfold flowPolynomial
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr (by congr 1) fun A _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X]
    rw [card_groupFlow_eq_pow_cycleRank_proof (G.deleteEdges (A : Set (Sym2 V))) H]
    simp only [Nat.cast_pow]
  have hswap : ∑ A ∈ E.powerset,
      (-1 : ℤ) ^ A.card * (Nat.card (GroupFlow (G.deleteEdges (A : Set (Sym2 V))) H) : ℤ) =
      ∑ f : GroupFlow G H, if zeroEdges f = ∅ then (1 : ℤ) else 0 := by
    calc
      ∑ A ∈ E.powerset,
          (-1 : ℤ) ^ A.card * (Nat.card (GroupFlow (G.deleteEdges (A : Set (Sym2 V))) H) : ℤ)
        = ∑ A ∈ E.powerset, ∑ f : GroupFlow G H,
            if A ⊆ zeroEdges f then (-1 : ℤ) ^ A.card else 0 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [hcard_del A hA, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ f : GroupFlow G H, ∑ A ∈ E.powerset,
            if A ⊆ zeroEdges f then (-1 : ℤ) ^ A.card else 0 := Finset.sum_comm
      _ = ∑ f : GroupFlow G H, ∑ A ∈ (zeroEdges f).powerset, (-1 : ℤ) ^ A.card := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext A
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
      _ = ∑ f : GroupFlow G H, if zeroEdges f = ∅ then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun f _ => sum_powerset_neg_one_pow (zeroEdges f)
  let nzEquiv : NowhereZeroGroupFlow G H ≃ {f : GroupFlow G H // zeroEdges f = ∅} :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨⟨f, hf.toIsGroupFlow⟩, by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heE, h0⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ u v =>
            exact hf.ne_zero u v (G.mem_edgeFinset.mp heE) h0⟩
      invFun := fun ⟨⟨f, hf⟩, hemp⟩ =>
        ⟨f, ⟨hf, fun u v huv h0 => by
          have hmem : s(u, v) ∈ zeroEdges ⟨f, hf⟩ :=
            Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv, h0⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty _ hmem⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [heval, hswap, Nat.card_congr nzEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem card_nowhereZeroGroupFlow_eq_proof (G : SimpleGraph V) {H₁ H₂ : Type}
    [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (hcard : Fintype.card H₁ = Fintype.card H₂) :
    Nat.card (NowhereZeroGroupFlow G H₁) = Nat.card (NowhereZeroGroupFlow G H₂) := by
  classical
  have hZ : (Nat.card (NowhereZeroGroupFlow G H₁) : ℤ) =
      (Nat.card (NowhereZeroGroupFlow G H₂) : ℤ) := by
    rw [← eval_flowPolynomial_card_proof G H₁, ← eval_flowPolynomial_card_proof G H₂, hcard]
  exact Int.ofNat.inj hZ

theorem hasNowhereZeroGroupFlow_iff_flowPolynomial_pos [DecidableEq V] (G : SimpleGraph V)
    (H : Type) [AddCommGroup H] [Fintype H] :
    HasNowhereZeroGroupFlow G H ↔ 0 < (flowPolynomial G).eval (Fintype.card H : ℤ) := by
  rw [eval_flowPolynomial_card_proof G H, Nat.cast_pos, Nat.card_pos_iff]
  exact ⟨fun ⟨f, hf⟩ => ⟨⟨⟨f, hf⟩⟩, inferInstance⟩, fun ⟨⟨⟨f, hf⟩⟩, _⟩ => ⟨f, hf⟩⟩

theorem hasNowhereZeroGroupFlow_iff_of_card_eq (G : SimpleGraph V) {H₁ H₂ : Type}
    [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (hcard : Fintype.card H₁ = Fintype.card H₂) :
    HasNowhereZeroGroupFlow G H₁ ↔ HasNowhereZeroGroupFlow G H₂ := by
  classical
  rw [hasNowhereZeroGroupFlow_iff_flowPolynomial_pos,
    hasNowhereZeroGroupFlow_iff_flowPolynomial_pos, hcard]

end FlowPolynomial

/-! ### Part 2: Tutte's lifting theorem (`ZMod k`-NZF ↔ integer `k`-NZF) -/

section LiftingTheorem

private structure IsFlowLift (G : SimpleGraph V) (k : ℕ) (g : V → V → ZMod k)
    (f : V → V → ℤ) : Prop where
  skew : ∀ u v, f u v = -f v u
  support : ∀ u v, ¬ G.Adj u v → f u v = 0
  mod_eq : ∀ u v, (f u v : ZMod k) = g u v
  abs_lt : ∀ u v, G.Adj u v → |f u v| < k

private lemma exists_flowLift {G : SimpleGraph V} {k : ℕ} [NeZero k] {g : V → V → ZMod k}
    (hg : IsNowhereZeroGroupFlow G (ZMod k) g) : ∃ f : V → V → ℤ, IsFlowLift G k g f := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → V → ℤ := fun u v =>
    if G.Adj u v then
      if e u < e v then ((g u v).val : ℤ) else -((g v u).val : ℤ)
    else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [f]
    by_cases huv : G.Adj u v
    · have hvu : G.Adj v u := huv.symm
      have hne : e u ≠ e v := fun h => huv.ne (e.injective h)
      simp only [huv, hvu, ↓reduceIte]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hgt, not_lt.mpr hgt.le]
    · have hvu : ¬ G.Adj v u := fun h => huv h.symm
      simp [huv, hvu]
  · intro u v huv
    simp [f, huv]
  · intro u v
    simp only [f]
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte]
      split_ifs
      · simp
      · simp [← hg.skew u v]
    · simp [huv, hg.support u v huv]
  · intro u v huv
    simp only [f, huv, ↓reduceIte]
    split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast ZMod.val_lt (g u v)
    · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast ZMod.val_lt (g v u)

private lemma exists_nodup_chain_of_reflTransGen {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {s t : α} (h : Relation.ReflTransGen R s t) :
    ∃ L : List α, L.Nodup ∧ L.head? = some s ∧ L.getLast? = some t ∧ L.IsChain R := by
  induction h with
  | refl =>
    exact ⟨[s], List.nodup_singleton s, rfl, rfl, List.isChain_singleton s⟩
  | @tail a b _ hab ih =>
    obtain ⟨L, hnodup, hhead, hlast, hchain⟩ := ih
    by_cases hb : b ∈ L
    · obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hb
      rw [hL] at hnodup hhead hchain
      refine ⟨L₁ ++ [b], ?_, ?_, ?_, ?_⟩
      · have hnd := List.nodup_append.mp hnodup
        refine List.nodup_append.mpr ⟨hnd.1, List.nodup_singleton b, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact hnd.2.2 x hx y List.mem_cons_self
      · cases L₁ with
        | nil => simpa using hhead
        | cons x xs => simpa using hhead
      · simp
      · have hsplit : L₁ ++ b :: L₂ = (L₁ ++ [b]) ++ L₂ := by simp
        rw [hsplit] at hchain
        exact (List.isChain_append.mp hchain).1
    · refine ⟨L ++ [b], ?_, ?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hnodup, List.nodup_singleton b, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun hxb => hb (hxb ▸ hx)
      · cases L with
        | nil => simp at hhead
        | cons x xs => simpa using hhead
      · simp
      · refine List.isChain_append.mpr ⟨hchain, List.isChain_singleton b, ?_⟩
        intro x hx y hy
        rw [hlast, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hx hy
        exact hab

private def chainFlow [DecidableEq V] (c : ℤ) : List V → V → V → ℤ
  | [] => fun _ _ => 0
  | [_] => fun _ _ => 0
  | a :: b :: rest => fun u v => edgeUnit a b c u v + chainFlow c (b :: rest) u v

omit [Fintype V] in
private lemma chainFlow_skew [DecidableEq V] (c : ℤ) (L : List V) (hnodup : L.Nodup) (u v : V) :
    chainFlow c L u v = -chainFlow c L v u := by
  induction L with
  | nil => simp [chainFlow]
  | cons a rest ih =>
    cases rest with
    | nil => simp [chainFlow]
    | cons b rest' =>
      have hnd := List.nodup_cons.mp hnodup
      have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
      simp only [chainFlow]
      rw [edgeUnit_skew hab c u v, ih hnd.2, neg_add]

omit [Fintype V] in
private lemma chainFlow_eq_zero_of_not_mem [DecidableEq V] (c : ℤ) {L : List V} {u v : V}
    (hu : u ∉ L ∨ v ∉ L) : chainFlow c L u v = 0 := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [chainFlow]
      have h1 : edgeUnit a b c u v = 0 := by
        unfold edgeUnit
        split_ifs with c1 c2
        · rcases hu with hu | hv
          · exact (hu (c1.1 ▸ List.mem_cons_self)).elim
          · exact (hv (c1.2 ▸ List.mem_cons_of_mem _ List.mem_cons_self)).elim
        · rcases hu with hu | hv
          · exact (hu (c2.1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)).elim
          · exact (hv (c2.2 ▸ List.mem_cons_self)).elim
        · rfl
      have h2 : chainFlow c (b :: rest') u v = 0 :=
        ih (hu.imp (fun h h' => h (List.mem_cons_of_mem _ h'))
          (fun h h' => h (List.mem_cons_of_mem _ h')))
      rw [h1, h2, add_zero]

private lemma sum_chainFlow [DecidableEq V] (c : ℤ) {L : List V} {s t : V}
    (hnodup : L.Nodup) (hhead : L.head? = some s) (hlast : L.getLast? = some t) (v : V) :
    ∑ u : V, chainFlow c L v u = (if v = s then c else 0) - (if v = t then c else 0) := by
  induction L generalizing s with
  | nil => simp at hhead
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [chainFlow]
    | cons b rest' =>
      have hnd := List.nodup_cons.mp hnodup
      have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
      have hlast' : (b :: rest').getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hlast
      simp only [chainFlow]
      rw [Finset.sum_add_distrib, sum_edgeUnit hab c v, ih hnd.2 rfl hlast']
      abel

omit [Fintype V] in
private lemma chainFlow_cases [DecidableEq V] (k : ℕ) (f : V → V → ℤ)
    (hskew : ∀ u v, f u v = -f v u) {L : List V} (hnodup : L.Nodup)
    (hchain : L.IsChain fun x y => 0 < f x y) (u v : V) :
    chainFlow (-(k : ℤ)) L u v = 0 ∨
    (chainFlow (-(k : ℤ)) L u v = -(k : ℤ) ∧ 0 < f u v) ∨
    (chainFlow (-(k : ℤ)) L u v = (k : ℤ) ∧ f u v < 0) := by
  induction L with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    cases rest with
    | nil => exact Or.inl rfl
    | cons b rest' =>
      have hnd := List.nodup_cons.mp hnodup
      have hab_pos : 0 < f a b := (List.isChain_cons_cons.mp hchain).1
      have hchain' : (b :: rest').IsChain fun x y => 0 < f x y :=
        (List.isChain_cons_cons.mp hchain).2
      simp only [chainFlow]
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨hu, hv⟩
        subst hu hv
        have htail : chainFlow (-(k : ℤ)) (v :: rest') u v = 0 :=
          chainFlow_eq_zero_of_not_mem _ (Or.inl hnd.1)
        rw [edgeUnit_self, htail, add_zero]
        exact Or.inr (Or.inl ⟨rfl, hab_pos⟩)
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨hu, hv⟩
          subst hu hv
          have hab : v ≠ u := fun h => hnd.1 (h ▸ List.mem_cons_self)
          have htail : chainFlow (-(k : ℤ)) (u :: rest') u v = 0 :=
            chainFlow_eq_zero_of_not_mem _ (Or.inr hnd.1)
          rw [edgeUnit_skew hab, edgeUnit_self, neg_neg, htail, add_zero]
          have hba_neg : f u v < 0 := by rw [hskew u v]; linarith
          exact Or.inr (Or.inr ⟨rfl, hba_neg⟩)
        · have he : edgeUnit a b (-(k : ℤ)) u v = 0 := by
            unfold edgeUnit
            simp [h1, h2]
          rw [he, zero_add]
          exact ih hnd.2 hchain'

theorem hasNowhereZeroGroupFlow_zmod_iff_hasNowhereZeroFlow_proof (G : SimpleGraph V) (k : ℕ)
    [NeZero k] :
    HasNowhereZeroGroupFlow G (ZMod k) ↔ HasNowhereZeroFlow G k := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    let div (f : V → V → ℤ) (v : V) : ℤ := ∑ u : V, f v u
    let imbalance (f : V → V → ℤ) : ℕ := ∑ v : V, (div f v).natAbs
    have hex : ∃ n : ℕ, ∃ f : V → V → ℤ, IsFlowLift G k g f ∧ imbalance f = n := by
      obtain ⟨f₀, hf₀⟩ := exists_flowLift hg
      exact ⟨imbalance f₀, f₀, hf₀, rfl⟩
    let n₀ := Nat.find hex
    obtain ⟨f, hf, hfim⟩ := Nat.find_spec hex
    have hmin : ∀ f' : V → V → ℤ, IsFlowLift G k g f' → n₀ ≤ imbalance f' :=
      fun f' hf' => Nat.find_min' hex ⟨f', hf', rfl⟩
    have hdiv_dvd : ∀ v : V, (k : ℤ) ∣ div f v := by
      intro v
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [div, Int.cast_sum, hf.mod_eq]
      exact hg.conservation v
    have hsum_div : ∑ v : V, div f v = 0 :=
      sum_skew_eq_zero Finset.univ f hf.skew fun v => hf.support v v (G.loopless.irrefl v)
    have hn0 : n₀ = 0 := by
      by_contra hne0
      have hpos_im : 0 < imbalance f := hfim.symm ▸ Nat.pos_of_ne_zero hne0
      have hex_s : ∃ s : V, 0 < div f s := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ v : V, div f v = 0 := by
          intro v
          by_contra hv
          have hlt : div f v < 0 := lt_of_le_of_ne (hno v) hv
          have hsum_neg : ∑ w : V, div f w < 0 := by
            have := Finset.sum_lt_sum (s := Finset.univ) (f := div f) (g := fun _ => (0 : ℤ))
              (fun w _ => hno w) ⟨v, Finset.mem_univ v, hlt⟩
            simpa using this
          exact (ne_of_lt hsum_neg) hsum_div
        have him0 : imbalance f = 0 := Finset.sum_eq_zero fun v _ => by simp [hall0 v]
        omega
      obtain ⟨s, hs_pos⟩ := hex_s
      let R : V → V → Prop := fun x y => 0 < f x y
      let A : Finset V := Finset.univ.filter fun v => Relation.ReflTransGen R s v
      have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
      have hex_t : ∃ t ∈ A, div f t < 0 := by
        by_contra hno
        push Not at hno
        have hsum_pos : 0 < ∑ v ∈ A, div f v := by
          calc
            (0 : ℤ) = ∑ _v ∈ A, (0 : ℤ) := by simp
            _ < ∑ v ∈ A, div f v :=
              Finset.sum_lt_sum (fun v hv => hno v hv) ⟨s, hsA, hs_pos⟩
        have hsplit : ∑ v ∈ A, div f v =
            (∑ v ∈ A, ∑ u ∈ A, f v u) + ∑ v ∈ A, ∑ u ∈ Aᶜ, f v u := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          exact (Finset.sum_add_sum_compl A (f v)).symm
        have hinner : ∑ v ∈ A, ∑ u ∈ A, f v u = 0 :=
          sum_skew_eq_zero A f hf.skew fun v => hf.support v v (G.loopless.irrefl v)
        have houter : ∑ v ∈ A, ∑ u ∈ Aᶜ, f v u ≤ 0 := by
          refine Finset.sum_nonpos fun v hv => Finset.sum_nonpos fun u hu => ?_
          by_contra hpos
          push Not at hpos
          have hv' : Relation.ReflTransGen R s v := (Finset.mem_filter.mp hv).2
          have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hv'.tail hpos⟩
          exact (Finset.mem_compl.mp hu) huA
        linarith
      obtain ⟨t, htA, ht_neg⟩ := hex_t
      have hst : s ≠ t := fun h => by subst h; linarith
      obtain ⟨L, hnodup, hhead, hlast, hchain⟩ :=
        exists_nodup_chain_of_reflTransGen (Finset.mem_filter.mp htA).2
      let f' : V → V → ℤ := fun u v => f u v + chainFlow (-(k : ℤ)) L u v
      have hf' : IsFlowLift G k g f' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u v
          simp only [f']
          rw [hf.skew u v, chainFlow_skew (-(k : ℤ)) L hnodup u v, neg_add]
        · intro u v huv
          simp only [f']
          have hf0 : f u v = 0 := hf.support u v huv
          rcases chainFlow_cases k f hf.skew hnodup hchain u v with h0 | ⟨_, hpos⟩ | ⟨_, hneg⟩
          · rw [hf0, h0, add_zero]
          · linarith
          · linarith
        · intro u v
          simp only [f', Int.cast_add]
          rcases chainFlow_cases k f hf.skew hnodup hchain u v with h0 | ⟨h1, _⟩ | ⟨h2, _⟩
          · simp [h0, hf.mod_eq]
          · simp [h1, hf.mod_eq]
          · simp [h2, hf.mod_eq]
        · intro u v huv
          simp only [f']
          have hlt := hf.abs_lt u v huv
          rcases chainFlow_cases k f hf.skew hnodup hchain u v with h0 | ⟨h1, hpos⟩ | ⟨h2, hneg⟩
          · simpa [h0] using hlt
          · rw [h1]
            rw [abs_lt] at hlt ⊢
            constructor <;> linarith
          · rw [h2]
            rw [abs_lt] at hlt ⊢
            constructor <;> linarith
      have hdiv' : ∀ v : V, div f' v =
          div f v - (if v = s then (k : ℤ) else 0) + (if v = t then (k : ℤ) else 0) := by
        intro v
        simp only [div, f', Finset.sum_add_distrib, sum_chainFlow _ hnodup hhead hlast v]
        split_ifs <;> ring
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      have hs_ge : (k : ℤ) ≤ div f s := by
        obtain ⟨q, hq⟩ := hdiv_dvd s
        have hq_pos : 1 ≤ q := by nlinarith
        nlinarith
      have ht_le : div f t ≤ -(k : ℤ) := by
        obtain ⟨q, hq⟩ := hdiv_dvd t
        have hq_neg : q ≤ -1 := by nlinarith
        nlinarith
      have him_lt : imbalance f' < imbalance f := by
        have hle_each : ∀ v ∈ (Finset.univ : Finset V),
            (div f' v).natAbs ≤ (div f v).natAbs := by
          intro v _
          rw [hdiv' v]
          by_cases hvs : v = s
          · subst hvs; simp only [↓reduceIte, hst, add_zero]; omega
          · by_cases hvt : v = t
            · subst hvt; simp only [hvs, ↓reduceIte, sub_zero]; omega
            · simp [hvs, hvt]
        have hlt_s : (div f' s).natAbs < (div f s).natAbs := by
          rw [hdiv' s]
          simp only [↓reduceIte, hst, add_zero]
          omega
        exact Finset.sum_lt_sum hle_each ⟨s, Finset.mem_univ s, hlt_s⟩
      have := hmin f' hf'
      omega
    have hcons : ∀ v : V, ∑ u : V, f v u = 0 := by
      intro v
      have h0 : (div f v).natAbs = 0 := by
        have hsum0 : ∑ w : V, (div f w).natAbs = 0 := hfim.trans hn0
        exact (Finset.sum_eq_zero_iff.mp hsum0) v (Finset.mem_univ v)
      exact Int.natAbs_eq_zero.mp h0
    refine ⟨f, hf.skew, hf.support, ?_, hf.abs_lt, hcons⟩
    intro u v huv h0
    have hg0 : g u v = 0 := by rw [← hf.mod_eq u v, h0, Int.cast_zero]
    exact hg.ne_zero u v huv hg0
  · rintro ⟨f, hf⟩
    refine ⟨fun u v => (f u v : ZMod k), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u v
      rw [hf.skew u v, Int.cast_neg]
    · intro u v huv
      rw [hf.support u v huv, Int.cast_zero]
    · intro v
      rw [← Int.cast_sum, hf.conservation v, Int.cast_zero]
    · intro u v huv hmod
      have hdvd : (k : ℤ) ∣ f u v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
      have hne : f u v ≠ 0 := hf.ne_zero u v huv
      have hlt : |f u v| < k := hf.abs_lt u v huv
      have hdvd_nat : k ∣ (f u v).natAbs := Int.ofNat_dvd_left.mp hdvd
      have hpos : 0 < (f u v).natAbs := Int.natAbs_pos.mpr hne
      have hle : k ≤ (f u v).natAbs := Nat.le_of_dvd hpos hdvd_nat
      have : ((f u v).natAbs : ℤ) < k := by simpa [Int.natCast_natAbs] using hlt
      omega

end LiftingTheorem

/-! ### Main Theorem -/

theorem hasNowhereZeroGroupFlow_iff_hasNowhereZeroFlow_proof (G : SimpleGraph V) (H : Type)
    [AddCommGroup H] [Fintype H] :
    HasNowhereZeroGroupFlow G H ↔ HasNowhereZeroFlow G (Fintype.card H) := by
  have : NeZero (Fintype.card H) := ⟨Fintype.card_ne_zero⟩
  have hcard : Fintype.card H = Fintype.card (ZMod (Fintype.card H)) := (ZMod.card _).symm
  rw [hasNowhereZeroGroupFlow_iff_of_card_eq G hcard,
    hasNowhereZeroGroupFlow_zmod_iff_hasNowhereZeroFlow_proof G (Fintype.card H)]

end TutteFlowTheorem
