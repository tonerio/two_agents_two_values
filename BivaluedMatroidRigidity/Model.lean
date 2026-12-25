/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# The model: indivisible goods with two public values

Every definition that occurs in an exported theorem is in this file.

There are `n` agents, `m` goods and two public values `q` and `p`. Each agent reports which
goods it values at `p`; all its other goods are worth `q` to it. Valuations are additive, a
mechanism is a deterministic map from report profiles to complete allocations, and there are
no payments.

`Truthful`, `EF1` and `ParetoOptimal` follow Definition 2.4, Definitions 2.1 and 2.2, and
Section 2.2 of X. Bu and B. Tao, *Truthful and Almost Envy-Free Mechanism of Allocating
Indivisible Goods: the Power of Randomness*, arXiv:2407.13634v3.

Prices are taken in an arbitrary linearly ordered field `K`, so `K = ℚ` and `K = ℝ` are both
covered. The theorems state their own sign conditions on `q` and `p`.
-/

@[expose] public section

namespace BivaluedMatroidRigidity

/-- One agent's report: for each good, whether the agent values it at the high value. -/
abbrev Report (m : ℕ) : Type := Fin m → Bool

/-- One report for each agent. -/
abbrev Profile (n m : ℕ) : Type := Fin n → Report m

/-- A complete allocation, recorded as the owner of each good. -/
abbrev Alloc (n m : ℕ) : Type := Fin m → Fin n

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The bundle that agent `i` receives in `A`. -/
def share (A : Alloc n m) (i : Fin n) : Finset (Fin m) := Finset.univ.filter fun g => A g = i

/-- The value of one good under a report: `p` if marked high, `q` otherwise. -/
def worth (q p : K) (r : Report m) (g : Fin m) : K := if r g then p else q

/-- Additive utility of a set of goods under a report. -/
def utility (q p : K) (r : Report m) (S : Finset (Fin m)) : K := ∑ g ∈ S, worth q p r g

/-- Dominant-strategy truthfulness: no unilateral misreport raises the true utility. -/
def Truthful (q p : K) (M : Profile n m → Alloc n m) : Prop :=
  ∀ (P : Profile n m) (i : Fin n) (r : Report m),
    utility q p (P i) (share (M (Function.update P i r)) i) ≤ utility q p (P i) (share (M P) i)

/-- Envy-freeness up to one good: for all agents `i` and `j`, deleting at most one good from
the bundle of `j` removes the envy of `i`. -/
def EF1 (q p : K) (P : Profile n m) (A : Alloc n m) : Prop :=
  ∀ i j : Fin n, ∃ S ⊆ share A j, S.card ≤ 1 ∧
    utility q p (P i) (share A j \ S) ≤ utility q p (P i) (share A i)

/-- Pareto optimality among all complete allocations. -/
def ParetoOptimal (q p : K) (P : Profile n m) (A : Alloc n m) : Prop :=
  ¬ ∃ B : Alloc n m,
    (∀ i, utility q p (P i) (share A i) ≤ utility q p (P i) (share B i)) ∧
      ∃ i, utility q p (P i) (share A i) < utility q p (P i) (share B i)

/-- A truthful mechanism whose outputs are always EF1 and Pareto optimal. -/
def Admissible (q p : K) (M : Profile n m → Alloc n m) : Prop :=
  Truthful q p M ∧ (∀ P, EF1 q p P (M P)) ∧ ∀ P, ParetoOptimal q p P (M P)

/-! ## Counting notions used by the characterizations -/

/-- The goods that a report marks high. -/
def highSet (r : Report m) : Finset (Fin m) := Finset.univ.filter fun g => r g = true

/-- The number of goods of `S` that the report `r` marks high. -/
def highCount (r : Report m) (S : Finset (Fin m)) : ℕ := (highSet r ∩ S).card

/-- `B` gives every agent as many goods as `A` does. -/
def SameSize (A B : Alloc n m) : Prop := ∀ i, (share B i).card = (share A i).card

/-- Among the allocations with the same bundle sizes as `A`, the allocation `A` maximizes the
number of goods held by an agent who values them high. -/
def OwnSizeHighMax (P : Profile n m) (A : Alloc n m) : Prop :=
  ∀ B : Alloc n m, SameSize A B →
    ∑ i, highCount (P i) (share B i) ≤ ∑ i, highCount (P i) (share A i)

/-- The report that marks exactly the goods held by agent `i` in `A`. -/
def bundleReport (A : Alloc n m) (i : Fin n) : Report m := fun g => decide (A g = i)

/-- The number of goods marked high by `new` and not by `old`. -/
def newHighs (old new : Report m) : ℕ := (highSet new \ highSet old).card

/-- A weighted menu for `M` is a family of potentials `F P i` such that
(1) when agent `i` changes its report, `F _ i` grows by at most `p - q` per newly marked good;
(2) `F` covers the price `p` of every good of a chosen bundle at the report marking that bundle;
(3) at every profile the potentials sum to at most the total utility of the chosen allocation. -/
def WeightedMenu (q p : K) (M : Profile n m → Alloc n m) : Prop :=
  ∃ F : Profile n m → Fin n → K,
    (∀ P i r, F (Function.update P i r) i ≤ F P i + (p - q) * newHighs (P i) r) ∧
    (∀ P i, p * (share (M P) i).card ≤ F (Function.update P i (bundleReport (M P) i)) i) ∧
    ∀ P, ∑ i, F P i ≤ ∑ i, utility q p (P i) (share (M P) i)

/-- At every profile, bundle sizes differ by at most one. -/
def Balanced (M : Profile n m → Alloc n m) : Prop :=
  ∀ P i j, (share (M P) j).card ≤ (share (M P) i).card + 1

/-- The reports covered by the three-agent quota theorem. For `m = 3r+1` these are the reports
with `2` to `m - 3` high goods; for `m = 3r+2`, with `2` to `m - 2` high goods. -/
def InteriorReport (r : ℕ) (v : Report m) : Prop :=
  2 ≤ (highSet v).card ∧ (highSet v).card + 2 ≤ 2 * (m - 2 * r - 1) + r

/-! ## The two-state rule for two agents -/

/-- The owner of the next good, given the owner `prev` of the previous one and whether agents
`0` and `1` mark the new good high. A good wanted by one agent goes to that agent; a good wanted
by both goes to the agent who did not get the previous good; an unwanted good stays put. -/
def nextOwner (prev : Fin 2) (a b : Bool) : Fin 2 :=
  match a, b with
  | true, false => 0
  | false, true => 1
  | true, true => if prev = 0 then 1 else 0
  | false, false => prev

/-- The state after `k` goods: the owner of good `k - 1`, with initial state `1`. -/
def ownerAfter (P : Profile 2 m) : ℕ → Fin 2
  | 0 => 1
  | k + 1 =>
    if h : k < m then nextOwner (ownerAfter P k) (P 0 ⟨k, h⟩) (P 1 ⟨k, h⟩)
    else ownerAfter P k

/-- Scan the goods in index order with the two-state automaton `nextOwner`. -/
def alternatingRule (P : Profile 2 m) : Alloc 2 m := fun g => ownerAfter P (g.val + 1)

end BivaluedMatroidRigidity
