/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# Challenge: definitions and statements

This file is self-contained. It imports only Mathlib, repeats the definitions of
`BivaluedMatroidRigidity/Model.lean` that the statements use word for word, and states the main
theorems with `sorry`. These `sorry`s are the intended holes. `lake comparator` checks that each
statement and every definition it uses are identical to those proved in
`BivaluedImpossibility/Solution.lean`.

The model: `n` agents, `m` goods and two public values `q` and `p`; each agent reports the goods
it values at `p`; mechanisms are deterministic maps to complete allocations, without payments.
`Truthful`, `EF1` and `ParetoOptimal` follow X. Bu and B. Tao, arXiv:2407.13634v3, Section 2.
-/

set_option warn.sorry false

@[expose] public section

namespace BivaluedMatroidRigidity

/-! # Definitions -/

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

end BivaluedMatroidRigidity

/-! # Statements -/

namespace BivaluedImpossibility

open BivaluedMatroidRigidity

variable {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

/-- For two agents and at most eight goods one deterministic mechanism is truthful, EF1 and Pareto
optimal at all prices `0 < q < p`. -/
theorem exists_mechanism_of_le_eight (hm : m ≤ 8) :
    ∃ M : Profile 2 m → Alloc 2 m, ∀ q p : K, 0 < q → q < p → Admissible q p M := by
  sorry

/-- For two agents, `0 < 3 q < p` and an odd number `m ≥ 17` of goods there is no deterministic
mechanism that is truthful, EF1 and Pareto optimal. -/
theorem no_mechanism_of_large_odd (hq : 0 < q) (low : 3 * q < p) (hm : 17 ≤ m) (odd : m % 2 = 1) :
    ¬ ∃ M : Profile 2 m → Alloc 2 m, Admissible q p M := by
  sorry

/-- For two agents, `0 < 2 q < p` and an even number `m ≥ 26` of goods there is no deterministic
mechanism that is truthful, EF1 and Pareto optimal. -/
theorem no_mechanism_of_large_even (hq : 0 < q) (low : 2 * q < p) (hm : 26 ≤ m)
    (even : m % 2 = 0) : ¬ ∃ M : Profile 2 m → Alloc 2 m, Admissible q p M := by
  sorry

/-- **Main theorem.** For two agents and any two positive prices `q < p` there is no
deterministic mechanism that is truthful, EF1 and Pareto optimal once the number of goods is
large enough. -/
theorem no_mechanism_of_large [Archimedean K] (hq : 0 < q) (hp : q < p) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ¬ ∃ M : Profile 2 m → Alloc 2 m, Admissible q p M := by
  sorry

end BivaluedImpossibility
