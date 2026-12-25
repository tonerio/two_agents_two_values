/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Table
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.IntervalCases

/-!
# An accepted table is a valid rule

`Table.valid_of_check`: if `check m k T` holds for `m ≤ 8`, the outcomes of the table `T`, read as
sets of goods, satisfy the local conditions `Table.Valid`.
-/

@[expose] public section

namespace BivaluedImpossibility

namespace Table

open Finset BivaluedMatroidRigidity

variable {m : ℕ}

/-- The number that encodes a set of goods. -/
def code (A : Finset (Fin m)) : ℕ := ∑ g ∈ A, 2 ^ g.val

theorem code_insert {A : Finset (Fin m)} {x : Fin m} (hx : x ∉ A) :
    code (insert x A) = code A + 2 ^ x.val := by
  rw [code, sum_insert hx, Nat.add_comm]
  rfl

/-- The goods encoded by a number. -/
def decode (m a : ℕ) : Finset (Fin m) := univ.filter fun g => a.testBit g.val = true

theorem mem_decode {a : ℕ} {g : Fin m} : g ∈ decode m a ↔ a.testBit g.val = true := by
  simp [decode]

/-- The finite facts about encodings of subsets of at most eight goods. -/
private theorem facts : ∀ m ≤ 8, (∀ A : Finset (Fin m), code A < 2 ^ m ∧ decode m (code A) = A) ∧
    ∀ a < 2 ^ m, pop a = (decode m a).card ∧ code (decode m a) = a := by
  intro m hm
  interval_cases m <;> decide +kernel

theorem code_lt (hm : m ≤ 8) (A : Finset (Fin m)) : code A < 2 ^ m := ((facts m hm).1 A).1

theorem decode_code (hm : m ≤ 8) (A : Finset (Fin m)) : decode m (code A) = A :=
  ((facts m hm).1 A).2

theorem code_decode (hm : m ≤ 8) {a : ℕ} (ha : a < 2 ^ m) : code (decode m a) = a :=
  ((facts m hm).2 a ha).2

theorem pop_eq (hm : m ≤ 8) {a : ℕ} (ha : a < 2 ^ m) : pop a = (decode m a).card :=
  ((facts m hm).2 a ha).1

theorem testBit_code (hm : m ≤ 8) (A : Finset (Fin m)) (g : Fin m) :
    (code A).testBit g.val = true ↔ g ∈ A := by
  rw [← mem_decode, decode_code hm]

theorem decode_land (a b : ℕ) : decode m (Nat.land a b) = decode m a ∩ decode m b := by
  ext g
  rw [mem_inter, mem_decode, mem_decode, mem_decode]
  change (a &&& b).testBit g.val = true ↔ _
  rw [Nat.testBit_land, Bool.and_eq_true]

theorem decode_lor (a b : ℕ) : decode m (Nat.lor a b) = decode m a ∪ decode m b := by
  ext g
  rw [mem_union, mem_decode, mem_decode, mem_decode]
  change (a ||| b).testBit g.val = true ↔ _
  rw [Nat.testBit_lor, Bool.or_eq_true]

theorem pop_land (hm : m ≤ 8) {a b : ℕ} (ha : a < 2 ^ m) :
    pop (Nat.land a b) = (decode m a ∩ decode m b).card := by
  rw [← decode_land, pop_eq hm]
  exact Nat.and_le_left.trans_lt ha

theorem pop_lor (hm : m ≤ 8) {a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    pop (Nat.lor a b) = (decode m a ∪ decode m b).card := by
  rw [← decode_lor, pop_eq hm]
  exact Nat.or_lt_two_pow ha hb

/-- The bundle of agent `0` as a set of goods. -/
def share₀ (m T : ℕ) (A B : Finset (Fin m)) : Finset (Fin m) :=
  decode m (bundle m T (code A) (code B))

/-- What the check says about sets of goods. -/
structure Valid (m k : ℕ) (S : Finset (Fin m) → Finset (Fin m) → Finset (Fin m)) : Prop where
  card : ∀ A B, (S A B).card = k
  wishes : ∀ A B, (S A B ∩ A).card + (B \ S A B).card =
    min (A ∪ B).card (min (k + B.card) (m - k + A.card))
  fair₀ : ∀ A B, A.card ≤ 2 * (S A B ∩ A).card + 1
  fair₁ : ∀ A B, B.card ≤ 2 * (B \ S A B).card + 1
  lock₀ : ∀ A B, S (S A B) B = S A B
  lock₁ : ∀ A B, S A (S A B)ᶜ = S A B
  step₀ : ∀ A B, ∀ x ∉ A, (S A B ∩ A).card ≤ (S (insert x A) B ∩ insert x A).card ∧
    (S (insert x A) B ∩ insert x A).card ≤ (S A B ∩ A).card + 1
  step₁ : ∀ A B, ∀ x ∉ B, (B \ S A B).card ≤ (insert x B \ S A (insert x B)).card ∧
    (insert x B \ S A (insert x B)).card ≤ (B \ S A B).card + 1

theorem step_iff {x y : ℕ} : step x y = true ↔ x ≤ y ∧ y ≤ x + 1 := by
  simp only [step, Bool.or_eq_true, Nat.beq_eq]
  omega

theorem compl_code (hm : m ≤ 8) {s : ℕ} (hs : s < 2 ^ m) :
    code (decode m s)ᶜ = Nat.sub (Nat.pred (Nat.pow 2 m)) s := by
  have total : ∀ A : Finset (Fin m), code A + code Aᶜ = code (univ : Finset (Fin m)) := fun A =>
    sum_add_sum_compl A _
  have full : code (univ : Finset (Fin m)) = 2 ^ m - 1 := by
    interval_cases m <;> decide
  have := total (decode m s)
  rw [code_decode hm hs, full] at this
  change _ = 2 ^ m - 1 - s
  omega

theorem valid_of_check {k T : ℕ} (hm : m ≤ 8) (h : check m k T = true) :
    Valid m k (share₀ m T) := by
  have key : ∀ A B : Finset (Fin m), checkAt m k T (code A) (code B) = true := fun A B =>
    (all_iff _ _).mp ((all_iff _ _).mp h _ (code_lt hm A)) _ (code_lt hm B)
  have lt : ∀ A B : Finset (Fin m), bundle m T (code A) (code B) < 2 ^ m := by
    intro A B
    have := key A B
    simp only [checkAt, Bool.and_eq_true, Nat.ble_eq] at this
    exact this.1.1.1.1.1.1.1
  have c₀ : ∀ A B : Finset (Fin m),
      count₀ m T (code A) (code B) = (share₀ m T A B ∩ A).card := by
    intro A B
    rw [count₀, pop_land hm (lt A B), decode_code hm]
    rfl
  have c₁ : ∀ A B : Finset (Fin m),
      count₁ m T (code A) (code B) = (B \ share₀ m T A B).card := by
    intro A B
    rw [count₁, pop_land hm (lt A B), pop_eq hm (code_lt hm B), decode_code hm]
    change B.card - (share₀ m T A B ∩ B).card = _
    rw [card_sdiff]
  have cs : ∀ A B : Finset (Fin m), code (share₀ m T A B) = bundle m T (code A) (code B) :=
    fun A B => code_decode hm (lt A B)
  refine ⟨fun A B => ?_, fun A B => ?_, fun A B => ?_, fun A B => ?_, fun A B => ?_, fun A B => ?_,
    fun A B x hx => ?_, fun A B x hx => ?_⟩
  all_goals
    have K := key A B
    simp only [checkAt, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at K
    obtain ⟨⟨⟨⟨⟨⟨⟨k₁, k₂⟩, k₃⟩, k₄⟩, k₅⟩, k₆⟩, k₇⟩, k₈⟩ := K
  · rw [← k₂, pop_eq hm (lt A B)]
    rfl
  · rw [c₀, c₁, pop_lor hm (code_lt hm A) (code_lt hm B), pop_eq hm (code_lt hm A),
      pop_eq hm (code_lt hm B), decode_code hm, decode_code hm] at k₃
    exact k₃
  · rw [c₀, pop_eq hm (code_lt hm A), decode_code hm] at k₄
    exact k₄
  · rw [c₁, pop_eq hm (code_lt hm B), decode_code hm] at k₅
    exact k₅
  · have : bundle m T (code (share₀ m T A B)) (code B) = bundle m T (code A) (code B) := by
      rw [cs]
      exact k₆
    rw [share₀, this]
    rfl
  · have : bundle m T (code A) (code (share₀ m T A B)ᶜ) = bundle m T (code A) (code B) := by
      rw [share₀, compl_code hm (lt A B)]
      exact k₇
    rw [share₀, this]
    rfl
  · have := (all_iff _ _).mp k₈ x.val x.isLt
    rw [Bool.and_eq_true, Bool.or_eq_true, testBit_code hm] at this
    have := step_iff.mp (this.1.resolve_left hx)
    change count₀ m T (code A) (code B) ≤ count₀ m T (code A + 2 ^ x.val) (code B) ∧
      count₀ m T (code A + 2 ^ x.val) (code B) ≤ count₀ m T (code A) (code B) + 1 at this
    rwa [← code_insert hx, c₀, c₀] at this
  · have := (all_iff _ _).mp k₈ x.val x.isLt
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, testBit_code hm,
      testBit_code hm] at this
    have := step_iff.mp (this.2.resolve_left hx)
    change count₁ m T (code A) (code B) ≤ count₁ m T (code A) (code B + 2 ^ x.val) ∧
      count₁ m T (code A) (code B + 2 ^ x.val) ≤ count₁ m T (code A) (code B) + 1 at this
    rwa [← code_insert hx, c₁, c₁] at this

end Table

end BivaluedImpossibility
