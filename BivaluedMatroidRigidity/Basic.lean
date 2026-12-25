/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedMatroidRigidity.Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Elementary facts about bundles and utilities

Utilities split as `q * |S| + (p - q) * highCount r S`. All later price arguments go through
this identity.
-/

@[expose] public section

open Finset

namespace BivaluedMatroidRigidity

section Hits

variable {G : Type} [DecidableEq G]

/-- The number of elements of `X` that lie in `A`. -/
def hits (A X : Finset G) : ℕ := (A ∩ X).card

theorem hits_le (A X : Finset G) : hits A X ≤ X.card := card_le_card inter_subset_right

theorem hits_eq {A X : Finset G} : hits A X = X.card ↔ X ⊆ A := by
  unfold hits
  rw [← inter_eq_right]
  exact ⟨eq_of_subset_of_card_le inter_subset_right ∘ ge_of_eq, congrArg card⟩

theorem hits_pos {A X : Finset G} : 0 < hits A X ↔ ∃ a ∈ A, a ∈ X := by
  simp [hits, card_pos, Finset.Nonempty]

end Hits

variable {n m : ℕ}

@[simp] theorem mem_share {A : Alloc n m} {i : Fin n} {g : Fin m} : g ∈ share A i ↔ A g = i := by
  simp [share]

@[simp] theorem mem_highSet {r : Report m} {g : Fin m} : g ∈ highSet r ↔ r g = true := by
  simp [highSet]

theorem highCount_eq_hits (r : Report m) (S : Finset (Fin m)) :
    highCount r S = hits (highSet r) S := rfl

theorem highCount_le_card (r : Report m) (S : Finset (Fin m)) : highCount r S ≤ S.card :=
  hits_le _ _

theorem highCount_eq_filter (r : Report m) (S : Finset (Fin m)) :
    highCount r S = (S.filter fun g => r g = true).card := by
  unfold highCount
  congr 1
  ext g
  simp [and_comm]

theorem highCount_eq_sum (R : Type*) [AddCommMonoidWithOne R] (r : Report m)
    (S : Finset (Fin m)) : (highCount r S : R) = ∑ g ∈ S, if r g = true then 1 else 0 := by
  rw [highCount_eq_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun g _ => ?_
  split <;> simp

theorem highCount_eq_sum_nat (r : Report m) (S : Finset (Fin m)) :
    highCount r S = ∑ g ∈ S, if r g = true then 1 else 0 := by
  rw [highCount_eq_filter, card_filter]

section Field

variable {K : Type*} [Field K]

theorem utility_eq (q p : K) (r : Report m) (S : Finset (Fin m)) :
    utility q p r S = q * S.card + (p - q) * highCount r S := by
  have e : ∀ g, worth q p r g = q + (p - q) * (if r g = true then 1 else 0) := by
    intro g
    cases h : r g <;> simp [worth, h]
  unfold utility
  rw [highCount_eq_sum K r S, mul_sum]
  simp_rw [e]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]

@[simp] theorem utility_empty (q p : K) (r : Report m) : utility q p r ∅ = 0 := by
  simp [utility]

theorem utility_erase (q p : K) (r : Report m) {S : Finset (Fin m)} {g : Fin m} (h : g ∈ S) :
    utility q p r (S \ {g}) = utility q p r S - worth q p r g := by
  have e := sum_sdiff (f := worth q p r) (singleton_subset_iff.mpr h)
  rw [sum_singleton] at e
  unfold utility
  linear_combination e

end Field

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
theorem worth_nonneg {q p : K} (hq : 0 ≤ q) (hp : q ≤ p) (r : Report m) (g : Fin m) :
    0 ≤ worth q p r g := by
  unfold worth
  split
  · exact hq.trans hp
  · exact hq

omit [Field K] [IsStrictOrderedRing K] in
theorem worth_le {q p : K} (hp : q ≤ p) (r : Report m) (g : Fin m) : worth q p r g ≤ p := by
  unfold worth
  split
  · exact le_rfl
  · exact hp

theorem utility_nonneg {q p : K} (hq : 0 ≤ q) (hp : q ≤ p) (r : Report m)
    (S : Finset (Fin m)) : 0 ≤ utility q p r S :=
  sum_nonneg fun g _ => worth_nonneg hq hp r g

/-- Removing at most one good lowers a utility by at most `p`. -/
theorem utility_le_of_small {q p : K} (hq : 0 ≤ q) (hp : q ≤ p) (r : Report m)
    {S T : Finset (Fin m)} (sub : S ⊆ T) (small : S.card ≤ 1) :
    utility q p r T ≤ utility q p r (T \ S) + p := by
  have e := sum_sdiff (f := worth q p r) sub
  have b : (∑ g ∈ S, worth q p r g) ≤ p := by
    refine (sum_le_card_nsmul S _ p fun g _ => worth_le hp r g).trans ?_
    rw [nsmul_eq_mul]
    have c : (S.card : K) ≤ 1 := by exact_mod_cast small
    exact (mul_le_mul_of_nonneg_right c (hq.trans hp)).trans_eq (one_mul p)
  unfold utility
  linarith only [e, b]

end Ordered

theorem size_total (A : Alloc n m) : (∑ i, (share A i).card) = m := by
  simp only [share, card_filter]
  rw [sum_comm]
  simp

theorem total_two (A : Alloc 2 m) (i j : Fin 2) (ne : i ≠ j) :
    (share A i).card + (share A j).card = m := by
  have h := size_total (A := A)
  rw [Fin.sum_univ_two] at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rwa [show j = 1 by omega]
  rw [show j = 0 by omega, Nat.add_comm]
  exact h

theorem share_injective {A B : Alloc 2 m} {i : Fin 2} (e : share A i = share B i) : A = B := by
  funext g
  have t := Finset.ext_iff.mp e g
  simp only [mem_share] at t
  omega

/-- A weighted count of utilities can be summed good by good over the owners. -/
theorem sum_share {R : Type*} [AddCommMonoid R] (A : Alloc n m) (f : Fin n → Fin m → R) :
    (∑ i, ∑ g ∈ share A i, f i g) = ∑ g, f (A g) g := by
  rw [← sum_fiberwise univ A (fun g => f (A g) g)]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun g hg => ?_
  rw [mem_share.mp hg]

end BivaluedMatroidRigidity
