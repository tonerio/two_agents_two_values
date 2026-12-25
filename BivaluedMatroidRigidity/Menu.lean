/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedMatroidRigidity.Basic

/-!
# Truthfulness without transfers

`truthful_iff_menu` : a mechanism is truthful exactly when it admits a weighted menu, a
Lipschitz potential that covers every chosen bundle and sums to at most the welfare.

`truthful_iff_highTruthful` : if an agent's bundle size never depends on its own report,
truthfulness says that no report raises the number of high goods the agent receives. This
condition does not mention the prices.
-/

@[expose] public section

open Finset

namespace BivaluedMatroidRigidity

variable {n m : ℕ} {M : Profile n m → Alloc n m}

/-- An agent's bundle size does not depend on its own report. -/
def OwnSizeFixed (M : Profile n m → Alloc n m) : Prop :=
  ∀ P i r, (share (M (Function.update P i r)) i).card = (share (M P) i).card

/-- No report raises the number of high goods that the agent receives. -/
def HighTruthful (M : Profile n m → Alloc n m) : Prop :=
  ∀ (P : Profile n m) (i : Fin n) (r : Report m),
    highCount (P i) (share (M (Function.update P i r)) i) ≤ highCount (P i) (share (M P) i)

theorem highCount_le_add_newHighs (old new : Report m) (S : Finset (Fin m)) :
    highCount new S ≤ highCount old S + newHighs old new := by
  unfold highCount newHighs
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro g hg
  obtain ⟨a, b⟩ := mem_inter.mp hg
  by_cases c : g ∈ highSet old
  · exact mem_union_left _ (mem_inter.mpr ⟨c, b⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨a, c⟩)

theorem highSet_bundleReport (A : Alloc n m) (i : Fin n) :
    highSet (bundleReport A i) = share A i := by
  ext g
  simp [bundleReport]

theorem highCount_add_newHighs_bundle (v : Report m) (A : Alloc n m) (i : Fin n) :
    highCount v (share A i) + newHighs v (bundleReport A i) = (share A i).card := by
  unfold highCount newHighs
  rw [highSet_bundleReport, inter_comm, card_inter_add_card_sdiff]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

theorem utility_add_newHighs_bundle (q p : K) (v : Report m) (A : Alloc n m) (i : Fin n) :
    utility q p v (share A i) + (p - q) * newHighs v (bundleReport A i) =
      p * (share A i).card := by
  have e := congrArg (fun x : ℕ => (x : K)) (highCount_add_newHighs_bundle v A i)
  simp only [Nat.cast_add] at e
  rw [utility_eq]
  linear_combination (p - q) * e

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem utility_bundleReport (q p : K) (A : Alloc n m) (i : Fin n) :
    utility q p (bundleReport A i) (share A i) = p * (share A i).card := by
  have h : highCount (bundleReport A i) (share A i) = (share A i).card := by
    rw [highCount_eq_hits, highSet_bundleReport]
    exact hits_eq.mpr (Subset.refl _)
  rw [utility_eq, h]
  ring

theorem utility_le_add_newHighs (hp : q ≤ p) (old new : Report m) (S : Finset (Fin m)) :
    utility q p new S ≤ utility q p old S + (p - q) * newHighs old new := by
  have h : (highCount new S : K) ≤ highCount old S + newHighs old new := by
    exact_mod_cast highCount_le_add_newHighs old new S
  rw [utility_eq, utility_eq]
  linear_combination mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp)

/-- Truthfulness without transfers is the existence of a weighted menu. No assumption on
bundle sizes is made. -/
theorem truthful_iff_menu (hp : q ≤ p) (M : Profile n m → Alloc n m) :
    Truthful q p M ↔ WeightedMenu q p M := by
  constructor
  · intro h
    refine ⟨fun P i => utility q p (P i) (share (M P) i), ?_, ?_, fun _ => le_rfl⟩
    · intro P i t
      simp only [Function.update_self]
      exact (utility_le_add_newHighs hp (P i) t _).trans (add_le_add_left (h P i t) _)
    · intro P i
      have he := h (Function.update P i (bundleReport (M P) i)) i (P i)
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self] at he
      rw [utility_bundleReport] at he
      simpa only [Function.update_self] using he
  · rintro ⟨F, leg, cover, cap⟩
    have bound (P : Profile n m) (i : Fin n) (t : Report m) :
        utility q p (P i) (share (M (Function.update P i t)) i) ≤ F P i := by
      have h := cover (Function.update P i t) i
      rw [Function.update_idem] at h
      have h' := h.trans (leg P i _)
      rw [← utility_add_newHighs_bundle q p (P i)] at h'
      exact le_of_add_le_add_right h'
    intro P i t
    have all (j : Fin n) : utility q p (P j) (share (M P) j) ≤ F P j := by
      simpa only [Function.update_eq_self] using bound P j (P j)
    apply (bound P i t).trans
    by_contra! hi
    exact not_lt_of_ge (cap P) (sum_lt_sum (fun j _ => all j) ⟨i, mem_univ _, hi⟩)

theorem truthful_iff_highTruthful (hp : q < p) (hs : OwnSizeFixed M) :
    Truthful q p M ↔ HighTruthful M := by
  unfold Truthful HighTruthful
  refine forall_congr' fun P => forall_congr' fun i => forall_congr' fun t => ?_
  rw [utility_eq, utility_eq, hs P i t, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (sub_pos.mpr hp), Nat.cast_le]

end BivaluedMatroidRigidity
