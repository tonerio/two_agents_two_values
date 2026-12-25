/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.TableSound

/-!
# The mechanism of a valid rule

`Table.Valid.admissible`: a rule that passes the local conditions is truthful, EF1 and Pareto
optimal at all prices `0 < q < p`. `Table.admissible` applies this to an accepted table.
-/

@[expose] public section

namespace BivaluedImpossibility

namespace Table

open Finset BivaluedMatroidRigidity

variable {m k : ℕ}

/-- A counting function that grows by at most one per good and is full at `s` is at least
`|s ∩ A|` everywhere. -/
theorem le_of_step {G : Type*} [DecidableEq G] (f : Finset G → ℕ)
    (h : ∀ A, ∀ x ∉ A, f A ≤ f (insert x A) ∧ f (insert x A) ≤ f A + 1) {s : Finset G}
    (lock : f s = s.card) (A : Finset G) : (s ∩ A).card ≤ f A := by
  have both : ∀ C B : Finset G, Disjoint C B → f B ≤ f (B ∪ C) ∧ f (B ∪ C) ≤ f B + C.card := by
    intro C B
    induction C using Finset.induction_on with
    | empty => simp
    | insert x C hx ih =>
      intro d
      rw [disjoint_insert_left] at d
      have i := ih d.2
      have j := h (B ∪ C) x (by simp [hx, d.1])
      rw [union_insert, card_insert_of_notMem hx]
      omega
  have a := both (s \ A) (s ∩ A) (by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hx').2)
  have b := both (A \ s) (s ∩ A) (by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hx').1)
  have e : s ∩ A ∪ s \ A = s := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have e' : s ∩ A ∪ A \ s = A := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  rw [e, lock] at a
  rw [e'] at b
  have := card_sdiff_add_card_inter s A
  omega

/-- Agent `0` gets `S A B`, agent `1` the rest. -/
def mechanism (S : Finset (Fin m) → Finset (Fin m) → Finset (Fin m)) : Profile 2 m → Alloc 2 m :=
  fun P g => if g ∈ S (highSet (P 0)) (highSet (P 1)) then 0 else 1

variable {S : Finset (Fin m) → Finset (Fin m) → Finset (Fin m)}

theorem share_zero (P : Profile 2 m) :
    share (mechanism S P) 0 = S (highSet (P 0)) (highSet (P 1)) := by
  ext g
  by_cases h : g ∈ S (highSet (P 0)) (highSet (P 1)) <;> simp [mechanism, h]

theorem share_one (P : Profile 2 m) :
    share (mechanism S P) 1 = (S (highSet (P 0)) (highSet (P 1)))ᶜ := by
  rw [share_other (s := 0) (by decide), share_zero]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

theorem utility_mono (hp : q < p) (r : Report m) {X Y : Finset (Fin m)} (c : X.card = Y.card)
    (h : highCount r X ≤ highCount r Y) : utility q p r X ≤ utility q p r Y := by
  rw [utility_eq, utility_eq, c, add_le_add_iff_left, mul_le_mul_iff_right₀ (sub_pos.mpr hp),
    Nat.cast_le]
  exact h

theorem Valid.admissible (v : Valid m k S) (h₁ : k ≤ m - k) (h₂ : m - k ≤ k + 1) (hq : 0 < q)
    (hp : q < p) : Admissible q p (mechanism S) := by
  have c₁ : ∀ A B, (S A B)ᶜ.card = m - k := fun A B => by
    rw [card_compl, v.card, Fintype.card_fin]
  have near : ∀ P, Near (mechanism S P) := by
    intro P i j
    have h : ∀ i, (share (mechanism S P) i).card = k ∨ (share (mechanism S P) i).card = m - k := by
      intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [share_zero, v.card]
        exact Or.inl rfl
      · rw [share_one, c₁]
        exact Or.inr rfl
    have := h i
    have := h j
    omega
  have hc : ∀ (r : Report m) (X : Finset (Fin m)), highCount r Xᶜ = (highSet r \ X).card := by
    intro r X
    rw [highCount, ← sdiff_eq_inter_compl]
  have hc' : ∀ (r : Report m) (X : Finset (Fin m)), highCount r X = (X ∩ highSet r).card := by
    intro r X
    rw [highCount, inter_comm]
  refine ⟨fun P i r => ?_, fun P => ?_, fun P => ?_⟩
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [share_zero, share_zero]
      refine utility_mono hp _ (by rw [v.card, v.card]) ?_
      rw [hc', hc', Function.update_self, Function.update_of_ne (by decide)]
      exact le_of_step (fun A => (S A (highSet (P 1)) ∩ A).card)
        (fun A x hx => v.step₀ A _ x hx) (by rw [v.lock₀, inter_self]) _
    · rw [share_one, share_one]
      refine utility_mono hp _ (by rw [c₁, c₁]) ?_
      rw [hc, hc, Function.update_self, Function.update_of_ne (by decide)]
      have := le_of_step (fun B => (B \ S (highSet (P 0)) B).card)
        (fun B x hx => v.step₁ _ B x hx) (s := (S (highSet (P 0)) (highSet r))ᶜ)
        (by rw [v.lock₁, sdiff_eq_self_of_disjoint disjoint_compl_left]) (highSet (P 1))
      rwa [inter_comm, ← sdiff_eq_inter_compl] at this
  · refine ef1_of_fairHits hq.le hp.le (near P) fun i j => ?_
    have f₀ := v.fair₀ (highSet (P 0)) (highSet (P 1))
    have f₁ := v.fair₁ (highSet (P 0)) (highSet (P 1))
    have s₀ := card_sdiff_add_card_inter (highSet (P 0)) (S (highSet (P 0)) (highSet (P 1)))
    have s₁ := card_sdiff_add_card_inter (highSet (P 1)) (S (highSet (P 0)) (highSet (P 1)))
    rw [inter_comm] at s₀ s₁
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp only [share_zero, share_one, hc, hc'] <;> omega
  · rw [pareto_iff_highMax hq hp]
    intro B same
    have w := v.wishes (highSet (P 0)) (highSet (P 1))
    have b₀ : (share B 0).card = k := by rw [same 0, share_zero, v.card]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, share_zero, share_one, hc (P 1) (S _ _),
      hc' (P 0) (S _ _), w,
      share_other (s := 0) (t := 1) (by decide) B, hc, hc']
    have b₁ : (share B 0)ᶜ.card = m - k := by rw [card_compl, b₀, Fintype.card_fin]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [← card_union_of_disjoint (disjoint_left.mpr fun x hx hx' =>
        (mem_sdiff.mp hx').2 (mem_inter.mp hx).1)]
      exact card_le_card (union_subset_union inter_subset_right sdiff_subset)
    · exact Nat.add_le_add ((card_le_card inter_subset_left).trans b₀.le)
        (card_le_card sdiff_subset)
    · rw [Nat.add_comm, ← b₁]
      exact Nat.add_le_add (card_le_card fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)
        (card_le_card inter_subset_right)

/-- An accepted table gives a mechanism that is admissible at all prices. -/
theorem admissible {T : ℕ} (hm : m ≤ 8) (h₁ : k ≤ m - k) (h₂ : m - k ≤ k + 1)
    (h : check m k T = true) (hq : 0 < q) (hp : q < p) :
    Admissible q p (mechanism (share₀ m T)) :=
  (valid_of_check hm h).admissible h₁ h₂ hq hp

end Table

end BivaluedImpossibility
