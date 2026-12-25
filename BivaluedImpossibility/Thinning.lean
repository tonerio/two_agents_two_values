/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Critical
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# Fairness removes secured goods

A good `y` is secured above `P` if agent `0` gets it when it also wants `P` and agent `1` wants
only `y`. If agent `0` never gets all of `d + 1` goods that both agents want, then among `d + 1`
secured goods one stops being secured when the other `d` are added to `P`. By averaging, some `d`
goods reduce the number of secured goods by the factor `d / (d + 1)`, so nothing is secured above
some `P` whose size is logarithmic in the number of goods.

The dual rule `R.dual` exchanges the goods that both agents want with those that nobody wants.
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

/-- Agent `0` never gets all of `d + 1` goods if both agents want exactly these goods. -/
def Bounded (d : ℕ) : Prop := ∀ H : Finset G, H.card = d + 1 → ¬ H ⊆ R.S H H

/-- The rule with the roles of commonly wanted and unwanted goods exchanged. -/
def dual (_ : k ≤ Fintype.card G) : QuotaRule G k where
  S A B := R.S Bᶜ Aᶜ
  card_S A B := R.card_S _ _
  mem_S A B h₁ h₂ x hA hB := by
    have e₁ : Bᶜ \ Aᶜ = A \ B := by ext z; simp [and_comm]
    have e₂ : Aᶜ \ Bᶜ = B \ A := by ext z; simp [and_comm]
    exact R.mem_S _ _ (by rwa [e₁]) (by rwa [e₂]) x (mem_compl.mpr hB) (by simpa using hA)
  not_mem_S A B h₁ h₂ x hB hA := by
    have e₁ : Bᶜ \ Aᶜ = A \ B := by ext z; simp [and_comm]
    have e₂ : Aᶜ \ Bᶜ = B \ A := by ext z; simp [and_comm]
    exact R.not_mem_S _ _ (by rwa [e₁]) (by rwa [e₂]) x (mem_compl.mpr hA) (by simpa using hB)
  truthful₀ A A' B := by
    have key : ∀ X : Finset G, X.card = k → (X ∩ A).card + Fintype.card G =
        (Aᶜ \ X).card + A.card + k := by
      intro X hX
      have e : Aᶜ \ X = (A ∪ X)ᶜ := by ext z; simp
      have u := card_union_add_card_inter A X
      have b := card_le_univ (A ∪ X)
      rw [e, card_compl, inter_comm]
      omega
    have t := R.truthful₁ Bᶜ Aᶜ A'ᶜ
    have a := key _ (R.card_S Bᶜ A'ᶜ)
    have b := key _ (R.card_S Bᶜ Aᶜ)
    omega
  truthful₁ A B B' := by
    have key : ∀ X : Finset G, X.card = k → (B \ X).card + k = (X ∩ Bᶜ).card + B.card := by
      intro X hX
      have e : X ∩ Bᶜ = X \ B := by ext z; simp
      have u := card_sdiff_add_card B X
      have v := card_sdiff_add_card X B
      rw [union_comm] at v
      rw [e]
      omega
    have t := R.truthful₀ Bᶜ B'ᶜ Aᶜ
    have a := key _ (R.card_S B'ᶜ Aᶜ)
    have b := key _ (R.card_S Bᶜ Aᶜ)
    omega

theorem dual_dual (hk : k ≤ Fintype.card G) : (R.dual hk).dual hk = R := by
  cases R
  simp [dual]

/-- The goods that agent `0` gets although agent `1` wants only this good. -/
def secured (P : Finset G) : Finset G := univ.filter fun y => y ∉ P ∧ y ∈ R.S (insert y P) {y}

theorem mem_secured {P : Finset G} {y : G} :
    y ∈ R.secured P ↔ y ∉ P ∧ y ∈ R.S (insert y P) {y} := by simp [secured]

/-- At a secured good, agent `0` gets everything it wants. -/
theorem all_of_secured {P : Finset G} (hP : P.card ≤ k) (hk : k ≤ Fintype.card G) {y : G}
    (h : y ∈ R.secured P) : insert y P ⊆ R.S (insert y P) {y} := by
  obtain ⟨yP, h⟩ := R.mem_secured.mp h
  have e₁ : insert y P \ {y} = P := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · tauto
    · exact fun hz => ⟨Or.inr hz, fun e => yP (e ▸ hz)⟩
  have e₂ : ({y} : Finset G) \ insert y P = ∅ := by simp
  refine insert_subset h fun z hz => R.mem_S _ _ (by rwa [e₁]) (by rw [e₂]; simpa using hk) z
    (mem_insert_of_mem hz) ?_
  simp only [mem_singleton]
  rintro rfl
  exact yP hz

theorem secured_anti {P P' : Finset G} (sub : P ⊆ P') (hP : P'.card ≤ k)
    (hk : k ≤ Fintype.card G) : R.secured P' ⊆ R.secured P \ P' := by
  intro y hy
  have all := R.all_of_secured hP hk hy
  have yP := (R.mem_secured.mp hy).1
  refine mem_sdiff.mpr ⟨R.mem_secured.mpr ⟨fun h => yP (sub h), ?_⟩, yP⟩
  have t₀ := R.truthful₀ (insert y P) (insert y P') {y}
  rw [inter_eq_right.mpr ((insert_subset_insert _ sub).trans all)] at t₀
  exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right t₀) (mem_insert_self _ _)

section

variable {R} {d : ℕ} (b : R.Bounded d) (hk : k ≤ Fintype.card G)

include b hk

/-- Among `d + 1` goods one is not secured above the others. -/
theorem Bounded.exists_not_secured {P H : Finset G} (hP : P.card + d ≤ k) (hH : H.card = d + 1) :
    ∃ y ∈ H, y ∉ R.secured (P ∪ H.erase y) := by
  by_contra! h
  have hA : ∀ y ∈ H, insert y (P ∪ H.erase y) = P ∪ H := by
    intro y hy
    rw [← union_insert, insert_erase hy]
  have get : H ⊆ R.S (P ∪ H) H := by
    intro y hy
    have c : (P ∪ H.erase y).card ≤ k := by
      have := card_union_le P (H.erase y)
      rw [card_erase_of_mem hy, hH] at this
      omega
    have all := R.all_of_secured c hk (h y hy)
    rw [hA y hy] at all
    have t := R.truthful₁ (P ∪ H) {y} H
    have e : ({y} : Finset G) \ R.S (P ∪ H) {y} = ∅ := by
      simpa using all (mem_union_right _ hy)
    rw [e, card_empty, Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset,
      singleton_subset_iff] at t
    exact t
  have t := R.truthful₀ H (P ∪ H) H
  rw [inter_eq_right.mpr get] at t
  exact b H hH (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right t))

/-- Averaging: some `d` secured goods shrink the set of secured goods. -/
theorem Bounded.shrink {P : Finset G} (hP : P.card + d ≤ k) (hd : d ≤ (R.secured P).card) :
    ∃ D ⊆ R.secured P, D.card = d ∧
      (d + 1) * (R.secured (P ∪ D)).card ≤ d * ((R.secured P).card - d) := by
  set Q := R.secured P with hQ
  by_contra! h
  let F := (powersetCard d Q).sigma fun D => (Q \ D) \ R.secured (P ∪ D)
  have pick : ∀ H ∈ powersetCard (d + 1) Q, ∃ y ∈ H, y ∉ R.secured (P ∪ H.erase y) := fun H hH =>
    b.exists_not_secured hk hP (mem_powersetCard.mp hH).2
  have : Nonempty G := by
    obtain ⟨D, sub, c⟩ := exists_subset_card_eq hd
    have pos : 0 < (R.secured (P ∪ D)).card := by
      by_contra! z
      have := h D sub c
      rw [Nat.le_zero.mp z] at this
      omega
    obtain ⟨y, _⟩ := card_pos.mp pos
    exact ⟨y⟩
  choose! g hg hg' using pick
  have inj : (powersetCard (d + 1) Q).card ≤ F.card := by
    refine card_le_card_of_injOn (fun H => ⟨H.erase (g H), g H⟩) ?_ ?_
    · intro H hH
      have hH := mem_coe.mp hH
      obtain ⟨sub, c⟩ := mem_powersetCard.mp hH
      refine mem_coe.mpr (mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans sub, by rw [card_erase_of_mem (hg H hH), c]; rfl⟩, ?_⟩)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sub (hg H hH), notMem_erase _ _⟩, hg' H hH⟩
    · intro H hH H' hH' e
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      rw [← insert_erase (hg H (mem_coe.mp hH)), e.1, e.2,
        insert_erase (hg H' (mem_coe.mp hH'))]
  have small : ∀ D ∈ powersetCard d Q,
      (d + 1) * ((Q \ D) \ R.secured (P ∪ D)).card + 1 ≤ Q.card - d := by
    intro D hD
    obtain ⟨sub, c⟩ := mem_powersetCard.mp hD
    have cP : (P ∪ D).card ≤ k := (card_union_le P D).trans (by omega)
    have s : R.secured (P ∪ D) ⊆ Q \ D := by
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := mem_sdiff.mp (R.secured_anti subset_union_left cP hk hy)
      exact mem_sdiff.mpr ⟨hy₁, fun h => hy₂ (mem_union_right _ h)⟩
    have c₁ := card_sdiff_add_card_eq_card s
    have c₂ := card_sdiff_add_card_eq_card sub
    have := h D sub c
    rw [c] at c₂
    have e : (Q \ D).card = Q.card - d := by omega
    rw [e] at c₁
    have m₁ : (d + 1) * ((Q \ D) \ R.secured (P ∪ D)).card +
        (d + 1) * (R.secured (P ∪ D)).card = (d + 1) * (Q.card - d) := by
      rw [← Nat.mul_add, c₁]
    have m₂ : (d + 1) * (Q.card - d) = d * (Q.card - d) + (Q.card - d) := by ring
    omega
  have total : (d + 1) * F.card + Q.card.choose d ≤ Q.card.choose d * (Q.card - d) := by
    have := sum_le_card_nsmul (powersetCard d Q)
      (fun D => (d + 1) * ((Q \ D) \ R.secured (P ∪ D)).card + 1) _ small
    rw [sum_add_distrib, ← mul_sum, sum_const, card_powersetCard, smul_eq_mul, smul_eq_mul,
      mul_one, ← card_sigma] at this
    exact this
  rw [card_powersetCard] at inj
  have ch := Nat.choose_succ_right_eq Q.card d
  have pos := Nat.choose_pos hd
  have := Nat.mul_le_mul_left (d + 1) inj
  rw [Nat.mul_comm (d + 1) (Q.card.choose (d + 1)), ch] at this
  omega

/-- After `r` rounds at most `c` goods are secured, and these are added to `P` as well. -/
theorem Bounded.exists_unsecured (c r : ℕ) : ∀ P : Finset G, P.card + (d * r + c) ≤ k →
    d ^ r * ((R.secured P).card + d ^ 2) < (d + 1) ^ r * (c + d ^ 2 + 1) →
      ∃ P', P ⊆ P' ∧ P'.card ≤ P.card + (d * r + c) ∧ R.secured P' = ∅ := by
  have last : ∀ P : Finset G, P.card + (R.secured P).card ≤ k →
      ∃ P', P ⊆ P' ∧ P'.card ≤ P.card + (R.secured P).card ∧ R.secured P' = ∅ := by
    intro P hP
    have c := card_union_le P (R.secured P)
    refine ⟨P ∪ R.secured P, subset_union_left, c, ?_⟩
    refine subset_empty.mp fun y hy => ?_
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp (R.secured_anti subset_union_left (by omega) hk hy)
    exact absurd (mem_union_right _ h₁) h₂
  induction r with
  | zero =>
    intro P hP h
    simp only [pow_zero, one_mul, mul_zero, zero_add] at hP h ⊢
    obtain ⟨P', h₁, h₂, h₃⟩ := last P (by omega)
    exact ⟨P', h₁, by omega, h₃⟩
  | succ r ih =>
    intro P hP h
    have e : d * (r + 1) = d + d * r := by ring
    rw [e] at hP ⊢
    by_cases small : (R.secured P).card < d
    · obtain ⟨P', h₁, h₂, h₃⟩ := last P (by omega)
      exact ⟨P', h₁, by omega, h₃⟩
    · push Not at small
      obtain ⟨D, _, cD, hD⟩ := b.shrink hk (P := P) (by omega) small
      have cu := card_union_le P D
      obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le small
      have less : (d + 1) * ((R.secured (P ∪ D)).card + d ^ 2) ≤
          d * ((R.secured P).card + d ^ 2) := by
        rw [hN] at hD ⊢
        rw [Nat.add_sub_cancel_left] at hD
        calc (d + 1) * ((R.secured (P ∪ D)).card + d ^ 2)
            = (d + 1) * (R.secured (P ∪ D)).card + (d + 1) * d ^ 2 := by ring
          _ ≤ d * N + (d + 1) * d ^ 2 := Nat.add_le_add_right hD _
          _ = d * (d + N + d ^ 2) := by ring
      obtain ⟨P', h₁, h₂, h₃⟩ := ih (P ∪ D) (by omega) (by
        refine Nat.lt_of_mul_lt_mul_left (a := d + 1) ?_
        calc (d + 1) * (d ^ r * ((R.secured (P ∪ D)).card + d ^ 2))
            = d ^ r * ((d + 1) * ((R.secured (P ∪ D)).card + d ^ 2)) := by ring
          _ ≤ d ^ r * (d * ((R.secured P).card + d ^ 2)) := Nat.mul_le_mul_left _ less
          _ = d ^ (r + 1) * ((R.secured P).card + d ^ 2) := by ring
          _ < (d + 1) ^ (r + 1) * (c + d ^ 2 + 1) := h
          _ = (d + 1) * ((d + 1) ^ r * (c + d ^ 2 + 1)) := by ring)
      exact ⟨P', subset_union_left.trans h₁, by omega, h₃⟩

end

theorem noRow_of_unsecured (hk : k < Fintype.card G) {P U : Finset G} (hP : P ⊆ U)
    (hU : U.card + 1 = k) (e : R.secured P = ∅) : R.NoRow U := by
  intro x xU
  by_contra! full
  have cx : (insert x U).card = k := by rw [card_insert_of_notMem xU]; omega
  have a := R.card_le_of_kept hk (A := insert x U) (B := {x}) cx (fun z hz _ => hz)
    (fun z hz => Or.inl hz) (fun z _ _ hz y hy _ _ => by
      rw [mem_singleton] at hz
      subst hz
      rw [erase_insert xU]
      rw [mem_insert, not_or] at hy
      exact full y hy.2 hy.1)
  rw [inter_self] at a
  have s₁ := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right a)
  have : x ∈ R.secured U := R.mem_secured.mpr ⟨xU, s₁ (mem_insert_self _ _)⟩
  have := (mem_sdiff.mp (R.secured_anti hP (by omega) hk.le this)).1
  simp [e] at this

theorem dual_keeps (hk : k < Fintype.card G) {U : Finset G} (hU : U.card + 1 = k) {x y : G}
    (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
    (R.dual hk.le).keeps U x y ↔ ¬ R.keeps U y x := by
  rw [R.not_keeps_iff hU hk hy hx xy.symm, keeps_iff _ hU hk hx hy xy]
  change R.S (insert y U)ᶜᶜ (insert x U)ᶜ = insert x U ↔ _
  rw [compl_compl]

theorem noColumn_of_dual (hk : k < Fintype.card G) {U : Finset G} (hU : U.card + 1 = k)
    (h : (R.dual hk.le).NoRow U) : R.NoColumn U := by
  intro y hy
  obtain ⟨x, hx, xy, h⟩ := h y hy
  rw [R.dual_keeps hk hU hy hx xy.symm, not_not] at h
  exact ⟨x, hx, xy, h⟩

/-- The counting bound for a rule and its dual with nothing secured above `P`. -/
theorem three_mul_le_of_unsecured (hk : k < Fintype.card G) {P : Finset G} (hP : P.card ≤ k)
    (h₀ : R.secured P = ∅) (h₁ : (R.dual hk.le).secured P = ∅) :
    3 * (k - P.card) + P.card ≤ Fintype.card G := by
  have o : R.Open P := ⟨fun U hU cU => R.noRow_of_unsecured hk hU cU h₀,
    fun U hU cU => R.noColumn_of_dual hk cU ((R.dual hk.le).noRow_of_unsecured hk hU cU h₁)⟩
  exact o.three_mul_le hk hP

/-- Combined bound: `r` rounds for the rule and `s` rounds for its dual, in terms of the numbers of
goods that are secured when agent `0` holds nothing. -/
theorem le_of_secured (hk : k < Fintype.card G) {d e r s a c : ℕ} (b : R.Bounded d)
    (b' : (R.dual hk.le).Bounded e)
    (hr : d ^ r * ((R.secured ∅).card + d ^ 2) < (d + 1) ^ r * (a + d ^ 2 + 1))
    (hs : e ^ s * (((R.dual hk.le).secured ∅).card + e ^ 2) < (e + 1) ^ s * (c + e ^ 2 + 1)) :
    3 * k ≤ Fintype.card G + 2 * (d * r + a + (e * s + c)) := by
  by_contra! big
  obtain ⟨P, _, cP, hP⟩ := b.exists_unsecured hk.le a r ∅ (by rw [card_empty]; omega) hr
  rw [card_empty] at cP
  have few : ((R.dual hk.le).secured P).card ≤ ((R.dual hk.le).secured ∅).card :=
    card_le_card (((R.dual hk.le).secured_anti (empty_subset P) (by omega) hk.le).trans
      sdiff_subset)
  obtain ⟨P', sub, cP', hP'⟩ := b'.exists_unsecured hk.le c s P (by omega)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right few _)).trans_lt hs)
  have hP'' : R.secured P' = ∅ := by
    refine subset_empty.mp fun y hy => ?_
    have := (mem_sdiff.mp (R.secured_anti sub (by omega) hk.le hy)).1
    rwa [hP] at this
  have := R.three_mul_le_of_unsecured hk (P := P') (by omega) hP'' hP'
  omega

/-- The same bound in terms of the number of goods. -/
theorem le_of_bounded (hk : k < Fintype.card G) {d e r s a c : ℕ} (b : R.Bounded d)
    (b' : (R.dual hk.le).Bounded e)
    (hr : d ^ r * (Fintype.card G + d ^ 2) < (d + 1) ^ r * (a + d ^ 2 + 1))
    (hs : e ^ s * (Fintype.card G + e ^ 2) < (e + 1) ^ s * (c + e ^ 2 + 1)) :
    3 * k ≤ Fintype.card G + 2 * (d * r + a + (e * s + c)) :=
  R.le_of_secured hk b b'
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_univ _) _)).trans_lt hr)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_univ _) _)).trans_lt hs)

end QuotaRule

end BivaluedImpossibility
