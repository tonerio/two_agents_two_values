/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Thinning
public import BivaluedImpossibility.UniqueSink

/-!
# Saving a round

Halving the number of secured goods down to one, instead of zero, takes one round less. If one good
`s` is left, `Sole.card_le` bounds the number of open goods. All goods secured above `s` are open,
so two goods suffice to remove all secured goods, and the counting bound applies to them.
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} {R : QuotaRule G k}

/-- A good that beats all others at `U` is secured. -/
theorem mem_secured_of_row (hk : k < Fintype.card G) {U : Finset G} (hU : U.card + 1 = k) {x : G}
    (xU : x ∉ U) (full : ∀ y, y ∉ U → y ≠ x → R.keeps U x y) : x ∈ R.secured U := by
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
  exact R.mem_secured.mpr ⟨xU, s₁ (mem_insert_self _ _)⟩

variable (b : R.Bounded 1) (hk : k < Fintype.card G)

include b hk

theorem Bounded.halve {P : Finset G} (hP : P.card + 1 ≤ k) : ∃ P', P ⊆ P' ∧
    P'.card ≤ P.card + 1 ∧ (R.secured P').card ≤ ((R.secured P).card - 1) / 2 := by
  by_cases h : 1 ≤ (R.secured P).card
  · obtain ⟨D, _, cD, hD⟩ := b.shrink hk.le hP h
    have := card_union_le P D
    exact ⟨P ∪ D, subset_union_left, by omega, by omega⟩
  · exact ⟨P, Subset.refl _, by omega, by omega⟩

theorem Bounded.exists_le_one (r : ℕ) : ∀ P : Finset G, P.card + r ≤ k →
    (R.secured P).card + 2 ≤ 3 * 2 ^ r →
      ∃ P', P ⊆ P' ∧ P'.card ≤ P.card + r ∧ (R.secured P').card ≤ 1 := by
  induction r with
  | zero => exact fun P _ h => ⟨P, Subset.refl _, by omega, by omega⟩
  | succ r ih =>
    intro P hP h
    have e : 3 * 2 ^ (r + 1) = 2 * (3 * 2 ^ r) := by ring
    obtain ⟨P₁, s₁, c₁, h₁⟩ := b.halve hk (P := P) (by omega)
    obtain ⟨P₂, s₂, c₂, h₂⟩ := ih P₁ (by omega) (by omega)
    exact ⟨P₂, s₁.trans s₂, by omega, h₂⟩

/-- If two goods are secured above each other, `Bounded 1` fails. -/
theorem Bounded.not_mutual {P : Finset G} (hP : P.card + 1 ≤ k) {s t : G} (st : s ≠ t)
    (h₁ : s ∈ R.secured (insert t P)) (h₂ : t ∈ R.secured (insert s P)) : False := by
  obtain ⟨y, hy, no⟩ := b.exists_not_secured hk.le (P := P) (H := {s, t}) hP (card_pair st)
  rw [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · rw [show ({y, t} : Finset G).erase y = {t} by
      rw [erase_insert (by simpa using st)], union_comm, ← insert_eq] at no
    exact no h₁
  · rw [show ({s, y} : Finset G).erase y = {s} by
      rw [pair_comm, erase_insert (by simpa using st.symm)], union_comm, ← insert_eq] at no
    exact no h₂

/-- The sharpened bound: no good is forced above `P₀`, and `r` rounds leave at most one secured
good. -/
theorem Bounded.false_of_few (hm : 2 * k ≤ Fintype.card G) {P₀ : Finset G}
    (c₀ : (R.dual hk.le).secured P₀ = ∅) {r : ℕ} (hr : (R.secured P₀).card + 2 ≤ 3 * 2 ^ r)
    (h₁ : Fintype.card G + 2 * (P₀.card + r) + 1 ≤ 3 * k)
    (h₂ : Fintype.card G + 2 * P₀.card + 4 < 3 * k) : False := by
  classical
  have col : ∀ U, P₀ ⊆ U → U.card + 1 = k → R.NoColumn U := fun U hU cU =>
    R.noColumn_of_dual hk cU ((R.dual hk.le).noRow_of_unsecured hk hU cU c₀)
  have none : ∀ P, P₀ ⊆ P → P.card ≤ k → R.secured P = ∅ →
      3 * (k - P.card) + P.card ≤ Fintype.card G := fun P sub cP h => by
    have o : R.Open P := ⟨fun U hU cU => R.noRow_of_unsecured hk hU cU h,
      fun U hU cU => col U (sub.trans hU) cU⟩
    exact o.three_mul_le hk cP
  obtain ⟨P, sub, cP, one⟩ := b.exists_le_one hk r P₀ (by omega) hr
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp one with z | z
  · have := none P sub (by omega) (card_eq_zero.mp z)
    omega
  -- exactly one good is secured above `P`
  obtain ⟨s, hs⟩ := card_eq_one.mp z
  have sP : s ∉ P := (R.mem_secured.mp (hs ▸ mem_singleton_self s)).1
  have only : ∀ U, P ⊆ U → U.card + 1 = k → ∀ x, x ∉ U →
      (∀ y, y ∉ U → y ≠ x → R.keeps U x y) → x = s := by
    intro U hU cU x xU full
    have h := (mem_sdiff.mp (R.secured_anti hU (by omega) hk.le
      (mem_secured_of_row hk cU xU full))).1
    rwa [hs, mem_singleton] at h
  have sole : R.Sole P s := ⟨sP, only, fun U hU => col U (sub.trans hU)⟩
  let Ω : Finset G := univ.filter fun x => x ∉ P ∧ R.Open (insert x P)
  have mΩ : ∀ x, x ∈ Ω ↔ x ∉ P ∧ R.Open (insert x P) := fun x => by simp [Ω]
  -- a good that is not open points to `s`
  have points : ∀ t, t ∉ P → t ∉ Ω → s ∈ R.secured (insert t P₀) := by
    intro t tP h
    rw [mΩ, not_and] at h
    have h := h tP
    by_contra no
    refine h ⟨fun U hU cU x xU => ?_,
      fun U hU cU => col U ((sub.trans (subset_insert _ _)).trans hU) cU⟩
    by_contra! full
    obtain rfl := only U ((subset_insert _ _).trans hU) cU x xU full
    exact no (mem_sdiff.mp (R.secured_anti ((insert_subset_insert _ sub).trans hU) (by omega) hk.le
      (mem_secured_of_row hk cU xU full))).1
  have sΩ : s ∈ Ω := by
    by_contra h
    exact (R.mem_secured.mp (points s sP h)).1 (mem_insert_self _ _)
  have few := sole.card_le hk (Ω := Ω) (σ := 1) (fun x hx => (mΩ x).mp hx) (by omega) le_rfl sΩ
    (by omega)
  -- everything secured above `s` is open
  have inΩ : R.secured (insert s P₀) ⊆ Ω.erase s := by
    intro t ht
    have ts : t ≠ s := fun e => (R.mem_secured.mp ht).1 (e ▸ mem_insert_self _ _)
    refine mem_erase.mpr ⟨ts, ?_⟩
    by_contra no
    refine b.not_mutual hk (P := P₀) (by omega) ts.symm ?_ ht
    by_cases tP : t ∈ P
    · exact (mem_sdiff.mp (R.secured_anti (insert_subset tP sub) (by omega) hk.le
        (hs ▸ mem_singleton_self s))).1
    · exact points t tP no
  have c₁ := card_le_card inΩ
  rw [card_erase_of_mem sΩ] at c₁
  have c₂ := card_insert_le s P₀
  obtain ⟨P', sub', c', e⟩ := b.halve hk (P := insert s P₀) (by omega)
  have := none P' ((subset_insert _ _).trans sub') (by omega) (card_eq_zero.mp (by omega))
  omega

end QuotaRule

end BivaluedImpossibility
